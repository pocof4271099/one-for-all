use std::collections::{HashMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use dashmap::{DashMap, DashSet};
use futures_util::StreamExt;
use log::{error, info, warn};
use parking_lot::{Mutex, RwLock};
use reqwest::header::{
    HeaderName, HeaderValue, ACCEPT_ENCODING, CONNECTION, CONTENT_DISPOSITION, CONTENT_LENGTH,
    CONTENT_RANGE, CONTENT_TYPE, USER_AGENT,
};
use reqwest::{Response, StatusCode};
use thiserror::Error;
use tokio::sync::{oneshot, watch, Notify, Semaphore};
use url::Url;

use crate::hls_downloader::{
    is_hls_mime, is_hls_url, run_hls_download_with_context, HlsProgressSink,
};
use crate::integrity_engine::{
    is_strong_etag, parse_metalink4_xml, parse_probe_integrity_headers, verify_container_outcome,
    ContainerCheckOutcome, FinalVerificationOutcome, IntegrityEngine, IntegrityHints,
    ParsedMetalink4, ProbeIntegrityHeaders, RepairOrder,
};
use crate::media_fetcher::{
    extract_gvs_itag, extract_youtube_video_id, is_googlevideo_url, is_hls_or_dash_protocol,
    is_sabr_or_youtube_hls_url, is_youtube_audio_stream_url, is_ytdlp_resolve_uri,
    parse_ytdlp_resolve_uri, sanitize_youtube_stream_headers, set_gvs_range_query,
    set_gvs_range_rn_query, strip_gvs_transient_params, MediaFetcher,
};
use crate::models::{
    now_epoch_secs, sanitize_download_filename, AppSettings, ChecksumAlgorithm, DownloadProtocol,
    DownloadStatus, DownloadTask, IntegrityTelemetry, PendingMux, PendingMuxStatus,
    PieceHashManifest, PostChecksumStatus, SegmentProgress, SegmentStatus, TaskFileEntry,
    DEFAULT_MAX_FILENAME_STEM_CHARS, MAX_CONNECTIONS, MIN_CONNECTIONS,
};
use crate::network::{
    canonicalize_media_url, format_error_chain, is_onion_url, is_socks5_auth_rejected_error,
    mark_tor_socks_auth_rejected, resolve_user_agent_for_url, strip_poisoned_browser_headers,
    NetworkError, NetworkManager,
};
use crate::post_checksum_repair::{
    parse_expected_checksum_input, ChecksumAlgo, PostChecksumContext, PostChecksumRepairEngine,
    SegmentRiskProfile, SegmentRiskSnapshot,
};
use crate::storage::{
    crc32c_buffer_fast, enforce_preserved_extension, extract_preserved_extension,
    map_mime_to_extension, resolve_non_colliding_public_path, resolve_unique_output_path,
    resolve_writable_download_dir, NativeFileHandle, StorageDb, StorageError,
};

/// Minimum uncompleted tail size required before a finished clearnet worker steals half a donor's range.
const MIN_WORK_STEAL_BYTES: u64 = 512 * 1024; // 512 KiB (requires >= 1 MiB remaining)
/// Minimum uncompleted tail size required before stealing on `.onion` (avoids 4–5s TTFB micro-steals).
const MIN_WORK_STEAL_BYTES_ONION: u64 = 2 * 1024 * 1024; // 2 MiB (requires >= 4 MiB remaining)
/// Donor stall duration before an `.onion` thief may steal a smaller (>= 4 MiB) range.
const ONION_STEAL_STALL_SECS: u64 = 15;
/// Remaining donor bytes required before an active `.onion` thief may steal from a non-stalled donor.
const ONION_STEAL_LARGE_REMAINING_BYTES: u64 = 8 * 1024 * 1024; // 8 MiB
/// Per-worker reusable write-coalescing buffer reducing pwrite64 syscalls on 4–16 KB TLS frames.
const WRITE_COALESCE_BYTES: usize = 128 * 1024; // 128 KiB
/// Lock-free atomic speed/progress tick interval (250ms); SQLite commits batch every 8 ticks (2.0s).
const TELEMETRY_TICK_MS: u64 = 250;
const SQLITE_CHECKPOINT_TICKS: u32 = 8;
/// 2.0-second sliding window ring buffer (8 intervals @ 250ms) blended with EWMA (alpha = 0.35).
const SPEED_WINDOW_MAX_SAMPLES: usize = 9;
const SPEED_WINDOW_SECS: f64 = 2.0;
const SPEED_EWMA_ALPHA: f64 = 0.35;
/// Rolling 60-sample (15s @ 250ms) aggregate speed ring buffer for live Statistics graphs.
const SPEED_HISTORY_MAX_SAMPLES: usize = 60;
const ETA_NONE_SENTINEL: u64 = u64::MAX;
const MAX_SEGMENT_RETRIES: u32 = 6;
/// Progress threshold (32 KiB) that resets consecutive per-range retry attempts to 0.
const RETRY_PROGRESS_RESET_BYTES: u64 = 32 * 1024;
const MAX_SIDECAR_BAO_BYTES: usize = 16 * 1024 * 1024;
const MAX_SIDECAR_METALINK_BYTES: usize = 4 * 1024 * 1024;
/// YouTube dual-path tuning:
/// - NEVER use un-ranged plain GET when `clen`/`total_bytes > 0` (YouTube throttles un-ranged
///   plain GET to ~2x playback speed).
/// - ALWAYS fetch explicit `&range={start}-{end}&rn={rn}&rbuf=0` chunks strictly under YouTube's
///   10 MiB throttle boundary: 2 MiB for audio/* (`conns=1`), dynamic 1–4 MiB chunks for video/*
///   (`conns=16` parallel HTTP/1.1 sockets with 15ms launch stagger and instant zero-loss graceful
///   downgrade to `conns=1` on 403).
/// - If direct Rust HTTP encounters HTTP 403/410 or the stream is HLS/SABR, seamlessly fall back
///   to embedded `yt-dlp` (`run_ytdlp_track_download_from_native`) writing to exact staging path.
/// - Non-YouTube HTTP/HTTPS downloads keep full 1..=32 multi-socket HTTP/1.1 speed untouched!
const GVS_PROBE_RANGE_END: u64 = 65_535;
const YT_AUDIO_CHUNK_BYTES: u64 = 2_097_152; // 2 MiB default for large audio/* (>= 16 MiB)
const YT_AUDIO_CHUNK_MEDIUM_BYTES: u64 = 1_048_576; // 1 MiB for medium audio/* (4..16 MiB)
const YT_AUDIO_CHUNK_SMALL_BYTES: u64 = 524_288; // 512 KiB for small audio/* (1..4 MiB)
const YT_AUDIO_SPC_FALLBACK_CHUNK_BYTES: u64 = 524_288; // 512 KiB fallback on 403 audio
const YT_VIDEO_CHUNK_MIN_BYTES: u64 = 524_288; // 512 KiB dynamic GVS range floor
const YT_VIDEO_CHUNK_MAX_BYTES: u64 = 4_194_304; // 4 MiB dynamic GVS range ceiling
const YT_VIDEO_PARALLEL_CONNS: u8 = 16;
const YT_VIDEO_PARALLEL_MIN_BYTES: u64 = 2 * 1024 * 1024; // 2 MiB
const YT_VIDEO_WORKER_STAGGER_MS: u64 = 0; // 0ms stagger: all requested workers launch instantly
const YT_AUDIO_MAX_CONNECTIONS: u8 = 1;
const YT_AUDIO_PARALLEL_MAX_CONNS: u8 = 12;
const YT_AUDIO_PARALLEL_MIN_BYTES: u64 = 1 * 1024 * 1024; // 1 MiB threshold for parallel audio
const YT_AUDIO_MEDIUM_MIN_BYTES: u64 = 4 * 1024 * 1024; // 4 MiB threshold -> min(6, requested) conns
const YT_AUDIO_LARGE_MIN_BYTES: u64 = 15 * 1024 * 1024; // 15 MiB threshold -> min(12, requested) conns
const GVS_SERIALIZED_COOLDOWN: Duration = Duration::from_secs(10 * 60);
/// Minimum initial byte span per worker (256 KiB) so any ranged file >= 4 MiB gets full 16/16.
const MIN_INITIAL_SEGMENT_BYTES: u64 = 256 * 1024;
/// Maximum per-worker transient Tor circuit retries before handing off the slice or failing.
const TOR_ONION_MAX_TRANSIENT_RETRIES: u32 = 15;
/// Maximum slice handoffs from exhausted `.onion` workers to healthy sibling workers per task.
const TOR_ONION_MAX_SLICE_HANDOFFS: u32 = 24;
/// Cooldown between dynamic concurrency halving steps (16 -> 8 -> 4 -> 2 -> 1) on reactive 429/503 bursts.
const THROTTLE_STEPDOWN_COOLDOWN: Duration = Duration::from_millis(1200);
/// Number of `.onion` workers launched immediately at `0ms` for fast TTFB.
const TOR_ONION_IMMEDIATE_WORKERS: u8 = 4;
/// Per-worker launch stagger (`60ms`) on Tor `.onion` for workers `4..N`.
const TOR_ONION_RAMP_STAGGER_MS: u64 = 60;
/// Rate-limit pause duration on `.onion` HTTP 429/503 responses.
const ONION_RATE_LIMIT_PAUSE_SECS: u64 = 5;
/// Reactive error-burst window: >= 3 connection/SOCKS errors inside 12s halves active worker cap.
const ONION_ERROR_BURST_WINDOW: Duration = Duration::from_secs(12);
const ONION_ERROR_BURST_THRESHOLD: usize = 3;
/// Healthy zero-error window before stepping `.onion` active worker cap back up (+2 at a time).
const ONION_AUTO_RECOVERY_SECS: u64 = 20;
/// Maximum pause-wait while Orbot restarts (9050 -> 8118 failover checked every 2s).
const ONION_ORBOT_WAIT_MAX_SECS: u64 = 60;
const ONION_ORBOT_WAIT_POLL_SECS: u64 = 2;
/// Maximum fresh-circuit auto-repair attempts after container origin spot-check mismatch.
const ONION_MAX_CONTAINER_REPAIR_ATTEMPTS: u32 = 3;
/// Generous connect/header and per-read stall watchdogs (`15s/25s` clearnet, `40s/45s` Tor `.onion`).
const WORKER_HEADER_TIMEOUT_CLEARNET: Duration = Duration::from_secs(15);
const WORKER_HEADER_TIMEOUT_TOR: Duration = Duration::from_secs(40);
const WORKER_READ_IDLE_TIMEOUT_CLEARNET: Duration = Duration::from_secs(25);
const WORKER_READ_IDLE_TIMEOUT_TOR: Duration = Duration::from_secs(45);
/// YouTube HLS (`googlevideo.com` `.m3u8`) segment concurrency cap to avoid GVS rate throttling.
const YT_HLS_VIDEO_CONNECTIONS: u8 = 16;
const YT_HLS_AUDIO_CONNECTIONS: u8 = 4;

fn yt_hls_connections(is_audio: bool) -> u8 {
    if is_audio {
        YT_HLS_AUDIO_CONNECTIONS
    } else {
        YT_HLS_VIDEO_CONNECTIONS
    }
}

/// A plain googlevideo HLS media playlist that the native downloader can fetch itself.
fn is_native_yt_hls_playlist(url: &str) -> bool {
    is_youtube_or_googlevideo_host(url)
        && Url::parse(url).is_ok_and(|u| {
            u.path().ends_with(".m3u8") || u.path().contains("/hls_playlist/")
        })
}
/// Deterministic jittered exponential backoff curve for `.onion` transient retries (ms).
const ONION_BACKOFF_SCHEDULE_MS: [u64; 7] = [1_000, 2_000, 4_000, 6_000, 10_000, 15_000, 20_000];

/// Truncates verbose URLs (such as huge base64 `?load=...` tokens) to max 120 chars for logs.
fn truncate_url_for_log(url: &str) -> String {
    const MAX_LOG_URL_CHARS: usize = 120;
    let trimmed = url.trim();
    if trimmed.chars().count() <= MAX_LOG_URL_CHARS {
        return trimmed.to_string();
    }
    if let Some((base, query)) = trimmed.split_once('?') {
        if base.chars().count() + 1 < MAX_LOG_URL_CHARS {
            let remaining = MAX_LOG_URL_CHARS.saturating_sub(base.chars().count() + 4);
            if remaining >= 8 {
                let q_prefix: String = query.chars().take(remaining).collect();
                return format!("{base}?{q_prefix}...");
            }
            return format!("{base}?...");
        }
    }
    let prefix: String = trimmed.chars().take(MAX_LOG_URL_CHARS - 3).collect();
    format!("{prefix}...")
}

/// Computes the effective parallel connection count for HTTP/HTTPS/`.onion` downloads.
/// Honors the exact user-requested connection count (`1..=32`) for BOTH clearnet and `.onion`
/// downloads, bounded only by `total_bytes / 256 KiB`. Returns `1` only when
/// `!supports_range || total_bytes == 0`.
pub fn resolve_effective_connections(
    requested: u8,
    total_bytes: u64,
    supports_range: bool,
    _is_onion: bool,
) -> u8 {
    if !supports_range || total_bytes == 0 {
        return 1;
    }
    let configured = requested.clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
    let max_by_size = (total_bytes / MIN_INITIAL_SEGMENT_BYTES).max(1);
    configured
        .min(max_by_size.min(u64::from(MAX_CONNECTIONS)) as u8)
        .max(1)
}

fn is_transient_tor_error(err: &EngineError) -> bool {
    let msg = err.to_string().to_ascii_lowercase();
    msg.contains("connection reset")
        || msg.contains("socks5")
        || msg.contains("socks")
        || msg.contains("timeout")
        || msg.contains("timed out")
        || msg.contains("stalled")
        || msg.contains("broken pipe")
        || msg.contains("unexpected eof")
        || msg.contains("stream ended early")
        || msg.contains("connection closed")
        || msg.contains("transient http")
        || msg.contains("502")
        || msg.contains("503")
        || msg.contains("504")
        || msg.contains("429")
        || msg.contains("408")
        || msg.contains("error sending request")
}

/// Selects a dynamic 512 KiB–4 MiB GVS `&range=` chunk size aligned to 64 KiB boundaries
/// sized to give each active worker ~2 chunks so all `conns` parallel HTTP/1.1 sockets stay
/// saturated while remaining well below YouTube's 10 MiB throttle threshold.
fn compute_yt_video_chunk_bytes(total_bytes: u64, conns: u8) -> u64 {
    let divisor = u64::from(conns.max(1)).saturating_mul(2);
    let target = total_bytes / divisor;
    let clamped = target.clamp(YT_VIDEO_CHUNK_MIN_BYTES, YT_VIDEO_CHUNK_MAX_BYTES);
    let align = 65_536u64; // 64 KiB
    clamped.div_ceil(align) * align
}

/// Returns `true` when `url` is a YouTube video stream eligible for 16-way parallel dynamic
/// 1–4 MiB `&range=` acceleration (with instant zero-loss downgrade to `conns = 1` on HTTP 403).
pub fn is_parallel_youtube_video_gvs_url(url: &str) -> bool {
    is_googlevideo_url(url) && !is_youtube_audio_stream_url(url)
}

fn truncate_staging_file(path: &str) {
    if let Ok(f) = std::fs::OpenOptions::new().write(true).open(path) {
        let _ = f.set_len(0);
    }
}

/// Connection cap for YouTube `googlevideo.com` URLs:
/// - `audio/*`: strictly `conns = 1` when size is unknown or <= 4 MiB
/// - `video/*`: up to `conns = 16` (parallel 1–4 MiB `&range=` with 15ms stagger and 403 downgrade)
pub fn gvs_connection_cap(url: &str) -> u8 {
    if is_youtube_audio_stream_url(url) {
        YT_AUDIO_MAX_CONNECTIONS
    } else {
        YT_VIDEO_PARALLEL_CONNS
    }
}

/// Computes the optimal independent connection count for a YouTube audio track from its known size:
/// - `>= 15 MiB`     -> `min(12, requested_conns)` connections (`chunk = 2 MiB`)
/// - `4 MiB..15 MiB` -> `min(6, requested_conns)` connections (`chunk = 1 MiB`)
/// - `< 4 MiB`       -> `min(2, requested_conns)` connections (`chunk = 512 KiB`)
pub fn compute_yt_audio_conns_for_size_capped(total_bytes: u64, requested_conns: u8) -> u8 {
    let req = requested_conns.clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
    if total_bytes >= YT_AUDIO_LARGE_MIN_BYTES {
        YT_AUDIO_PARALLEL_MAX_CONNS.min(req)
    } else if total_bytes >= YT_AUDIO_MEDIUM_MIN_BYTES {
        6u8.min(req)
    } else {
        2u8.min(req)
    }
}

/// Computes the optimal independent connection count for a YouTube audio track using the
/// full adaptive ceiling (`12` for `>= 15 MiB`, `6` for `4..15 MiB`, `2` for `< 4 MiB`).
pub fn compute_yt_audio_conns_for_size(total_bytes: u64) -> u8 {
    compute_yt_audio_conns_for_size_capped(total_bytes, YT_AUDIO_PARALLEL_MAX_CONNS)
}

/// Computes the matching GVS `&range=` chunk size for a YouTube audio stream by total byte length.
pub fn compute_yt_audio_chunk_bytes(total_bytes: u64) -> u64 {
    if total_bytes >= YT_AUDIO_LARGE_MIN_BYTES {
        YT_AUDIO_CHUNK_BYTES // 2 MiB
    } else if total_bytes >= YT_AUDIO_MEDIUM_MIN_BYTES {
        YT_AUDIO_CHUNK_MEDIUM_BYTES // 1 MiB
    } else if total_bytes >= YT_AUDIO_PARALLEL_MIN_BYTES {
        YT_AUDIO_CHUNK_SMALL_BYTES // 512 KiB
    } else {
        YT_AUDIO_CHUNK_BYTES
    }
}

/// Computes the adaptive GVS connection cap for an audio stream using known size and user budget.
/// Never deducts from the video parent's independent `16/16` connection budget.
pub fn gvs_audio_connection_cap(url: &str, total_bytes: u64, user_conns: u8) -> u8 {
    if is_youtube_audio_stream_url(url) {
        compute_yt_audio_conns_for_size_capped(total_bytes, user_conns)
    } else {
        YT_AUDIO_MAX_CONNECTIONS
    }
}

/// Returns `true` when a YouTube GVS video or audio stream (>= 1 MiB) should use parallel
/// ranged HTTP/1.1 downloads (with instant zero-loss downgrade to `conns = 1` on HTTP 403/429).
pub fn is_parallel_youtube_gvs_eligible(url: &str, total_bytes: u64, max_connections: u8) -> bool {
    (is_parallel_youtube_video_gvs_url(url) && total_bytes >= YT_VIDEO_PARALLEL_MIN_BYTES)
        || (is_youtube_audio_stream_url(url)
            && total_bytes >= YT_AUDIO_PARALLEL_MIN_BYTES
            && max_connections > 1)
}

enum GvsFallbackOutcome {
    Completed,
    Cancelled,
    FallbackToYtDlp,
}

enum GvsAttemptOutcome {
    Done,
    Cancelled,
    Forbidden403,
}

enum GvsInPlaceRefreshOutcome {
    Refreshed { total_bytes: u64 },
    UseYtDlpTrackFallback,
    Cancelled,
}

enum ParallelGvsOutcome {
    Done,
    Cancelled,
    DowngradeToSequential(Vec<bool>, u64),
    FallbackToYtDlp,
}

#[derive(Debug, Error)]
pub enum EngineError {
    #[error("Storage error: {0}")]
    Storage(#[from] StorageError),
    #[error("Network error: {0}")]
    Network(#[from] NetworkError),
    #[error("HTTP error: {0}")]
    Http(#[from] reqwest::Error),
    #[error("Task not found: {0}")]
    TaskNotFound(String),
    #[error("Invalid task state: {0}")]
    InvalidState(String),
    #[error("Invalid URL: {0}")]
    InvalidUrl(String),
}

fn format_engine_error(err: &EngineError) -> String {
    match err {
        EngineError::Http(http_err) => format!("HTTP error: {}", format_error_chain(http_err)),
        EngineError::Network(net_err) => format!("Network error: {}", format_error_chain(net_err)),
        EngineError::Storage(st_err) => format!("Storage error: {}", format_error_chain(st_err)),
        other => format_error_chain(other),
    }
}

fn is_rapid_reset_or_refusal(msg_lower: &str) -> bool {
    msg_lower.contains("connection reset")
        || msg_lower.contains("connection refused")
        || msg_lower.contains("broken pipe")
        || msg_lower.contains("connection closed")
        || msg_lower.contains("unexpected eof")
}

#[derive(Debug, Clone)]
pub struct CreateTaskRequest {
    pub id: Option<String>,
    pub url: String,
    pub file_name: Option<String>,
    pub dest_dir: Option<String>,
    pub protocol: DownloadProtocol,
    pub mime_type: Option<String>,
    pub max_connections: Option<u8>,
    pub custom_headers: HashMap<String, String>,
    pub expected_checksum: Option<String>,
    pub expected_checksum_algo: ChecksumAlgorithm,
    pub piece_manifest: Option<PieceHashManifest>,
    pub integrity_hints: IntegrityHints,
    pub source_video_id: Option<String>,
    pub internal_hidden: bool,
    pub parent_task_id: Option<String>,
    pub child_task_id: Option<String>,
    pub storage_path: Option<String>,
    pub known_total_bytes: Option<u64>,
    pub known_supports_range: Option<bool>,
    pub known_etag: Option<String>,
    pub known_last_modified: Option<String>,
    pub yt_webpage_url: Option<String>,
    pub yt_format_id: Option<String>,
    pub is_audio_track: bool,
    pub needs_ytdlp_resolve: bool,
}

/// Defensive protocol normalization: any `.m3u8` URL, HLS playlist URL, or HLS/MPEGURL
/// MIME type ALWAYS routes to `DownloadProtocol::Hls` regardless of what protocol the
/// caller requested (e.g. `"youtube"` or `"http"`).
pub fn normalize_download_protocol(
    requested: DownloadProtocol,
    url: &str,
    mime_type: Option<&str>,
) -> DownloadProtocol {
    let lower_url = url.trim().to_ascii_lowercase();
    let mime_is_hls = mime_type
        .map(|m| {
            let lm = m.trim().to_ascii_lowercase();
            is_hls_mime(&lm) || lm.contains("hls")
        })
        .unwrap_or(false);
    if lower_url.contains(".m3u8") || is_hls_url(url) || mime_is_hls {
        DownloadProtocol::Hls
    } else {
        requested
    }
}

/// Smooth 2.0-second sliding-window + EWMA (`alpha = 0.35`) throughput estimator eliminating
/// 128/256/512 KiB/s quantization jumps caused by write-buffer flush boundaries.
struct SpeedEstimator {
    samples: VecDeque<(Instant, u64)>,
    smoothed_bps: f64,
}

impl SpeedEstimator {
    fn new(initial_bytes: u64) -> Self {
        let mut samples = VecDeque::with_capacity(SPEED_WINDOW_MAX_SAMPLES + 1);
        samples.push_back((Instant::now(), initial_bytes));
        Self {
            samples,
            smoothed_bps: 0.0,
        }
    }

    fn reset(&mut self, current_bytes: u64) {
        self.samples.clear();
        self.samples.push_back((Instant::now(), current_bytes));
        self.smoothed_bps = 0.0;
    }

    fn sample(&mut self, current_bytes: u64) -> u64 {
        let now = Instant::now();
        if let Some(&(_, last_bytes)) = self.samples.back() {
            if current_bytes < last_bytes {
                self.reset(current_bytes);
                return 0;
            }
        }
        self.samples.push_back((now, current_bytes));
        while self.samples.len() > 2 {
            let too_many = self.samples.len() > SPEED_WINDOW_MAX_SAMPLES;
            let too_old = self
                .samples
                .front()
                .map(|(t, _)| now.duration_since(*t).as_secs_f64() > SPEED_WINDOW_SECS)
                .unwrap_or(false);
            if too_many || too_old {
                self.samples.pop_front();
            } else {
                break;
            }
        }
        if self.samples.len() < 2 {
            return 0;
        }
        let Some(&(window_start_t, window_start_bytes)) = self.samples.front() else {
            return 0;
        };
        let elapsed_secs = now.duration_since(window_start_t).as_secs_f64().max(0.25);
        let delta_bytes = current_bytes.saturating_sub(window_start_bytes);
        let raw_bps = (delta_bytes as f64) / elapsed_secs;
        self.smoothed_bps = if self.smoothed_bps <= 0.0 {
            raw_bps
        } else {
            SPEED_EWMA_ALPHA * raw_bps + (1.0 - SPEED_EWMA_ALPHA) * self.smoothed_bps
        };
        if delta_bytes == 0 && self.smoothed_bps < 64.0 {
            self.smoothed_bps = 0.0;
        }
        self.smoothed_bps.round().max(0.0) as u64
    }
}

struct WorkerSlot {
    connection_index: u8,
    /// Synchronized `(cursor_byte, end_byte)` ownership guard preventing steal-vs-write races.
    range_lock: Mutex<(u64, u64)>,
    /// Last monotonic instant this worker made forward byte progress (for `.onion` stall steals).
    last_progress_at: Mutex<Instant>,
    start_byte: AtomicU64,
    end_byte: AtomicU64,
    cursor_byte: AtomicU64,
    downloaded_bytes: AtomicU64,
    /// Bytes received on the socket and buffered in the per-worker write coalescing buffer
    /// (not yet flushed via `pwrite64`). Added to `downloaded_bytes` and `cursor_byte` in
    /// `snapshot()` so live per-connection progress advances on EVERY chunk read with zero locks.
    pending_bytes: AtomicU64,
    cumulative_written_bytes: AtomicU64,
    live_received_bytes: AtomicU64,
    speed_bps: AtomicU64,
    last_sample_bytes: AtomicU64,
    speed_estimator: Mutex<SpeedEstimator>,
    status: AtomicU8,
    retry_count: AtomicU32,
    /// Per-worker Tor `IsolateSOCKSAuth` circuit epoch (incremented on stall/error to force a fresh circuit).
    circuit_epoch: AtomicU32,
    last_error: RwLock<Option<String>>,
    override_url: RwLock<Option<String>>,
    risk_profile: SegmentRiskProfile,
    in_flight_crc32c: AtomicU32,
    crc32c_bytes: AtomicU64,
    crc32c_valid: AtomicBool,
}

impl WorkerSlot {
    fn new(index: u8, start_byte: u64, end_byte: u64) -> Self {
        Self {
            connection_index: index,
            range_lock: Mutex::new((start_byte, end_byte)),
            last_progress_at: Mutex::new(Instant::now()),
            start_byte: AtomicU64::new(start_byte),
            end_byte: AtomicU64::new(end_byte),
            cursor_byte: AtomicU64::new(start_byte),
            downloaded_bytes: AtomicU64::new(0),
            pending_bytes: AtomicU64::new(0),
            cumulative_written_bytes: AtomicU64::new(0),
            live_received_bytes: AtomicU64::new(0),
            speed_bps: AtomicU64::new(0),
            last_sample_bytes: AtomicU64::new(0),
            speed_estimator: Mutex::new(SpeedEstimator::new(0)),
            status: AtomicU8::new(SegmentStatus::Connecting.as_u8()),
            retry_count: AtomicU32::new(0),
            circuit_epoch: AtomicU32::new(0),
            last_error: RwLock::new(None),
            override_url: RwLock::new(None),
            risk_profile: SegmentRiskProfile::default(),
            in_flight_crc32c: AtomicU32::new(0),
            crc32c_bytes: AtomicU64::new(0),
            crc32c_valid: AtomicBool::new(true),
        }
    }

    fn from_saved(seg: &SegmentProgress) -> Self {
        let cursor = seg.start_byte.saturating_add(seg.downloaded_bytes);
        Self {
            connection_index: seg.connection_index,
            range_lock: Mutex::new((cursor, seg.end_byte)),
            last_progress_at: Mutex::new(Instant::now()),
            start_byte: AtomicU64::new(seg.start_byte),
            end_byte: AtomicU64::new(seg.end_byte),
            cursor_byte: AtomicU64::new(cursor),
            downloaded_bytes: AtomicU64::new(seg.downloaded_bytes),
            pending_bytes: AtomicU64::new(0),
            cumulative_written_bytes: AtomicU64::new(
                seg.cumulative_downloaded_bytes.max(seg.downloaded_bytes),
            ),
            live_received_bytes: AtomicU64::new(
                seg.cumulative_downloaded_bytes.max(seg.downloaded_bytes),
            ),
            speed_bps: AtomicU64::new(0),
            last_sample_bytes: AtomicU64::new(
                seg.cumulative_downloaded_bytes.max(seg.downloaded_bytes),
            ),
            speed_estimator: Mutex::new(SpeedEstimator::new(
                seg.cumulative_downloaded_bytes.max(seg.downloaded_bytes),
            )),
            status: AtomicU8::new(seg.status.as_u8()),
            retry_count: AtomicU32::new(seg.retry_count),
            circuit_epoch: AtomicU32::new(0),
            last_error: RwLock::new(seg.last_error.clone()),
            override_url: RwLock::new(None),
            risk_profile: SegmentRiskProfile::default(),
            in_flight_crc32c: AtomicU32::new(0),
            crc32c_bytes: AtomicU64::new(0),
            crc32c_valid: AtomicBool::new(seg.downloaded_bytes == 0),
        }
    }

    fn set_range(&self, start: u64, end: u64, cursor: u64) {
        let mut range = self.range_lock.lock();
        *range = (cursor, end);
        self.start_byte.store(start, Ordering::Release);
        self.end_byte.store(end, Ordering::Release);
        self.cursor_byte.store(cursor, Ordering::Release);
        *self.last_progress_at.lock() = Instant::now();
    }

    fn drain_remaining_range(&self) -> Option<(u64, u64)> {
        let mut range = self.range_lock.lock();
        let (cur, end) = *range;
        if end == u64::MAX || cur > end {
            return None;
        }
        let finished = end.saturating_add(1);
        range.0 = finished;
        self.cursor_byte.store(finished, Ordering::Release);
        Some((cur, end))
    }

    fn reset_crc32c_tracking(&self, valid: bool) {
        self.in_flight_crc32c.store(0, Ordering::Release);
        self.crc32c_bytes.store(0, Ordering::Release);
        self.crc32c_valid.store(valid, Ordering::Release);
    }

    fn set_status(&self, status: SegmentStatus) {
        self.status.store(status.as_u8(), Ordering::Release);
    }

    fn status(&self) -> SegmentStatus {
        SegmentStatus::from_u8(self.status.load(Ordering::Acquire))
    }

    fn snapshot(&self) -> SegmentProgress {
        let start_byte = self.start_byte.load(Ordering::Acquire);
        let end_byte = self.end_byte.load(Ordering::Acquire);
        let durable_dl = self.downloaded_bytes.load(Ordering::Acquire);
        let pending = self.pending_bytes.load(Ordering::Acquire);
        let durable_cursor = self.cursor_byte.load(Ordering::Acquire);
        let (live_dl, live_cursor) = if end_byte != u64::MAX && end_byte >= start_byte {
            let max_span = end_byte.saturating_sub(start_byte).saturating_add(1);
            (
                durable_dl.saturating_add(pending).min(max_span),
                durable_cursor
                    .saturating_add(pending)
                    .min(end_byte.saturating_add(1)),
            )
        } else {
            (
                durable_dl.saturating_add(pending),
                durable_cursor.saturating_add(pending),
            )
        };
        let cumulative = self
            .live_received_bytes
            .load(Ordering::Acquire)
            .max(self.cumulative_written_bytes.load(Ordering::Acquire));
        SegmentProgress {
            connection_index: self.connection_index,
            start_byte,
            end_byte,
            downloaded_bytes: live_dl,
            speed_bps: self.speed_bps.load(Ordering::Acquire),
            status: self.status(),
            retry_count: self.retry_count.load(Ordering::Acquire),
            last_error: self.last_error.read().clone(),
            current_byte: live_cursor,
            cumulative_downloaded_bytes: cumulative,
        }
    }

    fn risk_snapshot(&self) -> SegmentRiskSnapshot {
        let start = self.start_byte.load(Ordering::Acquire);
        let end = self.end_byte.load(Ordering::Acquire);
        let crc_valid = self.crc32c_valid.load(Ordering::Acquire);
        let crc_bytes = self.crc32c_bytes.load(Ordering::Acquire);
        let crc_opt = if crc_valid && crc_bytes > 0 {
            Some(self.in_flight_crc32c.load(Ordering::Acquire))
        } else {
            None
        };
        self.risk_profile
            .snapshot(self.connection_index, start, end, crc_opt, crc_bytes)
    }
}

struct TaskState {
    task: RwLock<DownloadTask>,
    slots: RwLock<Vec<Arc<WorkerSlot>>>,
    repair_queue: Mutex<VecDeque<RepairOrder>>,
    integrity_hints: RwLock<IntegrityHints>,
    probe_headers: RwLock<Option<ProbeIntegrityHeaders>>,
    integrity_engine: RwLock<Option<Arc<IntegrityEngine>>>,
    source_video_id: RwLock<Option<String>>,
    yt_webpage_url: RwLock<Option<String>>,
    yt_format_id: RwLock<Option<String>>,
    is_audio_track: AtomicBool,
    yt_is_hls_or_dash: AtomicBool,
    needs_ytdlp_resolve: AtomicBool,
    yt_refreshed_from_ytdlp: AtomicBool,
    serialized_gvs_pair: AtomicBool,
    total_downloaded: AtomicU64,
    /// Packet-level live received byte counter incremented immediately on every `stream.next().await`
    /// read BEFORE disk write coalescing so real-time speed and progress update smoothly at 250ms.
    live_downloaded_bytes: Arc<AtomicU64>,
    estimated_total_bytes: AtomicU64,
    aggregate_speed_bps: AtomicU64,
    avg_speed_bps: AtomicU64,
    eta_seconds: AtomicU64,
    speed_estimator: Mutex<SpeedEstimator>,
    /// Rolling 60-sample aggregate throughput ring buffer (updated strictly on 250ms ticks).
    speed_history_bps: Mutex<VecDeque<u64>>,
    /// Compact FNV-1a digest of worker statuses/ranges/retries to detect structural updates.
    last_slot_telemetry_digest: AtomicU64,
    base_duration_secs: AtomicU64,
    started_at: RwLock<Option<Instant>>,
    is_running: AtomicBool,
    cancelled: AtomicBool,
    cancel_tx: Mutex<Option<watch::Sender<bool>>>,
    abort_handle: Mutex<Option<tokio::task::AbortHandle>>,
    completion_waiters: Mutex<Vec<oneshot::Sender<Result<(), String>>>>,
    active_run_slot: Mutex<Option<Weak<RunningTaskSlot>>>,
    onion_slice_handoffs: AtomicU32,
    onion_restart_single_stream: AtomicBool,
    onion_single_stream_restarted: AtomicBool,
    onion_allowed_conns: AtomicU8,
    onion_max_concurrency: AtomicUsize,
    onion_error_timestamps: Mutex<VecDeque<Instant>>,
    onion_last_error_at: Mutex<Option<Instant>>,
    onion_last_recovery_at: Mutex<Option<Instant>>,
    onion_park_notify: Arc<Notify>,
    /// Live byte-0 HTTP 200 response captured when a ranged `.onion` origin ignored `Range:`.
    onion_handoff_http200_resp: Mutex<Option<Response>>,
    /// Dynamic runtime concurrency target initialized to the user's selected count (e.g., 16)
    /// and automatically halved (16 -> 8 -> 4 -> 2 -> 1) only if the server throttles requests.
    target_concurrency: AtomicUsize,
    throttle_stepdown_at: Mutex<Option<Instant>>,
    /// Set to true on the first non-empty payload chunk received during the active run.
    first_bytes_received: AtomicBool,
    /// Monotonic start instant for diagnostic elapsed-ms logs (`first_bytes_received`, completion).
    launch_instant: RwLock<Instant>,
    /// Merged inclusive `[start, end]` intervals of bytes actually written via `pwrite64`.
    written_intervals: Mutex<Vec<(u64, u64)>>,
    /// Pinned per-task routing mode captured when the task is created/started:
    /// - `.onion` tasks ALWAYS pin to `true` (dedicated Tor SOCKS5h).
    /// - Clearnet YouTube/GoogleVideo tasks ALWAYS pin to `false` (direct clearnet) so toggling
    ///   global Orbot ON mid-download never breaks IP-bound GVS URLs.
    /// - Other clearnet tasks snapshot `network.is_orbot_enabled()` at task start.
    pinned_use_tor: AtomicBool,
}

/// RAII execution slot guaranteeing `is_running`, `running_task_ids`, speed, ETA, `started_at`,
/// `cancel_tx`, and `abort_handle` are ALWAYS cleaned up ONLY once BOTH the async runner AND
/// any `spawn_blocking` `yt-dlp` subprocess for `task_id` have completely exited.
struct RunningTaskSlot {
    state: Arc<TaskState>,
    running_task_ids: Arc<DashSet<String>>,
    task_id: String,
}

impl Drop for RunningTaskSlot {
    fn drop(&mut self) {
        let elapsed_total = self.state.current_duration_secs();
        self.state
            .base_duration_secs
            .store(elapsed_total, Ordering::Release);
        *self.state.started_at.write() = None;
        self.state.aggregate_speed_bps.store(0, Ordering::Release);
        self.state
            .eta_seconds
            .store(ETA_NONE_SENTINEL, Ordering::Release);
        let durable = self.state.total_downloaded.load(Ordering::Acquire);
        self.state
            .live_downloaded_bytes
            .store(durable, Ordering::Release);
        self.state.speed_estimator.lock().reset(durable);
        if let Some(slots) = self.state.slots.try_read() {
            for slot in slots.iter() {
                slot.pending_bytes.store(0, Ordering::Release);
                slot.speed_bps.store(0, Ordering::Release);
            }
        }
        *self.state.cancel_tx.lock() = None;
        *self.state.abort_handle.lock() = None;
        *self.state.active_run_slot.lock() = None;
        self.state.is_running.store(false, Ordering::Release);
        self.running_task_ids.remove(&self.task_id);
        crate::bump_state_version();
    }
}

impl TaskState {
    fn new(
        task: DownloadTask,
        hints: IntegrityHints,
        source_video_id: Option<String>,
        yt_webpage_url: Option<String>,
        yt_format_id: Option<String>,
        is_audio_track: bool,
        yt_is_hls_or_dash: bool,
        needs_ytdlp_resolve: bool,
        pinned_use_tor: bool,
    ) -> Arc<Self> {
        let downloaded = task.downloaded_bytes;
        let total = task.total_bytes;
        let duration = task.duration_secs;
        let initial_conns = task.max_connections.clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
        let saved_slots: Vec<Arc<WorkerSlot>> = task
            .segments
            .iter()
            .map(|s| Arc::new(WorkerSlot::from_saved(s)))
            .collect();
        Arc::new(Self {
            task: RwLock::new(task),
            slots: RwLock::new(saved_slots),
            repair_queue: Mutex::new(VecDeque::new()),
            integrity_hints: RwLock::new(hints),
            probe_headers: RwLock::new(None),
            integrity_engine: RwLock::new(None),
            source_video_id: RwLock::new(source_video_id),
            yt_webpage_url: RwLock::new(yt_webpage_url),
            yt_format_id: RwLock::new(yt_format_id),
            is_audio_track: AtomicBool::new(is_audio_track),
            yt_is_hls_or_dash: AtomicBool::new(yt_is_hls_or_dash),
            needs_ytdlp_resolve: AtomicBool::new(needs_ytdlp_resolve),
            yt_refreshed_from_ytdlp: AtomicBool::new(false),
            serialized_gvs_pair: AtomicBool::new(false),
            total_downloaded: AtomicU64::new(downloaded),
            live_downloaded_bytes: Arc::new(AtomicU64::new(downloaded)),
            estimated_total_bytes: AtomicU64::new(total),
            aggregate_speed_bps: AtomicU64::new(0),
            avg_speed_bps: AtomicU64::new(0),
            eta_seconds: AtomicU64::new(ETA_NONE_SENTINEL),
            speed_estimator: Mutex::new(SpeedEstimator::new(downloaded)),
            speed_history_bps: Mutex::new(VecDeque::with_capacity(SPEED_HISTORY_MAX_SAMPLES)),
            last_slot_telemetry_digest: AtomicU64::new(0),
            base_duration_secs: AtomicU64::new(duration),
            started_at: RwLock::new(None),
            is_running: AtomicBool::new(false),
            cancelled: AtomicBool::new(false),
            cancel_tx: Mutex::new(None),
            abort_handle: Mutex::new(None),
            completion_waiters: Mutex::new(Vec::new()),
            active_run_slot: Mutex::new(None),
            onion_slice_handoffs: AtomicU32::new(0),
            onion_restart_single_stream: AtomicBool::new(false),
            onion_single_stream_restarted: AtomicBool::new(false),
            onion_allowed_conns: AtomicU8::new(initial_conns),
            onion_max_concurrency: AtomicUsize::new(usize::from(initial_conns)),
            onion_error_timestamps: Mutex::new(VecDeque::with_capacity(8)),
            onion_last_error_at: Mutex::new(None),
            onion_last_recovery_at: Mutex::new(None),
            onion_park_notify: Arc::new(Notify::new()),
            onion_handoff_http200_resp: Mutex::new(None),
            target_concurrency: AtomicUsize::new(usize::from(initial_conns)),
            throttle_stepdown_at: Mutex::new(None),
            first_bytes_received: AtomicBool::new(false),
            launch_instant: RwLock::new(Instant::now()),
            written_intervals: Mutex::new(Vec::new()),
            pinned_use_tor: AtomicBool::new(pinned_use_tor),
        })
    }

    /// Immediately accounts incoming network packet bytes BEFORE 128 KiB disk write coalescing.
    #[inline]
    fn add_live_packet_bytes(&self, slot: &WorkerSlot, delta: u64, cap_total: u64) {
        if delta == 0 {
            return;
        }
        slot.live_received_bytes
            .fetch_add(delta, Ordering::Relaxed);
        if cap_total > 0 {
            let _ = self.live_downloaded_bytes.try_update(
                Ordering::Relaxed,
                Ordering::Relaxed,
                |cur| Some(cur.saturating_add(delta).min(cap_total)),
            );
        } else {
            self.live_downloaded_bytes
                .fetch_add(delta, Ordering::Relaxed);
        }
    }

    /// Synchronizes both durable and live downloaded byte counters (used on start, reset, truncate, or completion).
    fn sync_downloaded_bytes(&self, bytes: u64) {
        let prev_live = self.live_downloaded_bytes.swap(bytes, Ordering::Release);
        self.total_downloaded.store(bytes, Ordering::Release);
        if bytes < prev_live {
            self.speed_estimator.lock().reset(bytes);
        }
    }

    /// Notifies all registered one-shot adaptive pair coordinators of a terminal outcome
    /// (`Ok(())` on `Completed`, `Err(reason)` on `Failed`/`Deleted`/`Cancelled`).
    fn notify_terminal(&self, outcome: Result<(), String>) {
        let waiters: Vec<oneshot::Sender<Result<(), String>>> = {
            let mut guard = self.completion_waiters.lock();
            std::mem::take(&mut *guard)
        };
        for tx in waiters {
            let _ = tx.send(outcome.clone());
        }
    }

    /// Immediately marks the task cancelled, notifies all `cancel_rx` waiters, and `.abort()`s
    /// any active Tokio task handle so a failed/cancelled/paused task can NEVER resurrect.
    fn trigger_cancel_and_abort(&self) {
        self.cancelled.store(true, Ordering::Release);
        if let Some(tx) = self.cancel_tx.lock().take() {
            let _ = tx.send(true);
        }
        if let Some(handle) = self.abort_handle.lock().take() {
            handle.abort();
        }
    }

    fn current_duration_secs(&self) -> u64 {
        let base = self.base_duration_secs.load(Ordering::Acquire);
        let live = self
            .started_at
            .read()
            .map(|inst| inst.elapsed().as_secs())
            .unwrap_or(0);
        base.saturating_add(live)
    }

    fn current_duration_secs_f64(&self) -> f64 {
        let base = self.base_duration_secs.load(Ordering::Acquire) as f64;
        let live = self
            .started_at
            .read()
            .map(|inst| inst.elapsed().as_secs_f64())
            .unwrap_or(0.0);
        base + live
    }

    fn record_speed_history_sample(&self, speed_bps: u64) {
        let mut hist = self.speed_history_bps.lock();
        if hist.len() >= SPEED_HISTORY_MAX_SAMPLES {
            hist.pop_front();
        }
        hist.push_back(speed_bps);
    }

    fn snapshot(&self) -> DownloadTask {
        let mut t = self.task.read().clone();
        let slots = self.slots.read();
        let mut active_conns: u16 = 0;
        if !slots.is_empty() {
            let mut segs = Vec::with_capacity(slots.len());
            for s in slots.iter() {
                let seg = s.snapshot();
                if is_connection_in_flight(seg.status) {
                    active_conns = active_conns.saturating_add(1);
                }
                segs.push(seg);
            }
            t.segments = segs;
        }
        drop(slots);
        if let Some(ref integrity) = *self.integrity_engine.read() {
            t.integrity = integrity.telemetry_snapshot();
        }
        let est_total = self.estimated_total_bytes.load(Ordering::Relaxed);
        if est_total > 0 {
            t.total_bytes = est_total;
        }
        let durable = self.total_downloaded.load(Ordering::Relaxed);
        let running = self.is_running.load(Ordering::Relaxed);
        let live = if running {
            self.live_downloaded_bytes
                .load(Ordering::Relaxed)
                .max(durable)
        } else {
            durable
        };
        t.downloaded_bytes = if t.total_bytes > 0 {
            live.min(t.total_bytes)
        } else {
            live
        };
        t.speed_bps = self.aggregate_speed_bps.load(Ordering::Relaxed);
        t.avg_speed_bps = self.avg_speed_bps.load(Ordering::Relaxed);
        t.eta_seconds = if running && t.speed_bps > 0 {
            match self.eta_seconds.load(Ordering::Relaxed) {
                ETA_NONE_SENTINEL => None,
                secs => Some(secs),
            }
        } else {
            None
        };
        t.duration_secs = self.current_duration_secs();
        t.active_connections = if running { active_conns } else { 0 };
        t.target_connections = self
            .target_concurrency
            .load(Ordering::Relaxed)
            .min(u16::MAX as usize) as u16;
        t.speed_history_bps = self.speed_history_bps.lock().iter().copied().collect();
        t
    }
}

/// IDM-style dynamic work-stealing multi-segment download engine with permanent in-place
/// pre-allocation and the 4-Tier Adaptive Merkle & Composable Verification Engine.
pub struct SegmentEngine {
    storage: Arc<StorageDb>,
    network: Arc<NetworkManager>,
    media_fetcher: Arc<MediaFetcher>,
    post_repair_engine: Arc<PostChecksumRepairEngine>,
    settings: Arc<RwLock<AppSettings>>,
    fallback_download_dir: PathBuf,
    tasks: DashMap<String, Arc<TaskState>>,
    /// Newest-first cached task list updated only on insert/delete/restore so the
    /// `@FastNative` `DirectByteBuffer` snapshot writer reads without touching `DashMap`.
    cached_task_order: RwLock<Vec<(String, Arc<TaskState>)>>,
    /// Atomic per-task execution lock guaranteeing the same `task_id` NEVER spawns concurrent
    /// runners or overlapping `yt-dlp` fallback processes (`Process ID already exists`).
    running_task_ids: Arc<DashSet<String>>,
    concurrency_limit: RwLock<Arc<Semaphore>>,
    next_id_seq: AtomicU64,
    /// When a GVS endpoint rejects concurrent requests with HTTP 429, temporarily fall back to
    /// serialized audio-then-video scheduling for adaptive pairs.
    gvs_prefer_serialized_until: Mutex<Option<Instant>>,
}

impl SegmentEngine {
    pub fn should_serialize_gvs_pair(&self) -> bool {
        let mut guard = self.gvs_prefer_serialized_until.lock();
        if let Some(until) = *guard {
            if Instant::now() < until {
                return true;
            }
            *guard = None;
        }
        false
    }

    pub fn note_gvs_rate_limited(&self) {
        let mut guard = self.gvs_prefer_serialized_until.lock();
        *guard = Some(Instant::now() + GVS_SERIALIZED_COOLDOWN);
    }

    pub fn new(
        storage: Arc<StorageDb>,
        network: Arc<NetworkManager>,
        media_fetcher: Arc<MediaFetcher>,
        settings: Arc<RwLock<AppSettings>>,
        fallback_download_dir: PathBuf,
    ) -> Result<Arc<Self>, EngineError> {
        let max_conc = settings.read().max_concurrent_downloads.clamp(1, 16) as usize;
        let post_repair_engine = PostChecksumRepairEngine::new(Arc::clone(&network));
        let engine = Arc::new(Self {
            storage: Arc::clone(&storage),
            network,
            media_fetcher,
            post_repair_engine,
            settings,
            fallback_download_dir,
            tasks: DashMap::new(),
            cached_task_order: RwLock::new(Vec::new()),
            running_task_ids: Arc::new(DashSet::new()),
            concurrency_limit: RwLock::new(Arc::new(Semaphore::new(max_conc))),
            next_id_seq: AtomicU64::new(1),
            gvs_prefer_serialized_until: Mutex::new(None),
        });

        let restored = storage.load_all_tasks()?;
        for task in restored {
            let parsed_resolve = parse_ytdlp_resolve_uri(&task.url);
            let restored_vid = task
                .youtube_video_id
                .clone()
                .or_else(|| parsed_resolve.as_ref().map(|(v, _)| v.clone()))
                .or_else(|| extract_youtube_video_id(&task.url));
            let hints = IntegrityHints {
                piece_manifest: task.piece_manifest.clone(),
                expected_checksum: task.expected_checksum.clone(),
                expected_checksum_algo: Some(task.expected_checksum_algo),
                ..IntegrityHints::default()
            };
            let restored_webpage = restored_vid
                .as_deref()
                .map(|vid| format!("https://www.youtube.com/watch?v={vid}"));
            let restored_format_id = extract_gvs_itag(&task.url)
                .map(|i| i.to_string())
                .or_else(|| parsed_resolve.as_ref().map(|(_, f)| f.clone()));
            let restored_is_audio = is_youtube_audio_stream_url(&task.url)
                || task
                    .storage_path
                    .as_deref()
                    .is_some_and(|p| p.ends_with(".audio.part"))
                || matches!(
                    restored_format_id.as_deref(),
                    Some("139" | "140" | "141" | "249" | "250" | "251" | "256" | "258" | "599" | "600")
                );
            let restored_is_hls_or_dash = is_youtube_or_googlevideo_host(&task.url)
                && is_sabr_or_youtube_hls_url(&task.url, task.protocol);
            let restored_needs_resolve = is_ytdlp_resolve_uri(&task.url);
            let restored_use_tor =
                compute_pinned_use_tor(&task.url, engine.network.is_orbot_enabled());
            engine.tasks.insert(
                task.id.clone(),
                TaskState::new(
                    task,
                    hints,
                    restored_vid,
                    restored_webpage,
                    restored_format_id,
                    restored_is_audio,
                    restored_is_hls_or_dash,
                    restored_needs_resolve,
                    restored_use_tor,
                ),
            );
        }
        engine.refresh_task_order_cache();
        Ok(engine)
    }

    fn refresh_task_order_cache(&self) {
        let mut entries: Vec<(u64, String, Arc<TaskState>)> = self
            .tasks
            .iter()
            .map(|e| {
                let created = e.value().task.read().created_at_epoch;
                (created, e.key().clone(), Arc::clone(e.value()))
            })
            .collect();
        entries.sort_by(|a, b| b.0.cmp(&a.0));
        let ordered = entries
            .into_iter()
            .map(|(_, id, state)| (id, state))
            .collect();
        *self.cached_task_order.write() = ordered;
    }

    pub fn resolve_writable_dir(&self, preferred: &str) -> Result<(String, bool), EngineError> {
        Ok(resolve_writable_download_dir(
            preferred,
            &self.fallback_download_dir,
        )?)
    }

    fn settings_snapshot(&self) -> AppSettings {
        self.settings.read().clone()
    }

    pub fn update_concurrency_limit(&self, max_concurrent: u8) {
        let clamped = max_concurrent.clamp(1, 16) as usize;
        *self.concurrency_limit.write() = Arc::new(Semaphore::new(clamped));
    }

    pub fn next_generated_task_id(&self) -> String {
        let seq = self.next_id_seq.fetch_add(1, Ordering::Relaxed);
        format!("dl_{}_{}", now_epoch_secs(), seq)
    }

    fn create_task_internal(
        &self,
        req: CreateTaskRequest,
    ) -> Result<(DownloadTask, Arc<TaskState>, bool), EngineError> {
        let parsed =
            Url::parse(req.url.trim()).map_err(|e| EngineError::InvalidUrl(e.to_string()))?;
        let settings_snap = self.settings.read().clone();

        let id = req.id.unwrap_or_else(|| {
            let seq = self.next_id_seq.fetch_add(1, Ordering::Relaxed);
            format!("dl_{}_{}", now_epoch_secs(), seq)
        });

        let effective_protocol = normalize_download_protocol(
            req.protocol,
            req.url.trim(),
            req.mime_type.as_deref(),
        );

        let url_trimmed = req.url.trim();
        let is_gvs = is_googlevideo_url(url_trimmed);
        let is_onion = is_onion_url(url_trimmed);
        let clean_url = if is_gvs {
            strip_gvs_transient_params(url_trimmed)
        } else {
            url_trimmed.to_string()
        };

        // Canonical URL deduplication for direct `.onion` downloads so duplicate browser
        // triggers reuse the active task instead of splitting/creating two parallel files.
        let is_public_direct = req.storage_path.is_none()
            && req.child_task_id.is_none()
            && !req.internal_hidden;
        if is_public_direct && is_onion && !is_gvs {
            let canonical_target = canonicalize_media_url(&clean_url);
            for entry in self.tasks.iter() {
                let existing_state = entry.value();
                let existing_task = existing_state.task.read();
                if !existing_task.internal_hidden
                    && matches!(
                        existing_task.status,
                        DownloadStatus::Downloading | DownloadStatus::Verifying
                    )
                    && canonicalize_media_url(&existing_task.url) == canonical_target
                {
                    let reused = existing_task.clone();
                    let reused_state = Arc::clone(existing_state);
                    drop(existing_task);
                    info!(
                        "Reusing active .onion download task {} for duplicate canonical URL '{}'",
                        reused.id,
                        truncate_url_for_log(&canonical_target)
                    );
                    return Ok((reused, reused_state, true));
                }
            }
        }

        // Consult 5-minute/10-minute TTL probed metadata & yt-dlp stream caches to eliminate
        // duplicate initial HTTP probes on Download click.
        let cached_probe = self.media_fetcher.lookup_probed_metadata(&clean_url);
        let ytdlp_ctx = self.media_fetcher.lookup_ytdlp_stream_context(&clean_url);
        let preknown_total_bytes = req
            .known_total_bytes
            .filter(|&b| b > 0)
            .or_else(|| ytdlp_ctx.as_ref().map(|c| c.total_bytes).filter(|&b| b > 0))
            .or_else(|| cached_probe.as_ref().map(|p| p.total_bytes).filter(|&b| b > 0))
            .or_else(|| if is_gvs { parse_gvs_clen(&clean_url) } else { None })
            .unwrap_or(0);
        let preknown_supports_range = req
            .known_supports_range
            .or_else(|| cached_probe.as_ref().map(|p| p.supports_range))
            .unwrap_or(is_gvs);
        let preknown_etag = req
            .known_etag
            .clone()
            .filter(|s| is_strong_etag(s))
            .or_else(|| {
                cached_probe
                    .as_ref()
                    .and_then(|p| p.etag.clone())
                    .filter(|s| is_strong_etag(s))
            });
        let preknown_last_modified = req
            .known_last_modified
            .clone()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| {
                cached_probe
                    .as_ref()
                    .and_then(|p| p.last_modified.clone())
                    .filter(|s| !s.trim().is_empty())
            });

        let mut file_name = req
            .file_name
            .filter(|n| !n.trim().is_empty())
            .or_else(|| {
                cached_probe
                    .as_ref()
                    .map(|p| p.filename.clone())
                    .filter(|n| !n.trim().is_empty())
            })
            .map(|n| sanitize_filename(&n))
            .filter(|n| !n.is_empty())
            .unwrap_or_else(|| derive_filename_from_url(&parsed));

        if effective_protocol == DownloadProtocol::Hls {
            file_name = normalize_hls_filename(&file_name);
        }

        let preferred_dir = req
            .dest_dir
            .filter(|d| !d.trim().is_empty())
            .unwrap_or_else(|| settings_snap.default_download_dir.clone());

        let (resolved_dir, used_fallback) = self.resolve_writable_dir(&preferred_dir)?;
        let final_path = if is_public_direct {
            let unique_path = self.resolve_unique_task_output_path(&resolved_dir, &file_name, &id);
            if let Some(unique_name) = Path::new(&unique_path)
                .file_name()
                .and_then(|n| n.to_str())
                .filter(|s| !s.is_empty())
            {
                file_name = unique_name.to_string();
            }
            unique_path
        } else {
            join_download_path(&resolved_dir, &file_name)
        };

        // Direct `.onion` downloads stage inside a single hidden `.ofapart` file and are
        // atomically published into the public Downloads directory ONLY after 100% byte-coverage
        // and container magic-byte/box verification pass.
        let resolved_storage_path = if is_public_direct && is_onion && !is_gvs {
            let staging_dir = self.fallback_download_dir.join("onion_staging");
            let _ = std::fs::create_dir_all(&staging_dir);
            Some(staging_dir.join(format!("{id}.ofapart")).to_string_lossy().to_string())
        } else {
            req.storage_path
        };

        let mut max_conns = req
            .max_connections
            .unwrap_or(settings_snap.default_connections)
            .clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
        if is_gvs {
            if is_youtube_audio_stream_url(&clean_url) {
                max_conns = compute_yt_audio_conns_for_size_capped(preknown_total_bytes, max_conns);
            } else {
                max_conns = max_conns.clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
            }
        } else if effective_protocol == DownloadProtocol::Hls && is_googlevideo_url(&clean_url) {
            max_conns = max_conns.min(yt_hls_connections(req.is_audio_track)).max(1);
        }

        let mut merged_custom_headers = ytdlp_ctx
            .as_ref()
            .map(|c| c.headers.clone())
            .unwrap_or_default();
        let ctx_has_ua = merged_custom_headers
            .keys()
            .any(|k| k.eq_ignore_ascii_case("user-agent"));
        for (k, v) in req.custom_headers {
            if is_gvs && ctx_has_ua && k.eq_ignore_ascii_case("user-agent") {
                continue;
            }
            merged_custom_headers.retain(|ek, _| !ek.eq_ignore_ascii_case(&k));
            merged_custom_headers.insert(k, v);
        }
        let sanitized_headers = if is_gvs {
            sanitize_youtube_stream_headers(&clean_url, &merged_custom_headers)
        } else {
            strip_poisoned_browser_headers(&merged_custom_headers)
        };

        let expected_algo = match (&req.expected_checksum, req.expected_checksum_algo) {
            (Some(hex), ChecksumAlgorithm::None) => ChecksumAlgorithm::infer_from_hex(hex),
            (_, explicit) => explicit,
        };

        let mut hints = req.integrity_hints;
        if hints.piece_manifest.is_none() {
            hints.piece_manifest = req.piece_manifest.clone();
        }
        if hints.expected_checksum.is_none() {
            hints.expected_checksum = req.expected_checksum.clone();
        }
        if hints.expected_checksum_algo.is_none() {
            hints.expected_checksum_algo = Some(expected_algo);
        }

        info!(
            "Enqueuing download task_id={} protocol={:?} conns={} onion={} known_bytes={} range={} fallback_dir={} final_path='{}' url='{}'",
            id,
            effective_protocol,
            max_conns,
            is_onion,
            preknown_total_bytes,
            preknown_supports_range,
            used_fallback,
            final_path,
            truncate_url_for_log(&clean_url)
        );

        let resolved_video_id = req
            .source_video_id
            .clone()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| ytdlp_ctx.as_ref().map(|c| c.video_id.clone()).filter(|s| !s.is_empty()))
            .or_else(|| extract_youtube_video_id(&clean_url));

        let resolved_yt_webpage = req
            .yt_webpage_url
            .clone()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| ytdlp_ctx.as_ref().map(|c| c.webpage_url.clone()).filter(|s| !s.is_empty()))
            .or_else(|| {
                resolved_video_id
                    .as_deref()
                    .map(|vid| format!("https://www.youtube.com/watch?v={vid}"))
            });

        let resolved_yt_format_id = req
            .yt_format_id
            .clone()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| ytdlp_ctx.as_ref().map(|c| c.format_id.clone()).filter(|s| !s.is_empty()))
            .or_else(|| extract_gvs_itag(&clean_url).map(|i| i.to_string()));

        let resolved_is_audio = req.is_audio_track
            || ytdlp_ctx.as_ref().map(|c| c.is_audio).unwrap_or(false)
            || is_youtube_audio_stream_url(&clean_url);

        let initial_slots: Vec<Arc<WorkerSlot>> = if effective_protocol == DownloadProtocol::Http && !is_gvs {
            if preknown_total_bytes > 0 && preknown_supports_range {
                let effective_conns = resolve_effective_connections(
                    max_conns,
                    preknown_total_bytes,
                    true,
                    is_onion,
                );
                build_initial_slots(preknown_total_bytes, true, effective_conns)
            } else {
                build_connecting_slots(max_conns)
            }
        } else {
            Vec::new()
        };
        let initial_segments: Vec<SegmentProgress> =
            initial_slots.iter().map(|s| s.snapshot()).collect();
        let initial_active_conns = initial_segments
            .iter()
            .filter(|s| is_connection_in_flight(s.status))
            .count()
            .min(u16::MAX as usize) as u16;

        let task = DownloadTask {
            id: id.clone(),
            name: file_name.clone(),
            url: clean_url,
            final_path,
            protocol: effective_protocol,
            status: DownloadStatus::Downloading,
            total_bytes: preknown_total_bytes,
            downloaded_bytes: 0,
            speed_bps: 0,
            eta_seconds: None,
            duration_secs: 0,
            created_at_epoch: now_epoch_secs(),
            completed_at_epoch: None,
            max_connections: max_conns,
            supports_range: preknown_supports_range,
            custom_headers: sanitized_headers,
            expected_checksum: req.expected_checksum,
            expected_checksum_algo: expected_algo,
            computed_checksums: Default::default(),
            piece_manifest: req.piece_manifest,
            integrity: IntegrityTelemetry::default(),
            post_checksum_report: None,
            pending_mux: None,
            files: vec![TaskFileEntry {
                index: 0,
                relative_path: file_name,
                size_bytes: preknown_total_bytes,
                downloaded_bytes: 0,
                selected: true,
            }],
            segments: initial_segments,
            error_message: None,
            internal_hidden: req.internal_hidden,
            parent_task_id: req.parent_task_id,
            child_task_id: req.child_task_id,
            storage_path: resolved_storage_path,
            youtube_video_id: resolved_video_id.clone(),
            active_connections: initial_active_conns,
            target_connections: u16::from(max_conns),
            avg_speed_bps: 0,
            speed_history_bps: Vec::new(),
        };

        let is_yt_target = is_youtube_or_googlevideo_host(&task.url)
            || is_ytdlp_resolve_uri(&task.url)
            || resolved_yt_webpage
                .as_deref()
                .is_some_and(is_youtube_or_googlevideo_host);
        let resolved_is_hls_or_dash = is_yt_target
            && (ytdlp_ctx
                .as_ref()
                .map(|c| c.is_hls_or_dash)
                .unwrap_or(false)
                || is_sabr_or_youtube_hls_url(&task.url, task.protocol));

        // Persist parent row synchronously BEFORE launching background workers/telemetry ticks
        self.storage.upsert_task(&task)?;
        let resolved_needs_ytdlp =
            req.needs_ytdlp_resolve || is_ytdlp_resolve_uri(&task.url);
        let pinned_use_tor = compute_pinned_use_tor(&task.url, self.network.is_orbot_enabled());
        let state = TaskState::new(
            task.clone(),
            hints,
            resolved_video_id,
            resolved_yt_webpage,
            resolved_yt_format_id,
            resolved_is_audio,
            resolved_is_hls_or_dash,
            resolved_needs_ytdlp,
            pinned_use_tor,
        );
        if !initial_slots.is_empty() {
            *state.slots.write() = initial_slots;
        }
        if preknown_etag.is_some() || preknown_last_modified.is_some() {
            *state.probe_headers.write() = Some(ProbeIntegrityHeaders {
                etag: preknown_etag,
                last_modified: preknown_last_modified,
                ..ProbeIntegrityHeaders::default()
            });
        }
        self.tasks.insert(id, Arc::clone(&state));
        self.refresh_task_order_cache();
        crate::bump_state_version();
        Ok((task, state, false))
    }

    pub fn create_and_start_task(
        self: &Arc<Self>,
        rt: &tokio::runtime::Handle,
        req: CreateTaskRequest,
    ) -> Result<DownloadTask, EngineError> {
        let (task, state, reused) = self.create_task_internal(req)?;
        if !reused {
            self.spawn_task_runner(rt, state);
        }
        Ok(task)
    }

    /// Creates and persists a task in `Downloading` state without immediately spawning its socket
    /// worker (used to serialize YouTube adaptive audio -> video so we never burst parallel GVS sockets).
    pub fn create_task_deferred(&self, req: CreateTaskRequest) -> Result<DownloadTask, EngineError> {
        let (task, state, _reused) = self.create_task_internal(req)?;
        state.serialized_gvs_pair.store(true, Ordering::Release);
        Ok(task)
    }

    /// Registers a deterministic `oneshot` listener that resolves the instant `task_id` reaches a
    /// terminal state (`Ok(())` on `Completed`, `Err(reason)` on `Failed`/`Deleted`/`Cancelled`).
    /// Resolves immediately if the task is already terminal or missing.
    pub fn subscribe_task_completion(&self, task_id: &str) -> oneshot::Receiver<Result<(), String>> {
        let (tx, rx) = oneshot::channel();
        let Some(state) = self.tasks.get(task_id).map(|e| Arc::clone(e.value())) else {
            let _ = tx.send(Err("Task was removed".to_string()));
            return rx;
        };
        let mut waiters = state.completion_waiters.lock();
        let task = state.task.read();
        match task.status {
            DownloadStatus::Completed => {
                let _ = tx.send(Ok(()));
            }
            DownloadStatus::Failed => {
                let reason = task
                    .error_message
                    .clone()
                    .filter(|s| !s.trim().is_empty())
                    .unwrap_or_else(|| "Download failed".to_string());
                let _ = tx.send(Err(reason));
            }
            _ => {
                waiters.push(tx);
            }
        }
        rx
    }

    /// Starts a previously deferred task ONLY if it still exists in memory & SQLite, has not
    /// been cancelled/failed/paused, and its paired hidden audio child (if any) is `Completed`!
    pub fn start_deferred_task(
        self: &Arc<Self>,
        rt: &tokio::runtime::Handle,
        task_id: &str,
    ) -> bool {
        let Some(state) = self.tasks.get(task_id).map(|e| Arc::clone(e.value())) else {
            return false;
        };
        if state.cancelled.load(Ordering::Acquire) || self.storage.is_task_terminal_or_missing(task_id) {
            return false;
        }
        let (status, child_id_opt) = {
            let t = state.task.read();
            (t.status, t.child_task_id.clone())
        };
        if status != DownloadStatus::Downloading {
            return false;
        }
        if let Some(ref cid) = child_id_opt {
            let Some(child_state) = self.tasks.get(cid).map(|e| Arc::clone(e.value())) else {
                return false;
            };
            let child_status = child_state.task.read().status;
            if child_state.cancelled.load(Ordering::Acquire)
                || child_status != DownloadStatus::Completed
            {
                return false;
            }
        }
        self.spawn_task_runner(rt, state);
        true
    }

    pub fn pause_task(&self, task_id: &str) -> Result<(), EngineError> {
        let state = {
            let entry = self
                .tasks
                .get(task_id)
                .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
            Arc::clone(entry.value())
        };

        state.trigger_cancel_and_abort();
        let _ = crate::cancel_ytdlp_download_from_native(task_id);

        let (status, child_id) = {
            let task = state.task.read();
            (task.status, task.child_task_id.clone())
        };
        if matches!(status, DownloadStatus::Failed | DownloadStatus::Completed) {
            // A finished video can still have a running audio child.
            if let Some(child_id) = child_id.filter(|c| c != task_id) {
                let _ = self.pause_task(&child_id);
            }
            return Ok(());
        }

        let snap = {
            let mut task = state.task.write();
            if task.status == DownloadStatus::Downloading || task.status == DownloadStatus::Verifying
            {
                task.status = DownloadStatus::Paused;
            }
            state.aggregate_speed_bps.store(0, Ordering::Release);
            state.record_speed_history_sample(0);
            let dur = state.current_duration_secs();
            state.base_duration_secs.store(dur, Ordering::Release);
            *state.started_at.write() = None;
            task.duration_secs = dur;
            task.speed_bps = 0;
            task.active_connections = 0;
            task.downloaded_bytes = state.total_downloaded.load(Ordering::Acquire);
            if let Some(ref integrity) = *state.integrity_engine.read() {
                task.integrity = integrity.telemetry_snapshot();
            }
            let slots = state.slots.read();
            if !slots.is_empty() {
                for s in slots.iter() {
                    s.pending_bytes.store(0, Ordering::Release);
                    s.speed_bps.store(0, Ordering::Release);
                }
                task.segments = slots.iter().map(|s| s.snapshot()).collect();
            }
            task.clone()
        };

        self.storage.upsert_task(&snap)?;
        info!(
            "Download task {} Paused ({}/{} bytes, onion={})",
            snap.id,
            snap.downloaded_bytes,
            snap.total_bytes,
            is_onion_url(&snap.url)
        );
        if let Some(ref child_id) = snap.child_task_id {
            if child_id != task_id {
                let _ = self.pause_task(child_id);
            }
        }
        crate::bump_state_version();
        Ok(())
    }

    pub fn resume_task(
        self: &Arc<Self>,
        rt: &tokio::runtime::Handle,
        task_id: &str,
    ) -> Result<(), EngineError> {
        let state = {
            let entry = self
                .tasks
                .get(task_id)
                .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
            Arc::clone(entry.value())
        };

        let (should_start_self, child_to_resume, is_gvs_parent) = {
            let mut task = state.task.write();
            let child_id = task.child_task_id.clone();
            let is_gvs = is_googlevideo_url(&task.url);
            if state.is_running.load(Ordering::Acquire) || task.status == DownloadStatus::Completed
            {
                (false, child_id, is_gvs)
            } else {
                task.status = DownloadStatus::Downloading;
                task.error_message = None;
                let _ = self.storage.upsert_task(&task);
                (true, child_id, is_gvs)
            }
        };

        // For serialized YouTube adaptive pairs ONLY: if hidden audio child is not yet Completed,
        // resume the audio child FIRST and keep video parent deferred until audio finishes.
        // Concurrent adaptive pairs resume both video parent and audio child immediately.
        let mut defer_parent_for_audio = false;
        let is_serialized_gvs = is_gvs_parent && state.serialized_gvs_pair.load(Ordering::Acquire);
        if is_serialized_gvs {
            if let Some(ref child_id) = child_to_resume {
                if child_id != task_id {
                    if let Some(child_state) =
                        self.tasks.get(child_id).map(|e| Arc::clone(e.value()))
                    {
                        let child_status = child_state.task.read().status;
                        if child_status != DownloadStatus::Completed {
                            defer_parent_for_audio = true;
                        }
                    }
                }
            }
        }

        if should_start_self && !defer_parent_for_audio {
            crate::bump_state_version();
            self.spawn_task_runner(rt, state);
        } else if should_start_self {
            crate::bump_state_version();
        }

        if let Some(child_id) = child_to_resume {
            if child_id != task_id {
                let _ = self.resume_task(rt, &child_id);
            }
        }
        Ok(())
    }

    /// Refresh Download Address: replaces expired URL/cookies/headers for a Paused or Failed
    /// task while preserving ALL saved segment byte offsets and already-written bytes on disk.
    pub fn update_task_url(
        self: &Arc<Self>,
        rt: &tokio::runtime::Handle,
        task_id: &str,
        new_url: &str,
        new_headers: Option<HashMap<String, String>>,
        auto_resume: bool,
    ) -> Result<DownloadTask, EngineError> {
        let trimmed = new_url.trim();
        Url::parse(trimmed).map_err(|e| EngineError::InvalidUrl(e.to_string()))?;

        let state = {
            let entry = self
                .tasks
                .get(task_id)
                .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
            Arc::clone(entry.value())
        };

        if state.is_running.load(Ordering::Acquire) {
            self.pause_task(task_id)?;
        }

        let sanitized_headers = new_headers.map(|h| {
            if is_googlevideo_url(trimmed) {
                sanitize_youtube_stream_headers(trimmed, &h)
            } else {
                strip_poisoned_browser_headers(&h)
            }
        });

        let updated = {
            let mut task = state.task.write();
            if task.status == DownloadStatus::Completed {
                return Err(EngineError::InvalidState(
                    "Cannot refresh URL on an already completed task".into(),
                ));
            }
            task.url = trimmed.to_string();
            if let Some(ref headers) = sanitized_headers {
                task.custom_headers = headers.clone();
            }
            task.error_message = None;
            task.status = DownloadStatus::Paused;
            info!(
                "Download task {} Paused for URL refresh ({}/{} bytes, onion={})",
                task.id,
                task.downloaded_bytes,
                task.total_bytes,
                is_onion_url(&task.url)
            );
            task.clone()
        };

        for slot in state.slots.read().iter() {
            slot.risk_profile.record_url_refresh();
        }

        self.storage
            .update_task_url(task_id, trimmed, sanitized_headers.as_ref())?;
        crate::bump_state_version();

        if auto_resume {
            self.resume_task(rt, task_id)?;
        }
        Ok(updated)
    }

    pub fn delete_task(&self, task_id: &str, remove_file: bool) -> Result<(), EngineError> {
        let _ = self.pause_task(task_id);
        let mut child_to_delete: Option<String> = None;
        if let Some((_, state)) = self.tasks.remove(task_id) {
            self.refresh_task_order_cache();
            state.trigger_cancel_and_abort();
            state.notify_terminal(Err("Download deleted".to_string()));
            let t = state.task.read();
            child_to_delete = t.child_task_id.clone();
            if remove_file {
                let _ = std::fs::remove_file(&t.final_path);
                if let Some(ref sp) = t.storage_path {
                    if sp != &t.final_path {
                        let _ = std::fs::remove_file(sp);
                    }
                }
                if let Some(ref mux) = t.pending_mux {
                    let _ = std::fs::remove_file(&mux.video_path);
                    let _ = std::fs::remove_file(&mux.audio_path);
                }
            }
        }
        self.storage.delete_task(task_id)?;
        if let Some(child_id) = child_to_delete {
            if child_id != task_id {
                let _ = self.delete_task(&child_id, remove_file);
            }
        }
        crate::bump_state_version();
        Ok(())
    }

    /// Immediately cancels and `.abort()`s active workers on `task_id` and marks it `Failed`
    /// (if not already `Completed` or `Failed`) so an adaptive sibling track never keeps
    /// downloading orphaned `.video.part` / `.audio.part` bytes after its paired track fails.
    pub fn cancel_and_fail_task(&self, task_id: &str, reason: &str) -> Result<(), EngineError> {
        let Some(state) = self.tasks.get(task_id).map(|e| Arc::clone(e.value())) else {
            return Ok(());
        };

        state.trigger_cancel_and_abort();
        let _ = crate::cancel_ytdlp_download_from_native(task_id);

        let snap = {
            let mut task = state.task.write();
            if matches!(task.status, DownloadStatus::Completed | DownloadStatus::Failed) {
                return Ok(());
            }
            task.status = DownloadStatus::Failed;
            task.error_message = Some(reason.to_string());
            state.aggregate_speed_bps.store(0, Ordering::Release);
            state.record_speed_history_sample(0);
            let dur = state.current_duration_secs();
            state.base_duration_secs.store(dur, Ordering::Release);
            *state.started_at.write() = None;
            task.duration_secs = dur;
            task.speed_bps = 0;
            task.active_connections = 0;
            task.downloaded_bytes = state.total_downloaded.load(Ordering::Acquire);
            let slots = state.slots.read();
            if !slots.is_empty() {
                for s in slots.iter() {
                    s.pending_bytes.store(0, Ordering::Release);
                    s.speed_bps.store(0, Ordering::Release);
                }
                task.segments = slots.iter().map(|s| s.snapshot()).collect();
            }
            task.clone()
        };

        let _ = self.storage.update_existing_task(&snap);
        let completed_ranges = snap
            .segments
            .iter()
            .filter(|s| s.status == SegmentStatus::Completed)
            .count();
        error!(
            "Download task {} FAILED (cancel_and_fail, {}/{} bytes, onion={}, completed_ranges={}/{}): {}",
            snap.id,
            snap.downloaded_bytes,
            snap.total_bytes,
            is_onion_url(&snap.url),
            completed_ranges,
            snap.segments.len(),
            reason
        );
        state.notify_terminal(Err(reason.to_string()));
        crate::bump_state_version();
        Ok(())
    }

    /// Cancels an active task across both Rust workers and any active embedded `yt-dlp` fallback
    /// subprocess (`YoutubeDL.getInstance().destroyProcessById(taskId)`).
    pub fn cancel_task(&self, task_id: &str) -> Result<(), EngineError> {
        info!("Download task {task_id} Cancelled by user/caller");
        let _ = crate::cancel_ytdlp_download_from_native(task_id);
        self.pause_task(task_id)
    }

    /// Streams live byte progress from an external `yt-dlp` fallback subprocess directly into
    /// Rust's 2.0-second sliding-window + EWMA (`alpha = 0.35`) speed estimator so UI cards show
    /// smooth real-time speed, progress, and ETA identical to native Rust sockets.
    pub fn update_external_task_progress(
        &self,
        task_id: &str,
        downloaded_bytes: u64,
        total_bytes: u64,
    ) {
        let Some(state) = self.tasks.get(task_id).map(|e| Arc::clone(e.value())) else {
            return;
        };
        if state.cancelled.load(Ordering::Acquire) {
            return;
        }
        let effective_total = if total_bytes > 0 {
            state
                .estimated_total_bytes
                .store(total_bytes, Ordering::Relaxed);
            total_bytes
        } else {
            state.estimated_total_bytes.load(Ordering::Relaxed)
        };
        let prev_dl = state.live_downloaded_bytes.load(Ordering::Acquire);
        let raw_mono = downloaded_bytes.max(prev_dl);
        let clamped_dl = if effective_total > 0 {
            raw_mono.min(effective_total)
        } else {
            raw_mono
        };
        state
            .live_downloaded_bytes
            .store(clamped_dl, Ordering::Release);
        state.total_downloaded.store(clamped_dl, Ordering::Release);

        let speed_bps = state.speed_estimator.lock().sample(clamped_dl);
        state
            .aggregate_speed_bps
            .store(speed_bps, Ordering::Release);

        let eta_opt = if effective_total > clamped_dl && speed_bps > 0 {
            let eta = (effective_total - clamped_dl) / speed_bps;
            state.eta_seconds.store(eta, Ordering::Release);
            Some(eta)
        } else {
            state
                .eta_seconds
                .store(ETA_NONE_SENTINEL, Ordering::Release);
            None
        };

        {
            let mut task = state.task.write();
            if effective_total > 0 {
                task.total_bytes = effective_total;
            }
            task.downloaded_bytes = clamped_dl;
            task.speed_bps = speed_bps;
            task.eta_seconds = eta_opt;
            task.duration_secs = state.current_duration_secs();
            if let Some(first_file) = task.files.first_mut() {
                if effective_total > 0 {
                    first_file.size_bytes = effective_total;
                }
                first_file.downloaded_bytes = clamped_dl;
            }
        }
        crate::bump_state_version();
    }

    /// Atomically cancels + `.abort()`s BOTH the visible adaptive parent and hidden child Tokio
    /// tasks FIRST, marks BOTH `DownloadStatus::Failed` in memory AND SQLite with exact `reason`,
    /// removes BOTH `.video.part` and `.audio.part` staging files, and deletes the hidden companion
    /// audio child so the UI always shows **exactly 1 failed entry** and a failed parent can NEVER
    /// resurrect seconds later.
    pub fn fail_adaptive_parent_and_cleanup_child(
        &self,
        parent_id: &str,
        child_id: &str,
        reason: &str,
    ) {
        let parent_state_opt = self.tasks.get(parent_id).map(|e| Arc::clone(e.value()));
        let child_state_opt = if child_id != parent_id && !child_id.is_empty() {
            self.tasks.get(child_id).map(|e| Arc::clone(e.value()))
        } else {
            None
        };

        let child_failed_first = child_state_opt
            .as_ref()
            .is_some_and(|c| c.task.read().status == DownloadStatus::Failed);
        let parent_reason = if child_failed_first && !reason.starts_with("Audio track failed") {
            format!("Audio track failed: {reason}")
        } else {
            reason.to_string()
        };

        // 1. Stop any yt-dlp process (aborting the future does not), then both Tokio tasks
        if parent_state_opt.is_some() {
            let _ = crate::cancel_ytdlp_download_from_native(parent_id);
        }
        if child_state_opt.is_some() {
            let _ = crate::cancel_ytdlp_download_from_native(child_id);
        }
        if let Some(ref parent_state) = parent_state_opt {
            parent_state.trigger_cancel_and_abort();
        }
        if let Some(ref child_state) = child_state_opt {
            child_state.trigger_cancel_and_abort();
        }

        let mut staging_paths: Vec<String> = Vec::with_capacity(4);

        // 2. Atomically mark hidden child Failed in memory + SQLite before deletion
        if let Some(ref child_state) = child_state_opt {
            let snap = {
                let mut task = child_state.task.write();
                task.status = DownloadStatus::Failed;
                if task.error_message.is_none() {
                    task.error_message = Some(reason.to_string());
                }
                child_state.aggregate_speed_bps.store(0, Ordering::Release);
                task.speed_bps = 0;
                if let Some(ref sp) = task.storage_path {
                    staging_paths.push(sp.clone());
                }
                if !task.final_path.is_empty() && task.final_path.ends_with(".part") {
                    staging_paths.push(task.final_path.clone());
                }
                task.clone()
            };
            let _ = self.storage.update_existing_task(&snap);
        }

        // 3. Atomically mark visible parent Failed in memory + SQLite with exact error reason
        if let Some(ref parent_state) = parent_state_opt {
            let snap = {
                let mut task = parent_state.task.write();
                let newly_failed = task.status != DownloadStatus::Failed;
                task.status = DownloadStatus::Failed;
                if task.error_message.is_none() {
                    task.error_message = Some(parent_reason.clone());
                }
                task.child_task_id = None;
                parent_state.aggregate_speed_bps.store(0, Ordering::Release);
                parent_state.record_speed_history_sample(0);
                let dur = parent_state.current_duration_secs();
                parent_state.base_duration_secs.store(dur, Ordering::Release);
                *parent_state.started_at.write() = None;
                task.duration_secs = dur;
                task.speed_bps = 0;
                task.active_connections = 0;
                let total = task.total_bytes;
                let dl = parent_state.total_downloaded.load(Ordering::Acquire);
                task.downloaded_bytes = if total > 0 { dl.min(total) } else { dl };
                let slots = parent_state.slots.read();
                if !slots.is_empty() {
                    for s in slots.iter() {
                        s.pending_bytes.store(0, Ordering::Release);
                        s.speed_bps.store(0, Ordering::Release);
                    }
                    task.segments = slots.iter().map(|s| s.snapshot()).collect();
                }
                if let Some(ref sp) = task.storage_path {
                    staging_paths.push(sp.clone());
                }
                if let Some(ref mux) = task.pending_mux {
                    if !mux.video_path.is_empty() {
                        staging_paths.push(mux.video_path.clone());
                    }
                    if !mux.audio_path.is_empty() {
                        staging_paths.push(mux.audio_path.clone());
                    }
                }
                if newly_failed {
                    error!(
                        "Download task {} FAILED ({}/{} bytes, onion={}): {}",
                        task.id,
                        task.downloaded_bytes,
                        task.total_bytes,
                        is_onion_url(&task.url),
                        parent_reason
                    );
                }
                task.clone()
            };
            let _ = self.storage.update_existing_task(&snap);
            // Re-trigger cancel/abort in case a concurrent spawn raced during lock release
            parent_state.trigger_cancel_and_abort();
            parent_state.notify_terminal(Err(parent_reason.clone()));
        }
        if let Some(ref child_state) = child_state_opt {
            child_state.notify_terminal(Err(reason.to_string()));
        }

        // 4. Delete hidden child task row and remove ALL staging `.part` files
        if child_id != parent_id && !child_id.is_empty() {
            let _ = self.delete_task(child_id, true);
        }
        for sp in staging_paths {
            let _ = std::fs::remove_file(sp);
        }
        crate::bump_state_version();
    }

    /// Clears `child_task_id` linkage on a parent task (e.g. when a YouTube adaptive video
    /// self-heals to a single combined HLS stream and the hidden audio task is removed).
    pub fn clear_child_linkage(&self, parent_id: &str) {
        if let Some(state) = self.tasks.get(parent_id).map(|e| Arc::clone(e.value())) {
            let mut task = state.task.write();
            task.child_task_id = None;
            let _ = self.storage.update_existing_task(&task);
            crate::bump_state_version();
        }
    }

    fn merge_child_into_parent(mut parent: DownloadTask, child: &DownloadTask) -> DownloadTask {
        parent.downloaded_bytes = parent
            .downloaded_bytes
            .saturating_add(child.downloaded_bytes);
        parent.total_bytes = parent.total_bytes.saturating_add(child.total_bytes);
        if parent.total_bytes > 0 {
            parent.downloaded_bytes = parent.downloaded_bytes.min(parent.total_bytes);
        }
        parent.speed_bps = parent.speed_bps.saturating_add(child.speed_bps);
        parent.avg_speed_bps = parent.avg_speed_bps.saturating_add(child.avg_speed_bps);
        let parent_cap = u16::from(parent.max_connections.max(1));
        let video_active = parent.active_connections.min(parent_cap);
        parent.active_connections = if video_active > 0 || parent.status != DownloadStatus::Completed {
            video_active
        } else {
            child.active_connections.min(parent_cap)
        };
        if !child.speed_history_bps.is_empty() && parent.speed_history_bps.is_empty() {
            parent.speed_history_bps = child.speed_history_bps.clone();
        }
        parent.eta_seconds = if parent.speed_bps > 0 && parent.total_bytes > parent.downloaded_bytes
        {
            Some((parent.total_bytes - parent.downloaded_bytes).div_ceil(parent.speed_bps))
        } else {
            None
        };
        if let Some(first_file) = parent.files.first_mut() {
            first_file.size_bytes = parent.total_bytes;
            first_file.downloaded_bytes = parent.downloaded_bytes;
        }

        if child.status == DownloadStatus::Failed && parent.status != DownloadStatus::Failed {
            parent.status = DownloadStatus::Failed;
            if parent.error_message.is_none() {
                parent.error_message = child
                    .error_message
                    .clone()
                    .or_else(|| Some("Paired audio track failed".to_string()));
            }
        } else if parent.status == DownloadStatus::Completed
            && matches!(
                child.status,
                DownloadStatus::Downloading | DownloadStatus::Verifying
            )
        {
            parent.status = DownloadStatus::Downloading;
            parent.completed_at_epoch = None;
        } else if parent.status == DownloadStatus::Completed && child.status == DownloadStatus::Paused
        {
            parent.status = DownloadStatus::Paused;
            parent.completed_at_epoch = None;
        }

        parent
    }

    /// Returns all user-visible tasks (excluding hidden internal companion audio tasks), with
    /// live parent+child byte progress, totals, speed, and status seamlessly aggregated.
    /// Collects raw snapshots first so no nested `DashMap` shard lock is ever held.
    pub fn snapshot_tasks(&self) -> Vec<DownloadTask> {
        let all_raw: Vec<DownloadTask> = self
            .tasks
            .iter()
            .map(|e| e.value().snapshot())
            .collect();

        let by_id: HashMap<&str, &DownloadTask> = all_raw
            .iter()
            .map(|t| (t.id.as_str(), t))
            .collect();

        let mut list: Vec<DownloadTask> = all_raw
            .iter()
            .filter(|t| !t.internal_hidden)
            .map(|parent| {
                let mut cloned = parent.clone();
                if let Some(ref cid) = cloned.child_task_id {
                    if let Some(child) = by_id.get(cid.as_str()) {
                        cloned = Self::merge_child_into_parent(cloned, child);
                    }
                }
                cloned
            })
            .collect();
        list.sort_by(|a, b| b.created_at_epoch.cmp(&a.created_at_epoch));
        list
    }

    /// Writes a compact little-endian binary snapshot directly into an off-heap `DirectByteBuffer`
    /// with ZERO heap allocations and strictly non-blocking `try_read()` guards (safe under `@FastNative`).
    ///
    /// Layout:
    /// - Header (20 bytes): `magic: u32 (0x4F464131)`, `format_version: u16 (1)`, `flags: u16`,
    ///   `version_seq: u64`, `task_count: u32`.
    /// - Per task: `status_code: u8`, `protocol_code: u8`, `active_conns: u16`,
    ///   `downloaded_bytes: i64`, `total_bytes: i64`, `speed_bps: i64`, `eta_secs: i64`,
    ///   `created_at_ms: i64`, `is_hidden_child: u8`, `is_muxing: u8`, followed by 5
    ///   `u16`-length-prefixed UTF-8 strings (`id`, `file_name`, `final_path`, `url`, `error_message`).
    ///
    /// Returns `Ok(bytes_written)` or `Err(required_capacity)` when the buffer must be resized.
    pub fn write_downloads_snapshot_direct(
        &self,
        out: &mut [u8],
        version_seq: u64,
        flags_base: u16,
    ) -> Result<usize, usize> {
        const HEADER_LEN: usize = 20;

        #[inline]
        fn status_to_u8(status: DownloadStatus) -> u8 {
            match status {
                DownloadStatus::Downloading => 0,
                DownloadStatus::Paused => 1,
                DownloadStatus::Completed => 2,
                DownloadStatus::Failed => 3,
                DownloadStatus::Verifying => 4,
            }
        }

        #[inline]
        fn protocol_to_u8(proto: DownloadProtocol) -> u8 {
            match proto {
                DownloadProtocol::Http => 0,
                DownloadProtocol::Hls => 1,
                DownloadProtocol::YouTube => 2,
                DownloadProtocol::Torrent => 3,
                DownloadProtocol::Aria2 => 4,
                DownloadProtocol::Ed2k => 5,
            }
        }

        #[inline]
        fn utf8_prefix_len(s: &str, max_bytes: usize) -> usize {
            if s.len() <= max_bytes {
                return s.len();
            }
            let mut end = max_bytes;
            while end > 0 && !s.is_char_boundary(end) {
                end -= 1;
            }
            end
        }

        struct DirectCursor<'a> {
            buf: &'a mut [u8],
            pos: usize,
            required: usize,
        }

        impl<'a> DirectCursor<'a> {
            #[inline]
            fn write_bytes(&mut self, data: &[u8]) {
                self.required = self.required.saturating_add(data.len());
                if self.required <= self.buf.len() && self.pos + data.len() <= self.buf.len() {
                    self.buf[self.pos..self.pos + data.len()].copy_from_slice(data);
                    self.pos += data.len();
                }
            }

            #[inline]
            fn write_u8(&mut self, v: u8) {
                self.write_bytes(&[v]);
            }

            #[inline]
            fn write_u16(&mut self, v: u16) {
                self.write_bytes(&v.to_le_bytes());
            }

            #[inline]
            fn write_i64(&mut self, v: i64) {
                self.write_bytes(&v.to_le_bytes());
            }

            #[inline]
            fn write_str_u16(&mut self, s: &str) {
                let len = utf8_prefix_len(s, u16::MAX as usize);
                self.write_u16(len as u16);
                self.write_bytes(&s.as_bytes()[..len]);
            }
        }

        let mut flags = flags_base;
        let Some(order_guard) = self.cached_task_order.try_read() else {
            flags |= crate::jni_bridge::SNAPSHOT_FLAG_CONTENDED_RETRY;
            if out.len() < HEADER_LEN {
                return Err(HEADER_LEN);
            }
            out[0..4].copy_from_slice(&crate::jni_bridge::SNAPSHOT_MAGIC.to_le_bytes());
            out[4..6].copy_from_slice(&crate::jni_bridge::SNAPSHOT_FORMAT_VERSION.to_le_bytes());
            out[6..8].copy_from_slice(&flags.to_le_bytes());
            out[8..16].copy_from_slice(&version_seq.to_le_bytes());
            out[16..20].copy_from_slice(&0u32.to_le_bytes());
            return Ok(HEADER_LEN);
        };

        let initial_pos = HEADER_LEN.min(out.len());
        let mut cursor = DirectCursor {
            buf: out,
            pos: initial_pos,
            required: HEADER_LEN,
        };
        let mut written_tasks: u32 = 0;

        for (_, state) in order_guard.iter() {
            let Some(task) = state.task.try_read() else {
                flags |= crate::jni_bridge::SNAPSHOT_FLAG_CONTENDED_RETRY;
                continue;
            };
            if task.internal_hidden {
                continue;
            }

            let mut total_bytes = {
                let est = state.estimated_total_bytes.load(Ordering::Relaxed);
                if est > 0 { est } else { task.total_bytes }
            };
            let durable = state.total_downloaded.load(Ordering::Relaxed);
            let live = if state.is_running.load(Ordering::Relaxed) {
                state.live_downloaded_bytes.load(Ordering::Relaxed).max(durable)
            } else {
                durable
            };
            let mut downloaded_bytes = if total_bytes > 0 {
                live.min(total_bytes)
            } else {
                live
            };
            let mut speed_bps = state.aggregate_speed_bps.load(Ordering::Relaxed);
            let mut status = task.status;
            let mut eta_secs: i64 = if state.is_running.load(Ordering::Relaxed) && speed_bps > 0 {
                match state.eta_seconds.load(Ordering::Relaxed) {
                    ETA_NONE_SENTINEL => -1,
                    secs => secs.min(i64::MAX as u64) as i64,
                }
            } else {
                -1
            };
            let mut active_conns: u16 = state
                .slots
                .try_read()
                .map(|slots| {
                    slots
                        .iter()
                        .filter(|s| {
                            is_connection_in_flight(SegmentStatus::from_u8(
                                s.status.load(Ordering::Relaxed),
                            ))
                        })
                        .count()
                        .min(u16::MAX as usize) as u16
                })
                .unwrap_or(0);
            let mut err_str: &str = task.error_message.as_deref().unwrap_or("");
            let is_muxing: u8 = if matches!(
                task.pending_mux.as_ref().map(|m| m.status),
                Some(PendingMuxStatus::Muxing | PendingMuxStatus::Pending)
            ) {
                1
            } else {
                0
            };

            // Aggregate linked hidden companion audio track without cloning strings or allocating.
            if let Some(ref child_id) = task.child_task_id {
                if let Some((_, child_state)) =
                    order_guard.iter().find(|(cid, _)| cid == child_id)
                {
                    if let Some(child_task) = child_state.task.try_read() {
                        let c_total = {
                            let est = child_state.estimated_total_bytes.load(Ordering::Relaxed);
                            if est > 0 { est } else { child_task.total_bytes }
                        };
                        let c_durable = child_state.total_downloaded.load(Ordering::Relaxed);
                        let c_live = if child_state.is_running.load(Ordering::Relaxed) {
                            child_state
                                .live_downloaded_bytes
                                .load(Ordering::Relaxed)
                                .max(c_durable)
                        } else {
                            c_durable
                        };
                        let c_downloaded = if c_total > 0 {
                            c_live.min(c_total)
                        } else {
                            c_live
                        };
                        downloaded_bytes = downloaded_bytes.saturating_add(c_downloaded);
                        total_bytes = total_bytes.saturating_add(c_total);
                        if total_bytes > 0 {
                            downloaded_bytes = downloaded_bytes.min(total_bytes);
                        }
                        let c_speed = child_state.aggregate_speed_bps.load(Ordering::Relaxed);
                        speed_bps = speed_bps.saturating_add(c_speed);
                        eta_secs = if speed_bps > 0 && total_bytes > downloaded_bytes {
                            (total_bytes - downloaded_bytes)
                                .div_ceil(speed_bps)
                                .min(i64::MAX as u64) as i64
                        } else {
                            -1
                        };
                        if let Some(c_slots) = child_state.slots.try_read() {
                            let c_active = c_slots
                                .iter()
                                .filter(|s| {
                                    is_connection_in_flight(SegmentStatus::from_u8(
                                        s.status.load(Ordering::Relaxed),
                                    ))
                                })
                                .count()
                                .min(u16::MAX as usize) as u16;
                            let parent_cap = u16::from(task.max_connections.max(1));
                            let video_active = active_conns.min(parent_cap);
                            active_conns = if video_active > 0 || status != DownloadStatus::Completed {
                                video_active
                            } else {
                                c_active.min(parent_cap)
                            };
                        }
                        if child_task.status == DownloadStatus::Failed
                            && status != DownloadStatus::Failed
                        {
                            status = DownloadStatus::Failed;
                            if err_str.is_empty() {
                                err_str = child_task
                                    .error_message
                                    .as_deref()
                                    .unwrap_or("Paired audio track failed");
                            }
                        } else if status == DownloadStatus::Completed
                            && matches!(
                                child_task.status,
                                DownloadStatus::Downloading | DownloadStatus::Verifying
                            )
                        {
                            status = DownloadStatus::Downloading;
                        } else if status == DownloadStatus::Completed
                            && child_task.status == DownloadStatus::Paused
                        {
                            status = DownloadStatus::Paused;
                        }

                        cursor.write_u8(status_to_u8(status));
                        cursor.write_u8(protocol_to_u8(task.protocol));
                        cursor.write_u16(active_conns);
                        cursor.write_i64(downloaded_bytes.min(i64::MAX as u64) as i64);
                        cursor.write_i64(total_bytes.min(i64::MAX as u64) as i64);
                        cursor.write_i64(speed_bps.min(i64::MAX as u64) as i64);
                        cursor.write_i64(eta_secs);
                        cursor.write_i64(
                            task.created_at_epoch
                                .saturating_mul(1000)
                                .min(i64::MAX as u64) as i64,
                        );
                        cursor.write_u8(0);
                        cursor.write_u8(is_muxing);
                        cursor.write_str_u16(&task.id);
                        cursor.write_str_u16(&task.name);
                        cursor.write_str_u16(&task.final_path);
                        cursor.write_str_u16(&task.url);
                        cursor.write_str_u16(err_str);
                        written_tasks = written_tasks.saturating_add(1);
                        continue;
                    } else {
                        flags |= crate::jni_bridge::SNAPSHOT_FLAG_CONTENDED_RETRY;
                    }
                }
            }

            cursor.write_u8(status_to_u8(status));
            cursor.write_u8(protocol_to_u8(task.protocol));
            cursor.write_u16(active_conns);
            cursor.write_i64(downloaded_bytes.min(i64::MAX as u64) as i64);
            cursor.write_i64(total_bytes.min(i64::MAX as u64) as i64);
            cursor.write_i64(speed_bps.min(i64::MAX as u64) as i64);
            cursor.write_i64(eta_secs);
            cursor.write_i64(
                task.created_at_epoch
                    .saturating_mul(1000)
                    .min(i64::MAX as u64) as i64,
            );
            cursor.write_u8(0);
            cursor.write_u8(is_muxing);
            cursor.write_str_u16(&task.id);
            cursor.write_str_u16(&task.name);
            cursor.write_str_u16(&task.final_path);
            cursor.write_str_u16(&task.url);
            cursor.write_str_u16(err_str);
            written_tasks = written_tasks.saturating_add(1);
        }

        if cursor.required > cursor.buf.len() {
            return Err(cursor.required);
        }
        cursor.buf[0..4].copy_from_slice(&crate::jni_bridge::SNAPSHOT_MAGIC.to_le_bytes());
        cursor.buf[4..6].copy_from_slice(&crate::jni_bridge::SNAPSHOT_FORMAT_VERSION.to_le_bytes());
        cursor.buf[6..8].copy_from_slice(&flags.to_le_bytes());
        cursor.buf[8..16].copy_from_slice(&version_seq.to_le_bytes());
        cursor.buf[16..20].copy_from_slice(&written_tasks.to_le_bytes());
        Ok(cursor.pos)
    }

    /// Returns the aggregated user-facing snapshot for `task_id` (used by JNI details & toggle).
    pub fn snapshot_task(&self, task_id: &str) -> Option<DownloadTask> {
        let raw = self.tasks.get(task_id).map(|e| e.value().snapshot())?;
        if let Some(ref cid) = raw.child_task_id {
            if let Some(child) = self.tasks.get(cid).map(|e| e.value().snapshot()) {
                return Some(Self::merge_child_into_parent(raw, &child));
            }
        }
        Some(raw)
    }

    /// Returns the raw un-aggregated snapshot for `task_id` (used by internal adaptive pair
    /// orchestration watchers that monitor video and audio tracks independently).
    pub fn snapshot_task_raw(&self, task_id: &str) -> Option<DownloadTask> {
        self.tasks.get(task_id).map(|e| e.value().snapshot())
    }

    pub fn active_summary(&self) -> (u32, u64) {
        let states: Vec<Arc<TaskState>> = self
            .tasks
            .iter()
            .map(|entry| Arc::clone(entry.value()))
            .collect();

        let mut total_speed = 0u64;
        let mut active_by_id: HashMap<String, bool> = HashMap::with_capacity(states.len());
        let mut visible_entries: Vec<(bool, Option<String>)> = Vec::with_capacity(states.len());

        for s in &states {
            let self_running = s.is_running.load(Ordering::Acquire);
            if self_running {
                total_speed =
                    total_speed.saturating_add(s.aggregate_speed_bps.load(Ordering::Acquire));
            }
            let (id, is_hidden, child_id, status_active, mux_active) = {
                let t = s.task.read();
                let s_active = matches!(
                    t.status,
                    DownloadStatus::Downloading | DownloadStatus::Verifying
                );
                let m_active = t.status != DownloadStatus::Failed
                    && matches!(
                        t.pending_mux.as_ref().map(|m| m.status),
                        Some(PendingMuxStatus::Pending | PendingMuxStatus::Muxing)
                    );
                (
                    t.id.clone(),
                    t.internal_hidden,
                    t.child_task_id.clone(),
                    s_active,
                    m_active,
                )
            };
            let self_active = self_running || status_active || mux_active;
            active_by_id.insert(id, self_active);
            if !is_hidden {
                visible_entries.push((self_active, child_id));
            }
        }

        let mut active = 0u32;
        for (self_active, child_id) in visible_entries {
            let child_active = child_id
                .as_deref()
                .and_then(|cid| active_by_id.get(cid))
                .copied()
                .unwrap_or(false);
            if self_active || child_active {
                active += 1;
            }
        }
        (active, total_speed)
    }

    /// Renames a download task while strictly enforcing and preserving its original file format
    /// extension (`enforce_preserved_extension`), safely renaming the file on disk when present
    /// and persisting the updated metadata to SQLite.
    pub fn rename_task(
        &self,
        task_id: &str,
        requested_name: &str,
    ) -> Result<String, EngineError> {
        let entry = self
            .tasks
            .get(task_id)
            .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
        let state = Arc::clone(entry.value());
        drop(entry);

        let is_running = state.is_running.load(Ordering::Acquire);
        let mut task = state.task.write();

        let original_ext = {
            let from_path = extract_preserved_extension(&task.final_path);
            if !from_path.is_empty() {
                from_path
            } else {
                extract_preserved_extension(&task.name)
            }
        };

        let sanitized_request = sanitize_filename(requested_name);
        let safe_request = if sanitized_request.is_empty() {
            requested_name
        } else {
            &sanitized_request
        };
        let enforced_name = enforce_preserved_extension(safe_request, &original_ext);
        if enforced_name == task.name {
            return Ok(enforced_name);
        }

        let old_final_path = task.final_path.clone();
        let parent_dir = Path::new(&old_final_path)
            .parent()
            .map(|p| p.to_string_lossy().into_owned())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| self.fallback_download_dir.to_string_lossy().into_owned());
        let candidate_path = join_download_path(&parent_dir, &enforced_name);
        let new_final_path = if candidate_path == old_final_path {
            old_final_path.clone()
        } else {
            resolve_non_colliding_public_path(&candidate_path)
        };
        let final_name = Path::new(&new_final_path)
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .filter(|s| !s.is_empty())
            .unwrap_or(enforced_name);

        // If the task is not actively writing to `old_final_path` and the file exists on disk,
        // rename it atomically in-place so the filesystem stays in sync with the task card.
        let disk_is_separate_part = task
            .storage_path
            .as_deref()
            .map(|sp| !sp.trim().is_empty() && sp != old_final_path)
            .unwrap_or(false);
        if (!is_running || disk_is_separate_part)
            && old_final_path != new_final_path
            && Path::new(&old_final_path).exists()
        {
            std::fs::rename(&old_final_path, &new_final_path).map_err(|e| {
                EngineError::InvalidState(format!(
                    "Failed to rename '{}' -> '{}': {e}",
                    old_final_path, new_final_path
                ))
            })?;
        }

        task.name = final_name.clone();
        task.final_path = new_final_path.clone();
        if let Some(first_file) = task.files.first_mut() {
            first_file.relative_path = final_name.clone();
        }
        if let Some(ref mut pm) = task.pending_mux {
            pm.output_path = new_final_path;
        }
        let _ = self.storage.update_existing_task(&task);
        drop(task);
        crate::bump_state_version();
        Ok(final_name)
    }

    /// Sets or updates a task's expected checksum (auto-parsing `"sha256:..."`, `"blake3:..."`,
    /// or raw hex lengths `8/32/40/64/128`), persists it to SQLite, and immediately triggers
    /// background verification & 3-stage auto-repair if the task has already finished downloading.
    pub fn set_expected_checksum(
        self: &Arc<Self>,
        rt: &tokio::runtime::Handle,
        task_id: &str,
        algo_label: &str,
        expected_hex: &str,
    ) -> Result<bool, EngineError> {
        let entry = self
            .tasks
            .get(task_id)
            .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
        let state = Arc::clone(entry.value());

        let parsed = parse_expected_checksum_input(expected_hex, ChecksumAlgo::from_label(algo_label))
            .ok_or_else(|| {
                EngineError::InvalidState(format!(
                    "Unsupported or malformed expected checksum: {expected_hex}"
                ))
            })?;

        let should_verify_now = {
            let mut task = state.task.write();
            task.expected_checksum = Some(parsed.expected_hex.clone());
            task.expected_checksum_algo = parsed.algo.to_model();
            let ready = !state.is_running.load(Ordering::Acquire)
                && matches!(task.status, DownloadStatus::Completed | DownloadStatus::Failed)
                && Path::new(task.active_disk_path()).exists();
            if ready {
                task.status = DownloadStatus::Verifying;
                task.error_message = None;
            }
            self.storage.upsert_task(&task)?;
            ready
        };

        {
            let mut hints = state.integrity_hints.write();
            hints.expected_checksum = Some(parsed.expected_hex);
            hints.expected_checksum_algo = Some(parsed.algo.to_model());
        }

        crate::bump_state_version();
        if should_verify_now {
            let engine = Arc::clone(self);
            rt.spawn(async move {
                engine.run_manual_post_verification(state).await;
            });
        }

        Ok(true)
    }

    /// Manually triggers background post-download checksum verification and 3-stage smart
    /// auto-repair on a Completed or Failed task.
    pub fn trigger_checksum_verify_and_repair(
        self: &Arc<Self>,
        rt: &tokio::runtime::Handle,
        task_id: &str,
    ) -> Result<bool, EngineError> {
        let entry = self
            .tasks
            .get(task_id)
            .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
        let state = Arc::clone(entry.value());

        if state.is_running.load(Ordering::Acquire) {
            return Ok(false);
        }

        {
            let mut task = state.task.write();
            if !Path::new(task.active_disk_path()).exists() {
                return Err(EngineError::InvalidState(
                    "Target file does not exist on disk".into(),
                ));
            }
            task.status = DownloadStatus::Verifying;
            task.error_message = None;
            self.storage.upsert_task(&task)?;
        }
        crate::bump_state_version();

        let engine = Arc::clone(self);
        rt.spawn(async move {
            engine.run_manual_post_verification(state).await;
        });

        Ok(true)
    }

    /// Persists pending Android `MediaMuxer` handoff metadata on the primary video task when
    /// adaptive video + audio tracks both finish and no bundled `ffmpeg` binary is present.
    pub fn set_pending_mux(
        &self,
        task_id: &str,
        pending_mux: PendingMux,
    ) -> Result<(), EngineError> {
        let entry = self
            .tasks
            .get(task_id)
            .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
        let state = Arc::clone(entry.value());
        let mut task = state.task.write();
        if task.pending_mux.is_some() {
            return Ok(());
        }
        task.pending_mux = Some(pending_mux);
        self.storage.upsert_task(&task)?;
        crate::bump_state_version();
        Ok(())
    }

    /// Updates task metadata after Kotlin's `MediaMuxer` (or `ffmpeg`) completes muxing,
    /// deterministically deletes BOTH private staging `.video.part`/`.audio.part` files on
    /// both success and failure, and removes the hidden companion audio task.
    pub fn mark_mux_finished(
        &self,
        task_id: &str,
        final_output_path: Option<&str>,
        ok: bool,
        err_msg: Option<String>,
    ) -> Result<(), EngineError> {
        let state = {
            let entry = self
                .tasks
                .get(task_id)
                .ok_or_else(|| EngineError::TaskNotFound(task_id.to_string()))?;
            Arc::clone(entry.value())
        };

        let (child_to_cleanup, staging_to_cleanup) = {
            let mut task = state.task.write();
            let mut staging_paths: Vec<String> = Vec::with_capacity(3);
            if let Some(ref mut mux) = task.pending_mux {
                if !mux.video_path.trim().is_empty() {
                    staging_paths.push(mux.video_path.clone());
                }
                if !mux.audio_path.trim().is_empty() {
                    staging_paths.push(mux.audio_path.clone());
                }
                mux.status = if ok {
                    PendingMuxStatus::Completed
                } else {
                    PendingMuxStatus::Failed
                };
                mux.error_message = err_msg.clone();
            }
            if let Some(sp) = task.storage_path.take() {
                if sp != task.final_path && !staging_paths.contains(&sp) {
                    staging_paths.push(sp);
                }
            }
            let cid = task.child_task_id.take();
            if ok {
                if let Some(out_path) = final_output_path.filter(|s| !s.trim().is_empty()) {
                    task.final_path = out_path.to_string();
                    if let Some(file_name) =
                        Path::new(out_path).file_name().and_then(|n| n.to_str())
                    {
                        task.name = file_name.to_string();
                        if let Some(first_file) = task.files.first_mut() {
                            first_file.relative_path = file_name.to_string();
                        }
                    }
                    if let Ok(meta) = std::fs::metadata(out_path) {
                        let sz = meta.len();
                        task.total_bytes = sz;
                        task.downloaded_bytes = sz;
                        state.estimated_total_bytes.store(sz, Ordering::Relaxed);
                        state.sync_downloaded_bytes(sz);
                        if let Some(first_file) = task.files.first_mut() {
                            first_file.size_bytes = sz;
                            first_file.downloaded_bytes = sz;
                        }
                    }
                }
                task.status = DownloadStatus::Completed;
                task.completed_at_epoch = Some(now_epoch_secs());
                task.error_message = None;
                info!("Muxing finalized for task {}: '{}'", task.id, task.final_path);
            } else {
                let reason =
                    err_msg.unwrap_or_else(|| "Adaptive stream muxing failed".to_string());
                error!(
                    "Download task {} FAILED during muxing ({}/{} bytes, onion={}): {}",
                    task.id,
                    task.downloaded_bytes,
                    task.total_bytes,
                    is_onion_url(&task.url),
                    reason
                );
                task.status = DownloadStatus::Failed;
                task.error_message = Some(reason);
            }

            let final_path_guard = task.final_path.clone();
            staging_paths.retain(|p| p != &final_path_guard);
            self.storage.upsert_task(&task)?;
            (cid, staging_paths)
        };

        for sp in staging_to_cleanup {
            let _ = std::fs::remove_file(&sp);
        }
        if let Some(cid) = child_to_cleanup {
            let _ = self.delete_task(&cid, true);
        }
        crate::bump_state_version();
        Ok(())
    }

    async fn run_manual_post_verification(self: Arc<Self>, state: Arc<TaskState>) {
        if state
            .is_running
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return;
        }

        let settings = self.settings_snapshot();
        let ctx = self.build_post_checksum_context(&state, None);
        let outcome = self.post_repair_engine.verify_and_repair(ctx, &settings).await;

        {
            let mut task = state.task.write();
            task.computed_checksums = outcome.computed_checksums;
            let report = outcome.report;
            let failed_msg = report.detail_message.clone();
            let status_ok = matches!(
                report.status,
                PostChecksumStatus::Verified
                    | PostChecksumStatus::RepairedAndVerified
                    | PostChecksumStatus::Skipped
            );
            task.post_checksum_report = Some(report);
            if let Some(ref integrity) = *state.integrity_engine.read() {
                task.integrity = integrity.telemetry_snapshot();
            }
            if status_ok {
                task.status = DownloadStatus::Completed;
                if task.completed_at_epoch.is_none() {
                    task.completed_at_epoch = Some(now_epoch_secs());
                }
                task.error_message = None;
            } else {
                let err_reason = failed_msg.unwrap_or_else(|| {
                    "Post-download checksum verification failed".to_string()
                });
                error!(
                    "Download task {} FAILED manual post-verification ({}/{} bytes, onion={}): {}",
                    task.id,
                    task.downloaded_bytes,
                    task.total_bytes,
                    is_onion_url(&task.url),
                    err_reason
                );
                task.status = DownloadStatus::Failed;
                task.error_message = Some(err_reason);
            }
            let _ = self.storage.update_existing_task(&task);
        }

        state.is_running.store(false, Ordering::Release);
        crate::bump_state_version();
    }

    fn build_post_checksum_context(
        &self,
        state: &TaskState,
        verified_crc32c_hex: Option<String>,
    ) -> PostChecksumContext {
        let task = state.task.read().clone();
        let probe_headers = state.probe_headers.read().clone();
        let integrity_engine = state.integrity_engine.read().clone();
        let segment_risks: Vec<SegmentRiskSnapshot> = state
            .slots
            .read()
            .iter()
            .map(|s| s.risk_snapshot())
            .collect();
        let extra_mirrors = state.integrity_hints.read().mirrors.clone();
        let mut existing_computed = task.computed_checksums.clone();
        if existing_computed.crc32c.is_none() {
            existing_computed.crc32c = verified_crc32c_hex;
        }
        let disk_path = task.active_disk_path().to_string();
        let disk_len = std::fs::metadata(&disk_path)
            .map(|m| m.len())
            .unwrap_or(0);
        let total_bytes = if task.total_bytes > 0 {
            task.total_bytes
        } else {
            disk_len.max(state.total_downloaded.load(Ordering::Acquire))
        };

        PostChecksumContext {
            task_id: task.id,
            primary_url: task.url,
            final_path: PathBuf::from(&disk_path),
            total_bytes,
            supports_range: task.supports_range,
            custom_headers: task.custom_headers,
            user_expected_checksum: task.expected_checksum,
            user_expected_algo: task.expected_checksum_algo,
            probe_headers,
            integrity_engine,
            segment_risks,
            extra_mirrors,
            existing_computed,
        }
    }

    /// Returns `true` if `state` has been cancelled, marked terminal in memory, OR is already
    /// terminal/deleted in SQLite. Checked at every retry, fallback, and stage boundary so a
    /// failed or cancelled adaptive parent task can NEVER resurrect after async sleeps.
    fn is_task_cancelled_or_terminal(
        &self,
        state: &TaskState,
        cancel_rx: &watch::Receiver<bool>,
    ) -> bool {
        if *cancel_rx.borrow() || state.cancelled.load(Ordering::Acquire) {
            return true;
        }
        let (task_id, mem_terminal) = {
            let t = state.task.read();
            (
                t.id.clone(),
                matches!(
                    t.status,
                    DownloadStatus::Failed | DownloadStatus::Completed | DownloadStatus::Paused
                ),
            )
        };
        if mem_terminal {
            return true;
        }
        self.storage.is_task_terminal_or_missing(&task_id)
    }

    fn spawn_task_runner(self: &Arc<Self>, rt: &tokio::runtime::Handle, state: Arc<TaskState>) {
        // Refuse to spawn if task was already marked Failed/Completed/Paused
        let pre_task_id = {
            let t = state.task.read();
            if matches!(
                t.status,
                DownloadStatus::Failed | DownloadStatus::Completed | DownloadStatus::Paused
            ) {
                return;
            }
            t.id.clone()
        };

        // Engine-wide atomic deduplication guard: prevents two runners or overlapping `yt-dlp`
        // fallback subprocesses from ever executing concurrently for the same `task_id`.
        if !self.running_task_ids.insert(pre_task_id.clone()) {
            warn!(
                "Refusing duplicate task execution for already-running task_id={pre_task_id}"
            );
            return;
        }

        if state
            .is_running
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            self.running_task_ids.remove(&pre_task_id);
            return;
        }

        // Wrap immediately in RAII `RunningTaskSlot` so any early return or abort cleans up
        // both `is_running` and `running_task_ids`.
        let run_slot = Arc::new(RunningTaskSlot {
            state: Arc::clone(&state),
            running_task_ids: Arc::clone(&self.running_task_ids),
            task_id: pre_task_id.clone(),
        });

        if self.storage.is_task_terminal_or_missing(&pre_task_id) {
            return;
        }

        state.cancelled.store(false, Ordering::Release);
        let (cancel_tx, cancel_rx) = watch::channel(false);
        *state.cancel_tx.lock() = Some(cancel_tx);
        *state.active_run_slot.lock() = Some(Arc::downgrade(&run_slot));

        let engine = Arc::clone(self);
        let state_for_handle = Arc::clone(&state);
        let join_handle = rt.spawn(async move {
            let _running_slot = run_slot;
            let sem = Arc::clone(&engine.concurrency_limit.read());
            let _permit = match sem.acquire_owned().await {
                Ok(p) => p,
                Err(_) => return,
            };

            if engine.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                return;
            }

            *state.started_at.write() = Some(Instant::now());
            let outcome = Arc::clone(&engine)
                .run_download_task(Arc::clone(&state), cancel_rx.clone())
                .await;

            let elapsed_total = state.current_duration_secs();
            match outcome {
                Ok(()) => {
                    let (task_id, final_status, final_err, parent_link, child_link) = {
                        let task = state.task.read();
                        (
                            task.id.clone(),
                            task.status,
                            task.error_message.clone(),
                            task.parent_task_id.clone(),
                            task.child_task_id.clone(),
                        )
                    };
                    match final_status {
                        DownloadStatus::Completed => {
                            state.notify_terminal(Ok(()));
                        }
                        DownloadStatus::Failed => {
                            let reason = final_err
                                .filter(|s| !s.trim().is_empty())
                                .unwrap_or_else(|| "Download failed".to_string());
                            let (dl_bytes, total_bytes, is_onion, completed_ranges, total_ranges) = {
                                let t = state.task.read();
                                let done = t
                                    .segments
                                    .iter()
                                    .filter(|s| s.status == SegmentStatus::Completed)
                                    .count();
                                (
                                    t.downloaded_bytes,
                                    t.total_bytes,
                                    is_onion_url(&t.url),
                                    done,
                                    t.segments.len(),
                                )
                            };
                            error!(
                                "Download task {} FAILED ({}/{} bytes, onion={}, completed_ranges={}/{}): {}",
                                task_id, dl_bytes, total_bytes, is_onion, completed_ranges, total_ranges, reason
                            );
                            *state.cancel_tx.lock() = None;
                            state.notify_terminal(Err(reason.clone()));
                            if let Some(pid) = parent_link {
                                engine.fail_adaptive_parent_and_cleanup_child(
                                    &pid, &task_id, &reason,
                                );
                            } else if let Some(cid) = child_link {
                                engine.fail_adaptive_parent_and_cleanup_child(
                                    &task_id, &cid, &reason,
                                );
                            }
                        }
                        DownloadStatus::Paused => {
                            let (dl_bytes, total_bytes, is_onion) = {
                                let t = state.task.read();
                                (t.downloaded_bytes, t.total_bytes, is_onion_url(&t.url))
                            };
                            info!(
                                "Download task {} runner exited in Paused state ({}/{} bytes, onion={})",
                                task_id, dl_bytes, total_bytes, is_onion
                            );
                        }
                        _ => {}
                    }
                }
                Err(err) => {
                    let err_msg = format_engine_error(&err);
                    if !engine.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                        let (task_id, parent_link, child_link) = {
                            let mut task = state.task.write();
                            task.status = DownloadStatus::Failed;
                            task.speed_bps = 0;
                            task.active_connections = 0;
                            task.duration_secs = elapsed_total;
                            task.error_message = Some(err_msg.clone());
                            if !is_googlevideo_url(&task.url) {
                                let exact_cov =
                                    sum_written_intervals(&state.written_intervals.lock());
                                if exact_cov > 0 {
                                    state.total_downloaded.store(exact_cov, Ordering::Release);
                                    task.downloaded_bytes = exact_cov;
                                } else {
                                    task.downloaded_bytes =
                                        state.total_downloaded.load(Ordering::Acquire);
                                }
                            } else {
                                task.downloaded_bytes =
                                    state.total_downloaded.load(Ordering::Acquire);
                            }
                            if let Some(ref integrity) = *state.integrity_engine.read() {
                                task.integrity = integrity.telemetry_snapshot();
                            }
                            let slots = state.slots.read();
                            if !slots.is_empty() {
                                for s in slots.iter() {
                                    s.pending_bytes.store(0, Ordering::Release);
                                    s.speed_bps.store(0, Ordering::Release);
                                }
                                task.segments = slots.iter().map(|s| s.snapshot()).collect();
                            }
                            let completed_ranges = task
                                .segments
                                .iter()
                                .filter(|s| s.status == SegmentStatus::Completed)
                                .count();
                            let _ = engine.storage.update_existing_task(&task);
                            error!(
                                "Download task {} FAILED ({}/{} bytes, onion={}, completed_ranges={}/{}): {}",
                                task.id,
                                task.downloaded_bytes,
                                task.total_bytes,
                                is_onion_url(&task.url),
                                completed_ranges,
                                task.segments.len(),
                                err_msg
                            );
                            (
                                task.id.clone(),
                                task.parent_task_id.clone(),
                                task.child_task_id.clone(),
                            )
                        };
                        *state.cancel_tx.lock() = None;
                        state.notify_terminal(Err(err_msg.clone()));
                        // Synchronously abort & clean up adaptive sibling immediately (zero poll lag!)
                        if let Some(pid) = parent_link {
                            engine.fail_adaptive_parent_and_cleanup_child(&pid, &task_id, &err_msg);
                        } else if let Some(cid) = child_link {
                            engine.fail_adaptive_parent_and_cleanup_child(&task_id, &cid, &err_msg);
                        }
                    } else if state.task.read().status == DownloadStatus::Failed {
                        let is_onion_failed = is_onion_url(&state.task.read().url);
                        error!(
                            "Download task {} ended in terminal Failed state (onion={}): {}",
                            pre_task_id, is_onion_failed, err_msg
                        );
                        *state.cancel_tx.lock() = None;
                        state.notify_terminal(Err(err_msg));
                    } else {
                        info!(
                            "Download task {} stopped after cancellation/pause ({})",
                            pre_task_id, err_msg
                        );
                    }
                }
            }
            crate::bump_state_version();
        });
        *state_for_handle.abort_handle.lock() = Some(join_handle.abort_handle());
        // Close spawn-vs-abort race window if cancel fired before abort_handle was stored
        if state_for_handle.cancelled.load(Ordering::Acquire) {
            state_for_handle.trigger_cancel_and_abort();
        }
    }

    async fn run_download_task(
        self: Arc<Self>,
        state: Arc<TaskState>,
        cancel_rx: watch::Receiver<bool>,
    ) -> Result<(), EngineError> {
        if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
            return Ok(());
        }
        let mut initial_task = state.task.read().clone();

        // If this task was enqueued from the instant browser playerResponse preview before background
        // `yt-dlp` signed-URL resolution finished, coalesce onto the single-flight `yt-dlp` fetch
        // cleanly (with cancellation select!) and upgrade `url`, `headers`, `total_bytes`, and
        // `max_connections` before entering the 16-connection HTTP/1.1 GVS or HLS downloader.
        if is_ytdlp_resolve_uri(&initial_task.url)
            || state.needs_ytdlp_resolve.load(Ordering::Acquire)
        {
            let vid_opt = state.source_video_id.read().clone();
            let webpage_opt = state.yt_webpage_url.read().clone();
            let fid_opt = state.yt_format_id.read().clone();
            let is_audio = state.is_audio_track.load(Ordering::Acquire);
            let mut cancel_watch = cancel_rx.clone();

            let is_deferred_uri = is_ytdlp_resolve_uri(&initial_task.url);
            {
                let mut task = state.task.write();
                task.status = DownloadStatus::Downloading;
                if is_deferred_uri {
                    task.downloaded_bytes = 0;
                }
                task.speed_bps = 0;
                let _ = self.storage.update_existing_task(&task);
            }
            crate::bump_state_version();

            let resolve_res = tokio::select! {
                changed = cancel_watch.changed() => {
                    let _ = changed;
                    return Ok(());
                }
                res = self.media_fetcher.await_resolved_youtube_format(
                    vid_opt.as_deref(),
                    webpage_opt.as_deref(),
                    fid_opt.as_deref(),
                    is_audio,
                    &initial_task.url,
                ) => res,
            };

            if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                return Ok(());
            }

            let resolved = match resolve_res {
                Ok(fmt) => fmt,
                Err(err) => {
                    return Err(EngineError::InvalidState(format!(
                        "YouTube stream resolution failed: {err}"
                    )));
                }
            };

            let resolved_url_raw = if is_audio {
                resolved
                    .audio_url
                    .clone()
                    .or_else(|| resolved.paired_audio_url.clone())
                    .unwrap_or_else(|| resolved.url.clone())
            } else {
                resolved.url.clone()
            };
            let is_hls_now = resolved.is_hls
                || is_hls_or_dash_protocol(&resolved.protocol)
                || is_sabr_or_youtube_hls_url(&resolved_url_raw, initial_task.protocol);
            let final_resolved_url = if is_googlevideo_url(&resolved_url_raw) {
                strip_gvs_transient_params(&resolved_url_raw)
            } else {
                resolved_url_raw
            };
            let final_headers = merge_resolved_stream_headers(
                &final_resolved_url,
                &initial_task.custom_headers,
                &resolved.required_headers,
                &resolved.http_headers_json,
            );
            let track_bytes = {
                let clen_from_url = parse_gvs_clen(&final_resolved_url).unwrap_or(0);
                if is_audio {
                    clen_from_url.max(resolved.content_length_bytes.max(resolved.total_bytes))
                } else {
                    clen_from_url.max(resolved.content_length_bytes)
                }
            };

            let mut updated_fid = if is_audio {
                resolved
                    .audio_format_id
                    .clone()
                    .or_else(|| extract_gvs_itag(&final_resolved_url).map(|i| i.to_string()))
            } else {
                resolved
                    .video_format_id
                    .clone()
                    .or_else(|| extract_gvs_itag(&final_resolved_url).map(|i| i.to_string()))
            };
            if updated_fid.is_none() {
                updated_fid = fid_opt;
            }
            if let Some(ref fid) = updated_fid {
                *state.yt_format_id.write() = Some(fid.clone());
            }
            state.yt_is_hls_or_dash.store(is_hls_now, Ordering::Release);
            state.needs_ytdlp_resolve.store(false, Ordering::Release);
            let came_from_innertube = self
                .media_fetcher
                .is_innertube_stream_url(vid_opt.as_deref(), &final_resolved_url);
            state
                .yt_refreshed_from_ytdlp
                .store(!came_from_innertube, Ordering::Release);

            {
                let mut task = state.task.write();
                task.url = final_resolved_url.clone();
                task.custom_headers = final_headers;
                if is_hls_now {
                    task.protocol = DownloadProtocol::Hls;
                    task.max_connections = yt_hls_connections(is_audio);
                } else if is_googlevideo_url(&final_resolved_url) {
                    task.protocol = DownloadProtocol::YouTube;
                    task.supports_range = true;
                    let resolved_is_audio_gvs =
                        is_audio || is_youtube_audio_stream_url(&final_resolved_url);
                    task.max_connections = if resolved_is_audio_gvs {
                        let req_conns = self
                            .settings
                            .read()
                            .default_connections
                            .clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
                        compute_yt_audio_conns_for_size_capped(track_bytes, req_conns)
                    } else {
                        task.max_connections
                            .max(self.settings.read().default_connections.clamp(1, YT_VIDEO_PARALLEL_CONNS))
                            .clamp(1, YT_VIDEO_PARALLEL_CONNS)
                    };
                }
                if track_bytes > 0 {
                    task.total_bytes = track_bytes;
                    if let Some(f0) = task.files.first_mut() {
                        f0.size_bytes = track_bytes;
                    }
                    state
                        .estimated_total_bytes
                        .store(track_bytes, Ordering::Release);
                }
                let _ = self.storage.update_existing_task(&task);
            }
            crate::bump_state_version();
            initial_task = state.task.read().clone();
            info!(
                "Resolved deferred ytdlp:// stream for task {} -> url_len={}, bytes={}, hls={}, conns={}",
                initial_task.id,
                initial_task.url.len(),
                initial_task.total_bytes,
                is_hls_now,
                initial_task.max_connections
            );
        }

        // Check stream protocol first: strictly require a genuine YouTube/GoogleVideo/ytimg host
        // before handing an HLS/DASH/manifest stream off to embedded `yt-dlp`. Non-YouTube `.m3u8`
        // streams (e.g., `vidara.to` / `97bf1.com`) MUST always run in the native Rust HLS engine.
        let yt_webpage_snap = state.yt_webpage_url.read().clone();
        let yt_vid_snap = state.source_video_id.read().clone();
        let has_yt_context = is_youtube_or_googlevideo_host(&initial_task.url)
            || yt_webpage_snap
                .as_deref()
                .is_some_and(is_youtube_or_googlevideo_host)
            || yt_vid_snap.is_some()
            || initial_task.protocol == DownloadProtocol::YouTube;
        let ctx_is_hls_or_dash = self
            .media_fetcher
            .lookup_ytdlp_stream_context(&initial_task.url)
            .map(|c| c.is_hls_or_dash)
            .unwrap_or(false);
        let is_yt_hls_or_dash = is_strict_youtube_manifest_task(
            &initial_task.url,
            initial_task.protocol,
            yt_webpage_snap.as_deref(),
            yt_vid_snap.as_deref(),
            state.yt_is_hls_or_dash.load(Ordering::Acquire) || ctx_is_hls_or_dash,
        );
        if is_yt_hls_or_dash && !is_native_yt_hls_playlist(&initial_task.url) {
            info!(
                "Task {} detected YouTube HLS/DASH/manifest stream; handing off directly to yt-dlp fallback",
                initial_task.id
            );
            return self
                .run_ytdlp_native_track_fallback(
                    &state,
                    initial_task.active_disk_path(),
                    &cancel_rx,
                )
                .await;
        }

        // Dispatch ALL non-YouTube HLS playlists directly to the native Rust parallel HLS engine
        if initial_task.protocol == DownloadProtocol::Hls
            || initial_task.url.to_ascii_lowercase().contains(".m3u8")
            || is_hls_url(&initial_task.url)
        {
            return self.run_hls_task(state, cancel_rx).await;
        }

        let settings = self.settings.read().clone();
        let mut active_url = if is_googlevideo_url(&initial_task.url) {
            strip_gvs_transient_params(&initial_task.url)
        } else {
            initial_task.url.clone()
        };
        let mut active_headers = if is_googlevideo_url(&active_url) {
            sanitize_youtube_stream_headers(&active_url, &initial_task.custom_headers)
        } else {
            initial_task.custom_headers.clone()
        };

        if is_googlevideo_url(&active_url)
            && (active_url != initial_task.url || active_headers != initial_task.custom_headers)
        {
            let mut task = state.task.write();
            task.url = active_url.clone();
            task.custom_headers = active_headers.clone();
            let _ = self.storage.update_existing_task(&task);
        }

        let mut initial_response_for_seg0: Option<Response> = None;
        let mut probe_integrity = ProbeIntegrityHeaders::default();
        let mut gvs_needs_immediate_ladder = false;
        let mut gvs_plain_get_already_failed = false;

        // Determine if we are resuming from persisted segment offsets or starting fresh
        let is_gvs_url = is_googlevideo_url(&active_url);
        let is_resuming = !is_gvs_url
            && initial_task.total_bytes > 0
            && initial_task.supports_range
            && !state.slots.read().is_empty();

        let (total_bytes, supports_range, target_disk_path, target_connections) = if is_resuming {
            let slot_count = state.slots.read().len().clamp(1, MAX_CONNECTIONS as usize) as u8;
            (
                initial_task.total_bytes,
                true,
                initial_task.active_disk_path().to_string(),
                slot_count,
            )
        } else if is_gvs_url {
            let mut known_clen = parse_gvs_clen(&active_url)
                .unwrap_or(0)
                .max(initial_task.total_bytes);

            if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                return Ok(());
            }

            // NEVER send un-ranged plain GET on googlevideo.com when clen/total_bytes > 0!
            // If clen is missing from URL/state, send a tiny 64 KiB `&range=0-65535` probe ONLY to
            // learn Content-Range/Content-Length (or detect HLS), then enter explicit ranged chunks.
            if known_clen == 0 {
                let task_use_tor =
                    is_onion_url(&active_url) || state.pinned_use_tor.load(Ordering::Acquire);
                match self
                    .send_initial_probe(
                        &active_url,
                        &settings,
                        &active_headers,
                        false,
                        task_use_tor,
                    )
                    .await
                {
                    Ok(resp) if resp.status().is_success() => {
                        let resp_ct = resp
                            .headers()
                            .get(CONTENT_TYPE)
                            .and_then(|v| v.to_str().ok())
                            .unwrap_or("");
                        if is_hls_mime(resp_ct) {
                            info!(
                                "Task {} detected YouTube HLS Content-Type '{}'; handing off to yt-dlp fallback",
                                initial_task.id, resp_ct
                            );
                            drop(resp);
                            return self
                                .run_ytdlp_native_track_fallback(
                                    &state,
                                    initial_task.active_disk_path(),
                                    &cancel_rx,
                                )
                                .await;
                        }
                        let probe = inspect_probe_response(&resp);
                        probe_integrity = parse_probe_integrity_headers(resp.headers(), &active_url);
                        *state.probe_headers.write() = Some(probe_integrity.clone());
                        known_clen = probe.total_bytes;
                        drop(resp);
                    }
                    Ok(resp) => {
                        let code = resp.status();
                        drop(resp);
                        if (code == StatusCode::FORBIDDEN || code == StatusCode::GONE)
                            && has_yt_context
                        {
                            if !state.yt_refreshed_from_ytdlp.load(Ordering::Acquire) {
                                warn!(
                                    "Task {} GVS initial probe returned HTTP {}; refreshing signed URL in-place via pinned yt-dlp",
                                    initial_task.id,
                                    code.as_u16()
                                );
                                match self
                                    .try_refresh_gvs_url_in_place(
                                        &state,
                                        &mut active_url,
                                        &mut active_headers,
                                        &cancel_rx,
                                    )
                                    .await
                                {
                                    GvsInPlaceRefreshOutcome::Refreshed { total_bytes: nb } => {
                                        known_clen = nb;
                                    }
                                    GvsInPlaceRefreshOutcome::UseYtDlpTrackFallback => {
                                        return self
                                            .run_ytdlp_native_track_fallback(
                                                &state,
                                                initial_task.active_disk_path(),
                                                &cancel_rx,
                                            )
                                            .await;
                                    }
                                    GvsInPlaceRefreshOutcome::Cancelled => return Ok(()),
                                }
                            } else {
                                warn!(
                                    "Task {} GVS initial probe returned HTTP {}; handing off directly to yt-dlp fallback",
                                    initial_task.id,
                                    code.as_u16()
                                );
                                return self
                                    .run_ytdlp_native_track_fallback(
                                        &state,
                                        initial_task.active_disk_path(),
                                        &cancel_rx,
                                    )
                                    .await;
                            }
                        } else {
                            warn!(
                                "Task {} GVS ranged probe returned HTTP {}; escalating to GVS ranged + yt-dlp fallback",
                                initial_task.id,
                                code.as_u16()
                            );
                        }
                    }
                    Err(err) => {
                        warn!(
                            "Task {} GVS ranged probe transport error ({}); escalating to GVS ranged + yt-dlp fallback",
                            initial_task.id, err
                        );
                    }
                }
            }

            let is_audio_gvs = is_youtube_audio_stream_url(&active_url);
            let audio_chunk_bytes = compute_yt_audio_chunk_bytes(known_clen);
            let req_audio_conns = self
                .settings
                .read()
                .default_connections
                .clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
            let desired_audio_conns =
                compute_yt_audio_conns_for_size_capped(known_clen, req_audio_conns);
            let candidate_conns = if is_audio_gvs {
                initial_task
                    .max_connections
                    .max(desired_audio_conns)
                    .clamp(1, YT_AUDIO_PARALLEL_MAX_CONNS)
            } else {
                initial_task.max_connections.clamp(1, YT_VIDEO_PARALLEL_CONNS)
            };
            let video_chunk_bytes = compute_yt_video_chunk_bytes(known_clen, candidate_conns);
            let effective_conns = if is_parallel_youtube_gvs_eligible(
                &active_url,
                known_clen,
                candidate_conns,
            ) {
                let cap = if is_audio_gvs {
                    YT_AUDIO_PARALLEL_MAX_CONNS
                } else {
                    YT_VIDEO_PARALLEL_CONNS
                };
                candidate_conns.clamp(1, cap)
            } else {
                1u8
            };
            info!(
                "Task {} entering YouTube GVS explicit ranged downloader (clen={}, audio={}, conns={}, chunk={}B)",
                initial_task.id,
                known_clen,
                is_audio_gvs,
                effective_conns,
                if is_audio_gvs { audio_chunk_bytes } else { video_chunk_bytes }
            );
            gvs_needs_immediate_ladder = true;
            gvs_plain_get_already_failed = true;
            {
                let mut task = state.task.write();
                task.total_bytes = known_clen;
                task.supports_range = true;
                task.max_connections = effective_conns;
                if let Some(first_file) = task.files.first_mut() {
                    first_file.size_bytes = known_clen;
                }
            }
            state
                .estimated_total_bytes
                .store(known_clen, Ordering::Relaxed);
            crate::bump_state_version();
            (
                known_clen,
                true,
                initial_task.active_disk_path().to_string(),
                effective_conns,
            )
        } else {
            // Non-YouTube HTTP/HTTPS path:
            // Eliminate double-fetching! When `total_bytes > 0` is ALREADY known from either the
            // 5-minute TTL `probed_metadata_cache` (populated by `probe_download_url`) or caller
            // metadata on enqueue, SKIP `send_initial_probe` completely and launch pre-allocation +
            // parallel workers at t = 0ms!
            let cached_probe = self.media_fetcher.lookup_probed_metadata(&active_url);
            let known_total = if initial_task.total_bytes > 0 {
                initial_task.total_bytes
            } else {
                cached_probe.as_ref().map(|p| p.total_bytes).unwrap_or(0)
            };
            let known_supports_range = if initial_task.total_bytes > 0 {
                initial_task.supports_range
            } else {
                cached_probe
                    .as_ref()
                    .map(|p| p.supports_range)
                    .unwrap_or(initial_task.supports_range)
            };
            let is_onion = is_onion_url(&active_url);

            // Fast Path A: metadata already known and Range supported -> skip ALL probes and launch
            // sparse pre-allocation + ALL N workers (e.g. 16/16) simultaneously at t = 0ms!
            if known_total > 0 && known_supports_range {
                if let Some(existing_hdrs) = state.probe_headers.read().clone() {
                    probe_integrity = existing_hdrs;
                } else if let Some(ref cp) = cached_probe {
                    let strong_etag = cp.etag.clone().filter(|s| is_strong_etag(s));
                    let lm = cp
                        .last_modified
                        .clone()
                        .filter(|s| !s.trim().is_empty());
                    if strong_etag.is_some() || lm.is_some() {
                        probe_integrity = ProbeIntegrityHeaders {
                            etag: strong_etag,
                            last_modified: lm,
                            ..ProbeIntegrityHeaders::default()
                        };
                        *state.probe_headers.write() = Some(probe_integrity.clone());
                    }
                }

                let effective_conns = resolve_effective_connections(
                    initial_task.max_connections,
                    known_total,
                    true,
                    is_onion,
                );
                info!(
                    "Task {} Fast Path A: zero-probe launch (total_bytes={}, conns={}, onion={})",
                    initial_task.id, known_total, effective_conns, is_onion
                );
                {
                    let mut task = state.task.write();
                    task.total_bytes = known_total;
                    task.supports_range = true;
                    task.max_connections = effective_conns;
                    if let Some(first_file) = task.files.first_mut() {
                        first_file.size_bytes = known_total;
                    }
                }
                state
                    .target_concurrency
                    .store(usize::from(effective_conns), Ordering::Release);
                state
                    .onion_allowed_conns
                    .store(effective_conns, Ordering::Release);
                state
                    .estimated_total_bytes
                    .store(known_total, Ordering::Relaxed);
                crate::bump_state_version();

                (
                    known_total,
                    true,
                    initial_task.active_disk_path().to_string(),
                    effective_conns,
                )
            } else {
                // Fast Path B: launch Connection #0 immediately at t = 0ms with a real payload
                // `GET Range: bytes=0-` (NEVER a throwaway HEAD or bytes=0-0!). On 206 we keep
                // Connection #0's live body stream for chunk 0 and spawn Connections 1..N at 0ms
                // stagger in the same millisecond. On 200 OK we stream Connection #0 to EOF (1/1).
                let task_use_tor =
                    is_onion_url(&active_url) || state.pinned_use_tor.load(Ordering::Acquire);
                let resp = self
                    .send_initial_probe(
                        &active_url,
                        &settings,
                        &active_headers,
                        false,
                        task_use_tor,
                    )
                    .await?;

                let status = resp.status();
                info!(
                    "Task {} Fast Path B live GET HTTP {} for {}",
                    initial_task.id,
                    status.as_u16(),
                    truncate_url_for_log(&active_url)
                );
                if !status.is_success() {
                    error!(
                        "Task {} rejected by server with HTTP {} for {}",
                        initial_task.id,
                        status.as_u16(),
                        truncate_url_for_log(&active_url)
                    );
                    let detail = match status {
                        StatusCode::UNAUTHORIZED | StatusCode::FORBIDDEN => {
                            format!("Access denied (HTTP {})", status.as_u16())
                        }
                        StatusCode::NOT_FOUND | StatusCode::GONE => {
                            format!("File not found on server (HTTP {})", status.as_u16())
                        }
                        StatusCode::RANGE_NOT_SATISFIABLE => {
                            "Server rejected byte-range request (HTTP 416)".to_string()
                        }
                        _ => format!("Server returned HTTP {}", status.as_u16()),
                    };
                    return Err(EngineError::InvalidState(detail));
                }

                // Auto-promote extensionless HLS URLs discovered via Content-Type header
                let resp_ct = resp
                    .headers()
                    .get(CONTENT_TYPE)
                    .and_then(|v| v.to_str().ok())
                    .unwrap_or("");
                if is_hls_mime(resp_ct) {
                    info!(
                        "Task {} detected HLS Content-Type '{}'; switching to native Rust HLS downloader",
                        initial_task.id, resp_ct
                    );
                    let cur_url = active_url.clone();
                    let cur_hdrs = active_headers.clone();
                    self.promote_task_to_hls(&state, cur_url, cur_hdrs);
                    drop(resp);
                    return self.run_hls_task(state, cancel_rx).await;
                }

                let probe = inspect_probe_response(&resp);
                let resolved_header_name =
                    resolve_filename_from_headers(&initial_task.name, resp.headers());
                let check_name = resolved_header_name
                    .as_deref()
                    .or(probe.suggested_filename.as_deref())
                    .unwrap_or(&initial_task.name);
                if is_html_or_text_error_mime(resp_ct)
                    && is_media_like_target(check_name, &active_url)
                {
                    let mime_short = resp_ct.split(';').next().unwrap_or(resp_ct).trim();
                    let err = EngineError::InvalidState(format!(
                        "Server returned an error page ({mime_short}) instead of the media file"
                    ));
                    drop(resp);
                    return Err(err);
                }

                probe_integrity = parse_probe_integrity_headers(resp.headers(), &active_url);
                *state.probe_headers.write() = Some(probe_integrity.clone());

                let mut updated_final_path = initial_task.final_path.clone();
                let mut updated_name = initial_task.name.clone();
                let mut updated_disk_path = initial_task.active_disk_path().to_string();

                let is_onion_staged = is_onion
                    && initial_task
                        .storage_path
                        .as_deref()
                        .is_some_and(|p| p.ends_with(".ofapart"));
                let allow_disp_rename = (initial_task.storage_path.is_none() || is_onion_staged)
                    && initial_task.child_task_id.is_none()
                    && !initial_task.internal_hidden;
                if allow_disp_rename {
                    if let Some(disp_name) = resolved_header_name.or(probe.suggested_filename) {
                        if let Some(parent) = Path::new(&updated_final_path).parent() {
                            let unique_path = self.resolve_unique_task_output_path(
                                &parent.to_string_lossy(),
                                &disp_name,
                                &initial_task.id,
                            );
                            updated_name = Path::new(&unique_path)
                                .file_name()
                                .and_then(|n| n.to_str())
                                .filter(|s| !s.is_empty())
                                .unwrap_or(&disp_name)
                                .to_string();
                            updated_final_path = unique_path;
                            if !is_onion_staged {
                                updated_disk_path = updated_final_path.clone();
                            }
                        }
                    }
                }

                // Case 1: 206 Partial Content with valid total_bytes >= 256 KiB -> fan out 1..N at 0ms
                // Case 2: 200 OK or missing total length -> seamless 1/1 on Connection #0's live stream
                let effective_conns = resolve_effective_connections(
                    initial_task.max_connections,
                    probe.total_bytes,
                    probe.supports_range,
                    is_onion,
                );
                info!(
                    "Task {} live stream ready (status={}, total_bytes={}, supports_range={}, conns={}, onion={}, name='{}')",
                    initial_task.id,
                    status.as_u16(),
                    probe.total_bytes,
                    probe.supports_range,
                    effective_conns,
                    is_onion,
                    updated_name
                );

                {
                    let mut task = state.task.write();
                    task.name = updated_name.clone();
                    task.final_path = updated_final_path;
                    task.total_bytes = probe.total_bytes;
                    task.supports_range = probe.supports_range;
                    task.max_connections = effective_conns;
                    if let Some(first_file) = task.files.first_mut() {
                        first_file.relative_path = updated_name;
                        first_file.size_bytes = probe.total_bytes;
                    }
                }
                state
                    .target_concurrency
                    .store(usize::from(effective_conns), Ordering::Release);
                state
                    .onion_allowed_conns
                    .store(effective_conns, Ordering::Release);
                state
                    .estimated_total_bytes
                    .store(probe.total_bytes, Ordering::Relaxed);
                crate::bump_state_version();

                // NEVER drop Connection #0's live stream!
                // - On 206 Partial Content: Slot 0 reads strictly through chunk_0_end while Slots 1..N
                //   launch simultaneously with 0ms stagger (zero wasted bytes, zero extra RTT).
                // - On 200 OK: Slot 0 streams byte 0..EOF cleanly as a 1/1 single-stream download.
                initial_response_for_seg0 = Some(resp);
                (
                    probe.total_bytes,
                    probe.supports_range,
                    updated_disk_path,
                    effective_conns,
                )
            }
        };

        if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
            return Ok(());
        }

        // Optional safe sidecar fetch for Tier 1a (.bao) or Tier 3 (.meta4) discovered via Link headers
        let mut fetched_bao_outboard: Option<Vec<u8>> = None;
        let mut parsed_metalink: Option<ParsedMetalink4> = None;

        if settings.adaptive_integrity_enabled {
            if let Some(ref bao_url) = probe_integrity.bao_outboard_url {
                fetched_bao_outboard = self
                    .fetch_safe_sidecar_bytes(bao_url, &settings, MAX_SIDECAR_BAO_BYTES)
                    .await;
            }
            if fetched_bao_outboard.is_none() {
                if let Some(ref ml_url) = probe_integrity.metalink_url {
                    if let Some(xml_bytes) = self
                        .fetch_safe_sidecar_bytes(ml_url, &settings, MAX_SIDECAR_METALINK_BYTES)
                        .await
                    {
                        if let Ok(xml_str) = std::str::from_utf8(&xml_bytes) {
                            parsed_metalink = parse_metalink4_xml(xml_str);
                        }
                    }
                }
            }
        }

        if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
            return Ok(());
        }

        // Negotiate highest tier of the 4-Tier Adaptive Merkle & Composable Verification Engine
        let integrity_engine = {
            let hints = state.integrity_hints.read().clone();
            Arc::new(IntegrityEngine::negotiate(
                &active_url,
                total_bytes,
                &hints,
                &probe_integrity,
                parsed_metalink,
                fetched_bao_outboard,
                settings.etag_if_range_guard,
            ))
        };
        *state.integrity_engine.write() = Some(Arc::clone(&integrity_engine));
        {
            let mut task = state.task.write();
            task.integrity = integrity_engine.telemetry_snapshot();
        }

        // Permanent in-place pre-allocation for non-YouTube multi-segment downloads;
        // for YouTube GVS sequential staging files, pass 0 so on-disk file length always equals
        // exact bytes written (eliminating `written > clen` counter drift on resume/retry).
        let prealloc_bytes = if is_googlevideo_url(&active_url) {
            0
        } else {
            total_bytes
        };
        let file_handle = Arc::new(self.open_output_file_with_fallback(
            &state,
            &target_disk_path,
            prealloc_bytes,
        )?);

        // Initialize or reuse worker slots
        let mut active_supports_range = supports_range;
        // Strictly initialize concurrency to the full requested connection count (0ms ramp-up).
        let is_onion_task = is_onion_url(&active_url);
        state
            .target_concurrency
            .store(usize::from(target_connections), Ordering::Release);
        *state.throttle_stepdown_at.lock() = None;
        state.first_bytes_received.store(false, Ordering::Release);
        *state.launch_instant.write() = Instant::now();
        if is_onion_task {
            state
                .onion_allowed_conns
                .store(target_connections, Ordering::Release);
            state
                .onion_max_concurrency
                .store(usize::from(target_connections), Ordering::Release);
            state.onion_error_timestamps.lock().clear();
            *state.onion_last_error_at.lock() = None;
            *state.onion_last_recovery_at.lock() = None;
            *state.onion_handoff_http200_resp.lock() = None;
            state
                .onion_restart_single_stream
                .store(false, Ordering::Release);
        }
        let slots: Vec<Arc<WorkerSlot>> = if is_resuming {
            let existing = state.slots.read().clone();
            {
                let mut intervals = state.written_intervals.lock();
                intervals.clear();
                for s in &existing {
                    let dl = s.downloaded_bytes.load(Ordering::Acquire);
                    if dl > 0 {
                        let start = s.start_byte.load(Ordering::Acquire);
                        merge_written_interval(&mut intervals, start, dl);
                    }
                }
                let exact_resumed = sum_written_intervals(&intervals);
                state
                    .total_downloaded
                    .store(exact_resumed, Ordering::Release);
            }
            existing
        } else {
            state.written_intervals.lock().clear();
            let built = build_initial_slots(total_bytes, supports_range, target_connections);
            *state.slots.write() = built.clone();
            {
                let mut task = state.task.write();
                task.segments = built.iter().map(|s| s.snapshot()).collect();
                let _ = self.storage.update_existing_task(&task);
            }
            built
        };

        // Emit immediate UI snapshot right after preallocation + slots (resolved filename,
        // total_bytes, ALL 0..N workers initialized as Connecting until first payload byte).
        self.record_telemetry_tick(&state, 0, false);
        crate::bump_state_version();

        // Spawn 250ms lock-free atomic telemetry loop with 1.5s batched SQLite checkpointing
        let (checkpoint_stop_tx, mut checkpoint_stop_rx) = watch::channel(false);
        let cp_engine = Arc::clone(&self);
        let cp_state = Arc::clone(&state);
        let cp_handle = tokio::spawn(async move {
            let mut ticker = tokio::time::interval(Duration::from_millis(TELEMETRY_TICK_MS));
            ticker.tick().await;
            let mut last_tick = Instant::now();
            let mut tick_count: u32 = 0;
            loop {
                tokio::select! {
                    _ = checkpoint_stop_rx.changed() => break,
                    _ = ticker.tick() => {
                        let now = Instant::now();
                        let elapsed_ms = now.duration_since(last_tick).as_millis() as u64;
                        last_tick = now;
                        tick_count = tick_count.wrapping_add(1);
                        let persist = (tick_count % SQLITE_CHECKPOINT_TICKS) == 0;
                        cp_engine.record_telemetry_tick(&cp_state, elapsed_ms, persist);
                    }
                }
            }
        });

        let gvs_403_triggered = Arc::new(AtomicBool::new(gvs_needs_immediate_ladder));
        let mut first_error: Option<EngineError> = None;

        if !gvs_needs_immediate_ladder && !self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
            // Spawn segment workers (1..=32 multi-socket HTTP/1.1 for HTTP; 1 continuous HTTP/2
            // stream for YouTube GVS) with a scoped phase cancel channel so any mid-download GVS
            // HTTP 403 or truncation escalates cleanly into the GVS fallback & rotation ladder.
            let (phase_cancel_tx, phase_cancel_rx) = watch::channel(*cancel_rx.borrow());
            let forward_tx = phase_cancel_tx.clone();
            let mut user_cancel_fwd = cancel_rx.clone();
            let cancel_bridge = tokio::spawn(async move {
                loop {
                    if *user_cancel_fwd.borrow() {
                        let _ = forward_tx.send(true);
                        break;
                    }
                    if user_cancel_fwd.changed().await.is_err() {
                        break;
                    }
                }
            });

            let mut join_handles = Vec::with_capacity(slots.len());
            let mut seg0_response = initial_response_for_seg0;

            for (idx, slot) in slots.iter().enumerate() {
                let worker_engine = Arc::clone(&self);
                let worker_state = Arc::clone(&state);
                let worker_file = Arc::clone(&file_handle);
                let worker_slot = Arc::clone(slot);
                let worker_integrity = Arc::clone(&integrity_engine);
                let worker_cancel = phase_cancel_rx.clone();
                let worker_403_hook =
                    Some((Arc::clone(&gvs_403_triggered), phase_cancel_tx.clone()));
                let initial_resp = if idx == 0 { seg0_response.take() } else { None };

                join_handles.push(tokio::spawn(async move {
                    worker_engine
                        .run_worker(
                            worker_state,
                            worker_file,
                            worker_slot,
                            worker_integrity,
                            worker_cancel,
                            worker_403_hook,
                            initial_resp,
                            supports_range,
                        )
                        .await
                }));
            }

            for handle in join_handles {
                match handle.await {
                    Ok(Ok(())) => {}
                    Ok(Err(err)) => {
                        if first_error.is_none() {
                            first_error = Some(err);
                        }
                    }
                    Err(join_err) => {
                        if first_error.is_none() {
                            first_error = Some(EngineError::InvalidState(join_err.to_string()));
                        }
                    }
                }
            }
            cancel_bridge.abort();

            // If any `.onion` worker caught a server ignoring `Range` (HTTP 200 OK for offset > 0)
            // or emitting mismatched `Content-Range` / `multipart/byteranges`, abort parallel mode,
            // truncate the staging file, and cleanly restart ONCE in strict single-stream mode from byte 0.
            if state.onion_restart_single_stream.load(Ordering::Acquire)
                && !state.onion_single_stream_restarted.load(Ordering::Acquire)
                && !self.is_task_cancelled_or_terminal(&state, &cancel_rx)
            {
                warn!(
                    "Task {} restarting .onion download cleanly as single sequential stream from byte 0",
                    initial_task.id
                );
                state
                    .onion_single_stream_restarted
                    .store(true, Ordering::Release);
                state
                    .onion_restart_single_stream
                    .store(false, Ordering::Release);
                state
                    .target_concurrency
                    .store(1, Ordering::Release);
                state.onion_allowed_conns.store(1, Ordering::Release);
                state.onion_max_concurrency.store(1, Ordering::Release);
                active_supports_range = false;
                first_error = None;
                state.repair_queue.lock().clear();
                state.written_intervals.lock().clear();
                let reused_http200_resp = state.onion_handoff_http200_resp.lock().take();
                truncate_staging_file(file_handle.path());
                state.sync_downloaded_bytes(0);
                state.speed_estimator.lock().reset(0);
                let single_slots = build_initial_slots(total_bytes, false, 1);
                *state.slots.write() = single_slots.clone();
                {
                    let mut task = state.task.write();
                    task.supports_range = false;
                    task.max_connections = 1;
                    task.segments = single_slots.iter().map(|s| s.snapshot()).collect();
                    let _ = self.storage.update_existing_task(&task);
                }
                crate::bump_state_version();
                if reused_http200_resp.is_some() {
                    info!(
                        "Task {} reusing live HTTP 200 response from byte 0 in conns=1 mode (zero extra roundtrip)",
                        initial_task.id
                    );
                }
                if let Some(slot0) = single_slots.first() {
                    if let Err(err) = Arc::clone(&self)
                        .run_worker(
                            Arc::clone(&state),
                            Arc::clone(&file_handle),
                            Arc::clone(slot0),
                            Arc::clone(&integrity_engine),
                            cancel_rx.clone(),
                            None,
                            reused_http200_resp,
                            false,
                        )
                        .await
                    {
                        first_error = Some(err);
                    }
                }
            }

            // Drain any remaining Tor circuit-handoff slices queued just before the last sibling exited
            if first_error.is_none()
                && active_supports_range
                && !self.is_task_cancelled_or_terminal(&state, &cancel_rx)
                && !state.repair_queue.lock().is_empty()
            {
                if let Some(drain_slot) = slots.first() {
                    if let Err(err) = Arc::clone(&self)
                        .run_worker(
                            Arc::clone(&state),
                            Arc::clone(&file_handle),
                            Arc::clone(drain_slot),
                            Arc::clone(&integrity_engine),
                            cancel_rx.clone(),
                            None,
                            None,
                            active_supports_range,
                        )
                        .await
                    {
                        first_error = Some(err);
                    }
                }
            }
        }

        // Dual-path YouTube GVS execution:
        // Level 1: Fast Rust primary (`conns=3` 8 MiB parallel video with zero-loss downgrade to
        //          `conns=1`; `conns=1` 2 MiB audio with 512 KiB sub-chunk fallback).
        // Level 2: Automatic bulletproof embedded `yt-dlp` fallback writing directly to exact
        //          `mux_staging/<task_id>.video.part` / `.audio.part` on any HTTP 403/410.
        let mut gvs_fallback_to_ytdlp = false;
        if gvs_403_triggered.load(Ordering::Acquire)
            && !self.is_task_cancelled_or_terminal(&state, &cancel_rx)
        {
            first_error = None;
            match self
                .run_gvs_403_fallback_ladder(
                    &state,
                    &file_handle,
                    &integrity_engine,
                    &mut active_url,
                    &mut active_headers,
                    total_bytes,
                    gvs_plain_get_already_failed,
                    &settings,
                    &cancel_rx,
                )
                .await
            {
                Ok(GvsFallbackOutcome::Completed) => {}
                Ok(GvsFallbackOutcome::Cancelled) => {}
                Ok(GvsFallbackOutcome::FallbackToYtDlp) => {
                    gvs_fallback_to_ytdlp = true;
                }
                Err(err) => {
                    first_error = Some(err);
                }
            }
        }

        let _ = checkpoint_stop_tx.send(true);
        let _ = cp_handle.await;

        let _ = file_handle.fsync();
        self.record_telemetry_tick(&state, 1000, true);

        if gvs_fallback_to_ytdlp {
            let fallback_output_path = file_handle.path().to_string();
            let _ = file_handle.close();
            if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                return Ok(());
            }
            return self
                .run_ytdlp_native_track_fallback(&state, &fallback_output_path, &cancel_rx)
                .await;
        }

        if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
            let _ = file_handle.close();
            return Ok(());
        }

        if let Some(err) = first_error {
            let _ = file_handle.close();
            return Err(err);
        }

        // Transition to Verifying while file handle is still open for zero-re-read & pinpoint checks
        {
            let mut task = state.task.write();
            task.status = DownloadStatus::Verifying;
            task.speed_bps = 0;
            if task.total_bytes == 0 {
                let dl = state.total_downloaded.load(Ordering::Acquire);
                task.total_bytes = dl;
                state.estimated_total_bytes.store(dl, Ordering::Relaxed);
            }
            task.integrity = integrity_engine.telemetry_snapshot();
            let _ = self.storage.update_existing_task(&task);
        }
        crate::bump_state_version();

        // 4-Tier Adaptive Completion Verification (with Tier 4 high-risk pinpoint auto-repair pass)
        let mut final_outcome =
            integrity_engine.verify_on_completion(&file_handle, active_supports_range);
        if let FinalVerificationOutcome::NeedsPinpointRepair(repair_orders) = final_outcome {
            warn!(
                "Executing {} Tier-4 high-risk pinpoint repair(s) before final digest re-check",
                repair_orders.len()
            );
            {
                let mut q = state.repair_queue.lock();
                for order in repair_orders {
                    q.push_back(order);
                }
            }
            if let Some(repair_slot) = slots.first() {
                let repair_res = Arc::clone(&self)
                    .run_worker(
                        Arc::clone(&state),
                        Arc::clone(&file_handle),
                        Arc::clone(repair_slot),
                        Arc::clone(&integrity_engine),
                        cancel_rx.clone(),
                        None,
                        None,
                        active_supports_range,
                    )
                    .await;
                if let Err(err) = repair_res {
                    let _ = file_handle.close();
                    return Err(err);
                }
                let _ = file_handle.fsync();
            }
            final_outcome = integrity_engine.verify_on_completion(&file_handle, false);
        }

        // Release file descriptor now that all in-place writes and streaming repairs finished
        let _ = file_handle.close();

        let (zero_reread_ok, verified_crc32c_hex, precheck_failure) = match final_outcome {
            FinalVerificationOutcome::Verified {
                zero_reread,
                verified_crc32c_hex,
                ..
            } => (zero_reread, verified_crc32c_hex, None),
            FinalVerificationOutcome::Failed(reason) => (false, None, Some(reason)),
            FinalVerificationOutcome::NeedsPinpointRepair(_) => (false, None, None),
        };

        // Run Ultra-Fast Post-Download Checksum Verification & 3-Stage Smart Auto-Repair Engine:
        // - Zero-re-read O(log N) CRC32C when applicable
        // - Parallel Rayon NEON BLAKE3 over 64 MB sliding windows
        // - C++20 mmap64 + ARMv8 Crypto SHA-256 / SHA-512 / SHA-1 / MD5 / CRC32
        // - Stage 1 (Pinpoint Tree) -> Stage 2 (Risk-Scored Segments) -> Stage 3 (Delta-Probe Bisection)
        let post_ctx = self.build_post_checksum_context(&state, verified_crc32c_hex.clone());
        let post_outcome = self
            .post_repair_engine
            .verify_and_repair(post_ctx, &settings)
            .await;

        let (staging_disk_path, target_final_path, target_display_name, is_hidden_onion_staging) = {
            let t = state.task.read();
            let sp = t.storage_path.clone();
            let hidden_onion = is_onion_task
                && sp.as_deref().is_some_and(|p| p.ends_with(".ofapart"));
            (
                t.active_disk_path().to_string(),
                t.final_path.clone(),
                t.name.clone(),
                hidden_onion,
            )
        };

        let expected_total_for_verify = state.task.read().total_bytes;
        let task_use_tor = is_onion_task || state.pinned_use_tor.load(Ordering::Acquire);
        let mut origin_match_verified = false;
        let mut origin_byte_exact_verified = false;
        let mut repaired_container_verified = false;
        let container_and_coverage_failure: Option<String> = if !is_googlevideo_url(&active_url) {
            let (cov_check, exact_covered_now) = {
                let intervals = state.written_intervals.lock();
                (
                    verify_exact_byte_coverage(&intervals, expected_total_for_verify),
                    sum_written_intervals(&intervals),
                )
            };
            match cov_check {
                Err(reason) => Some(reason),
                Ok(()) => match verify_container_outcome(
                    &staging_disk_path,
                    &target_display_name,
                    expected_total_for_verify,
                ) {
                    ContainerCheckOutcome::Ok => None,
                    ContainerCheckOutcome::OriginVerifyRequired {
                        mut offending_offset,
                        mut reason,
                        has_valid_magic,
                    } => {
                        let is_complete_bytes = expected_total_for_verify > 0
                            && exact_covered_now == expected_total_for_verify;
                        let task_id_log = state.task.read().id.clone();
                        if is_complete_bytes {
                            match self
                                .spot_check_origin_range(
                                    &active_url,
                                    &active_headers,
                                    &settings,
                                    &staging_disk_path,
                                    offending_offset,
                                    expected_total_for_verify,
                                    task_use_tor,
                                    0,
                                )
                                .await
                            {
                                OriginSpotCheckResult::Match => {
                                    warn!(
                                        "Task {} container anomaly ({}) matches origin byte-for-byte; accepting as Verified (Origin Match)",
                                        task_id_log, reason
                                    );
                                    origin_match_verified = true;
                                    None
                                }
                                OriginSpotCheckResult::Mismatch {
                                    origin_len,
                                    local_len,
                                } => {
                                    warn!(
                                        "Task {} origin spot-check mismatch at offset={} (local={}B vs origin={}B); attempting up to {} fresh-circuit auto-repairs",
                                        task_id_log,
                                        offending_offset,
                                        local_len,
                                        origin_len,
                                        ONION_MAX_CONTAINER_REPAIR_ATTEMPTS
                                    );
                                    let mut resolved_failure: Option<String> = Some(reason.clone());
                                    for attempt_idx in 1..=ONION_MAX_CONTAINER_REPAIR_ATTEMPTS {
                                        match self
                                            .repair_corrupted_window(
                                                &state,
                                                &active_url,
                                                &active_headers,
                                                &settings,
                                                &staging_disk_path,
                                                offending_offset,
                                                expected_total_for_verify,
                                                task_use_tor,
                                                attempt_idx,
                                            )
                                            .await
                                        {
                                            Ok(()) => {
                                                match verify_container_outcome(
                                                    &staging_disk_path,
                                                    &target_display_name,
                                                    expected_total_for_verify,
                                                ) {
                                                    ContainerCheckOutcome::Ok => {
                                                        info!(
                                                            "Task {} container auto-repair succeeded on attempt {}/{} at offset={}",
                                                            task_id_log,
                                                            attempt_idx,
                                                            ONION_MAX_CONTAINER_REPAIR_ATTEMPTS,
                                                            offending_offset
                                                        );
                                                        repaired_container_verified = true;
                                                        resolved_failure = None;
                                                        break;
                                                    }
                                                    ContainerCheckOutcome::OriginVerifyRequired {
                                                        offending_offset: next_off,
                                                        reason: next_reason,
                                                        ..
                                                    } => {
                                                        offending_offset = next_off;
                                                        reason = next_reason;
                                                        resolved_failure = Some(reason.clone());
                                                        warn!(
                                                            "Task {} container re-check still anomalous after repair attempt {}/{}: {}",
                                                            task_id_log,
                                                            attempt_idx,
                                                            ONION_MAX_CONTAINER_REPAIR_ATTEMPTS,
                                                            reason
                                                        );
                                                    }
                                                    ContainerCheckOutcome::CorruptChunk {
                                                        offset: next_off,
                                                        reason: next_reason,
                                                    } => {
                                                        offending_offset = next_off;
                                                        reason = next_reason;
                                                        resolved_failure = Some(reason.clone());
                                                        warn!(
                                                            "Task {} container re-check corrupt after repair attempt {}/{}: {}",
                                                            task_id_log,
                                                            attempt_idx,
                                                            ONION_MAX_CONTAINER_REPAIR_ATTEMPTS,
                                                            reason
                                                        );
                                                    }
                                                }
                                            }
                                            Err(rep_err) => {
                                                warn!(
                                                    "Task {} container auto-repair attempt {}/{} failed at offset={}: {}",
                                                    task_id_log,
                                                    attempt_idx,
                                                    ONION_MAX_CONTAINER_REPAIR_ATTEMPTS,
                                                    offending_offset,
                                                    rep_err
                                                );
                                                resolved_failure = Some(reason.clone());
                                            }
                                        }
                                    }
                                    resolved_failure
                                }
                                OriginSpotCheckResult::Unavailable(spot_err) => {
                                    if task_use_tor && has_valid_magic {
                                        warn!(
                                            "Task {} origin spot-check unavailable on Tor after 100% completion ({}/{} bytes, offset={}): {}; accepting as Verified (Byte-Exact)",
                                            task_id_log,
                                            exact_covered_now,
                                            expected_total_for_verify,
                                            offending_offset,
                                            spot_err
                                        );
                                        origin_byte_exact_verified = true;
                                        None
                                    } else {
                                        warn!(
                                            "Task {} origin spot-check unavailable (tor={}, has_valid_magic={}, offset={}): {}",
                                            task_id_log,
                                            task_use_tor,
                                            has_valid_magic,
                                            offending_offset,
                                            spot_err
                                        );
                                        Some(reason)
                                    }
                                }
                            }
                        } else if task_use_tor && expected_total_for_verify == 0 && has_valid_magic {
                            warn!(
                                "Task {} stream-EOF container anomaly ({}) with valid magic bytes; accepting as Verified (Stream EOF)",
                                task_id_log, reason
                            );
                            origin_byte_exact_verified = true;
                            None
                        } else {
                            Some(reason)
                        }
                    }
                    ContainerCheckOutcome::CorruptChunk { offset, reason } => {
                        let is_complete_bytes = expected_total_for_verify > 0
                            && exact_covered_now == expected_total_for_verify;
                        if is_complete_bytes
                            && task_use_tor
                            && offset < expected_total_for_verify
                        {
                            let task_id_log = state.task.read().id.clone();
                            warn!(
                                "Task {} corrupt chunk at offset={} ({}); attempting up to {} fresh-circuit auto-repairs",
                                task_id_log,
                                offset,
                                reason,
                                ONION_MAX_CONTAINER_REPAIR_ATTEMPTS
                            );
                            let mut resolved_failure: Option<String> = Some(reason.clone());
                            let mut cur_offset = offset;
                            for attempt_idx in 1..=ONION_MAX_CONTAINER_REPAIR_ATTEMPTS {
                                if let Ok(()) = self
                                    .repair_corrupted_window(
                                        &state,
                                        &active_url,
                                        &active_headers,
                                        &settings,
                                        &staging_disk_path,
                                        cur_offset,
                                        expected_total_for_verify,
                                        task_use_tor,
                                        attempt_idx,
                                    )
                                    .await
                                {
                                    match verify_container_outcome(
                                        &staging_disk_path,
                                        &target_display_name,
                                        expected_total_for_verify,
                                    ) {
                                        ContainerCheckOutcome::Ok => {
                                            repaired_container_verified = true;
                                            resolved_failure = None;
                                            break;
                                        }
                                        ContainerCheckOutcome::OriginVerifyRequired {
                                            offending_offset,
                                            reason: next_reason,
                                            has_valid_magic,
                                        } => {
                                            if has_valid_magic {
                                                origin_match_verified = true;
                                                resolved_failure = None;
                                                break;
                                            }
                                            cur_offset = offending_offset;
                                            resolved_failure = Some(next_reason);
                                        }
                                        ContainerCheckOutcome::CorruptChunk {
                                            offset: next_off,
                                            reason: next_reason,
                                        } => {
                                            cur_offset = next_off;
                                            resolved_failure = Some(next_reason);
                                        }
                                    }
                                }
                            }
                            resolved_failure
                        } else {
                            Some(reason)
                        }
                    }
                },
            }
        } else {
            None
        };

        let mut task = state.task.write();
        task.computed_checksums = post_outcome.computed_checksums;
        task.downloaded_bytes = state.total_downloaded.load(Ordering::Acquire);
        task.duration_secs = state.current_duration_secs();
        task.speed_bps = 0;
        task.active_connections = 0;
        {
            let slots = state.slots.read();
            for s in slots.iter() {
                s.pending_bytes.store(0, Ordering::Release);
                s.speed_bps.store(0, Ordering::Release);
            }
            task.segments = slots.iter().map(|s| s.snapshot()).collect();
        }
        state.record_speed_history_sample(0);
        task.speed_history_bps = state.speed_history_bps.lock().iter().copied().collect();
        task.integrity = integrity_engine.telemetry_snapshot();

        let mut report = post_outcome.report;
        if repaired_container_verified && report.status == PostChecksumStatus::Skipped {
            report.status = PostChecksumStatus::RepairedAndVerified;
            report.detail_message =
                Some("Repaired and verified after origin spot-check".to_string());
        } else if origin_match_verified && report.status == PostChecksumStatus::Skipped {
            report.status = PostChecksumStatus::Verified;
            report.detail_message = Some("Verified (Origin Match)".to_string());
        } else if origin_byte_exact_verified && report.status == PostChecksumStatus::Skipped {
            report.status = PostChecksumStatus::Verified;
            report.detail_message = Some(if expected_total_for_verify == 0 {
                "Verified (Stream EOF)".to_string()
            } else {
                "Verified (Byte-Exact)".to_string()
            });
        }
        let report_status = report.status;
        let report_detail = report.detail_message.clone();
        let report_zero_reread = report.zero_reread;
        task.post_checksum_report = Some(report);

        let failed_reason = container_and_coverage_failure.or_else(|| match report_status {
            PostChecksumStatus::Mismatch | PostChecksumStatus::RepairFailed => report_detail
                .or(precheck_failure)
                .or_else(|| Some("Post-download checksum verification failed".to_string())),
            PostChecksumStatus::AutoRepairing => report_detail
                .or(precheck_failure)
                .or_else(|| Some("Post-download auto-repair interrupted before completion".to_string())),
            PostChecksumStatus::Skipped => precheck_failure,
            PostChecksumStatus::Verified | PostChecksumStatus::RepairedAndVerified => None,
        });

        if !is_googlevideo_url(&active_url) {
            let exact_covered = sum_written_intervals(&state.written_intervals.lock());
            if exact_covered > 0 {
                state.total_downloaded.store(exact_covered, Ordering::Release);
                task.downloaded_bytes = exact_covered;
            }
        }

        if let Some(reason) = failed_reason {
            let completed_ranges = task
                .segments
                .iter()
                .filter(|s| s.status == SegmentStatus::Completed)
                .count();
            error!(
                "Download task {} FAILED verification ({}/{} bytes, onion={}, completed_ranges={}/{}, staging_preserved={}): {}",
                task.id,
                task.downloaded_bytes,
                task.total_bytes,
                is_onion_task,
                completed_ranges,
                task.segments.len(),
                is_hidden_onion_staging,
                reason
            );
            // Preserve hidden `.ofapart` staging + per-segment `(start, cursor, end)` progress
            // so Retry/Resume continues from exact written offsets instead of restarting at 0%.
            task.status = DownloadStatus::Failed;
            task.error_message = Some(reason);
            let _ = self.storage.update_existing_task(&task);
            crate::bump_state_version();
            return Ok(());
        }

        if is_hidden_onion_staging {
            match publish_staged_file_atomically(&staging_disk_path, &target_final_path) {
                Ok(published_path) => {
                    let published_name = Path::new(&published_path)
                        .file_name()
                        .and_then(|n| n.to_str())
                        .filter(|s| !s.is_empty())
                        .map(|s| s.to_string())
                        .unwrap_or_else(|| task.name.clone());
                    task.final_path = published_path;
                    task.name = published_name.clone();
                    task.storage_path = None;
                    if let Some(first_file) = task.files.first_mut() {
                        first_file.relative_path = published_name;
                    }
                }
                Err(pub_err) => {
                    let msg = format!(
                        "Verified download could not be saved to Downloads: {pub_err}"
                    );
                    let completed_ranges = task
                        .segments
                        .iter()
                        .filter(|s| s.status == SegmentStatus::Completed)
                        .count();
                    error!(
                        "Download task {} FAILED atomic publish ({}/{} bytes, onion={}, completed_ranges={}/{}): {}",
                        task.id,
                        task.downloaded_bytes,
                        task.total_bytes,
                        is_onion_task,
                        completed_ranges,
                        task.segments.len(),
                        msg
                    );
                    task.status = DownloadStatus::Failed;
                    task.error_message = Some(msg);
                    let _ = self.storage.update_existing_task(&task);
                    crate::bump_state_version();
                    return Ok(());
                }
            }
        }

        task.status = DownloadStatus::Completed;
        task.completed_at_epoch = Some(now_epoch_secs());
        task.error_message = None;
        let final_total_bytes = task.total_bytes;
        let final_downloaded_bytes = task.downloaded_bytes;
        state
            .estimated_total_bytes
            .store(final_total_bytes, Ordering::Relaxed);
        if let Some(first_file) = task.files.first_mut() {
            first_file.size_bytes = final_total_bytes;
            first_file.downloaded_bytes = final_downloaded_bytes;
        }
        let _ = self.storage.update_existing_task(&task)?;
        crate::bump_state_version();
        let elapsed_ms = state.launch_instant.read().elapsed().as_millis();
        info!(
            "Download task {} completed ({} bytes in {}ms, conns={}, tier={}, zero_reread={}, post_status={:?})",
            task.id,
            task.downloaded_bytes,
            elapsed_ms,
            task.max_connections,
            task.integrity.active_protocol_name,
            zero_reread_ok || report_zero_reread,
            report_status
        );
        Ok(())
    }

    fn open_output_file_with_fallback(
        &self,
        state: &TaskState,
        preferred_path: &str,
        total_bytes: u64,
    ) -> Result<NativeFileHandle, EngineError> {
        let apply_resolved_disk_path = |resolved_path: &str| {
            let mut task = state.task.write();
            if task.storage_path.is_some() {
                // Intermediate `.video.part`/`.audio.part` lives in private `mux_staging/`;
                // ONLY update `storage_path` and NEVER overwrite the public `final_path` or `name`!
                task.storage_path = Some(resolved_path.to_string());
            } else {
                task.final_path = resolved_path.to_string();
                if let Some(fname) = Path::new(resolved_path).file_name().and_then(|n| n.to_str()) {
                    task.name = fname.to_string();
                    if let Some(first_file) = task.files.first_mut() {
                        first_file.relative_path = fname.to_string();
                    }
                }
            }
            let _ = self.storage.update_existing_task(&task);
            crate::bump_state_version();
        };

        // 1. Try public destination with automatic Scoped Storage EACCES deduplication `(1)`..`(99)`
        match NativeFileHandle::open_and_preallocate_with_public_dedup(preferred_path, total_bytes) {
            Ok((handle, resolved_path)) => {
                if resolved_path != preferred_path {
                    apply_resolved_disk_path(&resolved_path);
                }
                Ok(handle)
            }
            Err(primary_err) => {
                // 2. Last resort ONLY if public directory itself is unwritable even after `(1)`..`(99)`
                warn!(
                    "Opening '{}' failed even after public dedup ({}); falling back to private dir '{}'",
                    preferred_path,
                    primary_err,
                    self.fallback_download_dir.display()
                );
                let _ = std::fs::create_dir_all(&self.fallback_download_dir);
                let file_name = Path::new(preferred_path)
                    .file_name()
                    .and_then(|n| n.to_str())
                    .filter(|s| !s.is_empty())
                    .unwrap_or("download.bin");
                let fallback_path = join_download_path(
                    &self.fallback_download_dir.to_string_lossy(),
                    file_name,
                );
                let (handle, resolved_fallback) =
                    NativeFileHandle::open_and_preallocate_with_public_dedup(
                        &fallback_path,
                        total_bytes,
                    )?;
                apply_resolved_disk_path(&resolved_fallback);
                info!("Opened output file in fallback storage: '{resolved_fallback}'");
                Ok(handle)
            }
        }
    }

    async fn run_hls_task(
        self: Arc<Self>,
        state: Arc<TaskState>,
        cancel_rx: watch::Receiver<bool>,
    ) -> Result<(), EngineError> {
        let initial_task = state.task.read().clone();
        let settings = self.settings.read().clone();

        // Reset live byte counters when starting an HLS download pass
        state.sync_downloaded_bytes(0);

        // Paired tracks write to their `.part` staging file; single tasks to the public path.
        let is_staged = initial_task.storage_path.is_some();
        if is_staged {
            let _ = std::fs::remove_file(initial_task.active_disk_path());
        }
        let file_handle = Arc::new(self.open_output_file_with_fallback(
            &state,
            initial_task.active_disk_path(),
            0,
        )?);

        let sink = Arc::new(SegmentHlsSink {
            state: Arc::clone(&state),
            storage: Arc::clone(&self.storage),
        });

        let (checkpoint_stop_tx, mut checkpoint_stop_rx) = watch::channel(false);
        let cp_engine = Arc::clone(&self);
        let cp_state = Arc::clone(&state);
        let cp_handle = tokio::spawn(async move {
            let mut ticker = tokio::time::interval(Duration::from_millis(TELEMETRY_TICK_MS));
            ticker.tick().await;
            let mut last_tick = Instant::now();
            let mut tick_count: u32 = 0;
            loop {
                tokio::select! {
                    _ = checkpoint_stop_rx.changed() => break,
                    _ = ticker.tick() => {
                        let now = Instant::now();
                        let elapsed_ms = now.duration_since(last_tick).as_millis() as u64;
                        last_tick = now;
                        tick_count = tick_count.wrapping_add(1);
                        let persist = (tick_count % SQLITE_CHECKPOINT_TICKS) == 0;
                        cp_engine.record_telemetry_tick(&cp_state, elapsed_ms, persist);
                    }
                }
            }
        });

        let hls_conns = if is_googlevideo_url(&initial_task.url) {
            initial_task
                .max_connections
                .min(yt_hls_connections(state.is_audio_track.load(Ordering::Acquire)))
                .max(1)
        } else {
            initial_task
                .max_connections
                .clamp(MIN_CONNECTIONS, MAX_CONNECTIONS)
        };

        let hls_headers = synthesize_hls_task_headers(
            &initial_task.url,
            state.yt_webpage_url.read().as_deref(),
            &initial_task.custom_headers,
        );
        let hint_height = extract_height_hint_from_name(&initial_task.name);

        let hls_res = run_hls_download_with_context(
            Arc::clone(&self.network),
            settings,
            &initial_task.url,
            hls_headers,
            Arc::clone(&file_handle),
            hls_conns,
            hint_height,
            cancel_rx.clone(),
            sink,
        )
        .await;

        let _ = checkpoint_stop_tx.send(true);
        let _ = cp_handle.await;
        let _ = file_handle.fsync();
        self.record_telemetry_tick(&state, 1000, true);
        let _ = file_handle.close();

        if *cancel_rx.borrow() {
            return Ok(());
        }

        let summary = match hls_res {
            Ok(s) => s,
            Err(err) => {
                warn!(
                    "Native Rust HLS failed for task {} ({err}); attempting yt-dlp fallback",
                    initial_task.id
                );
                let fallback_task = state.task.read().clone();
                return self
                    .run_ytdlp_native_track_fallback(
                        &state,
                        fallback_task.active_disk_path(),
                        &cancel_rx,
                    )
                    .await;
            }
        };

        // Rename `.ts` -> `.mp4` automatically if stream was fMP4 (init segment + `.m4s`)
        let mut final_path = state.task.read().final_path.clone();
        let mut final_name = state.task.read().name.clone();
        if !is_staged && summary.is_fmp4 && final_path.to_ascii_lowercase().ends_with(".ts") {
            let mp4_path = format!("{}.mp4", &final_path[..final_path.len() - 3]);
            if std::fs::rename(&final_path, &mp4_path).is_ok() {
                final_path = mp4_path;
                if final_name.to_ascii_lowercase().ends_with(".ts") {
                    final_name = format!("{}.mp4", &final_name[..final_name.len() - 3]);
                }
            }
        }

        let mut task = state.task.write();
        task.final_path = final_path;
        task.name = final_name.clone();
        task.total_bytes = summary.total_bytes_written;
        task.downloaded_bytes = summary.total_bytes_written;
        state
            .estimated_total_bytes
            .store(summary.total_bytes_written, Ordering::Relaxed);
        state
            .total_downloaded
            .store(summary.total_bytes_written, Ordering::Release);
        task.duration_secs = state.current_duration_secs();
        task.speed_bps = 0;
        task.active_connections = 0;
        {
            let slots = state.slots.read();
            for s in slots.iter() {
                s.pending_bytes.store(0, Ordering::Release);
                s.speed_bps.store(0, Ordering::Release);
            }
            task.segments = slots.iter().map(|s| s.snapshot()).collect();
        }
        state.record_speed_history_sample(0);
        task.speed_history_bps = state.speed_history_bps.lock().iter().copied().collect();
        task.status = DownloadStatus::Completed;
        task.completed_at_epoch = Some(now_epoch_secs());
        task.error_message = None;
        let final_total_bytes = task.total_bytes;
        let final_downloaded_bytes = task.downloaded_bytes;
        if let Some(first_file) = task.files.first_mut() {
            first_file.relative_path = final_name;
            first_file.size_bytes = final_total_bytes;
            first_file.downloaded_bytes = final_downloaded_bytes;
        }
        let _ = self.storage.update_existing_task(&task)?;
        crate::bump_state_version();
        info!(
            "HLS task {} completed ({} segments, {} bytes, path='{}')",
            task.id, summary.segments_downloaded, task.downloaded_bytes, task.final_path
        );
        Ok(())
    }

    fn promote_task_to_hls(
        &self,
        state: &TaskState,
        hls_url: String,
        hls_headers: HashMap<String, String>,
    ) {
        let (task_id, old_part_path, old_child_id) = {
            let mut task = state.task.write();
            let tid = task.id.clone();
            let old_sp = task.storage_path.take();
            let old_child = task.child_task_id.take();
            task.pending_mux = None;
            task.protocol = DownloadProtocol::Hls;
            task.url = hls_url;
            task.custom_headers = hls_headers;
            task.error_message = None;
            let cleaned_base = task
                .name
                .strip_suffix(".video.part")
                .unwrap_or(&task.name)
                .to_string();
            let norm_name = normalize_hls_filename(&cleaned_base);
            if let Some(parent) = Path::new(&task.final_path).parent() {
                task.final_path = join_download_path(&parent.to_string_lossy(), &norm_name);
            }
            task.name = norm_name.clone();
            if let Some(first_file) = task.files.first_mut() {
                first_file.relative_path = norm_name;
            }
            let _ = self.storage.update_existing_task(&task);
            (tid, old_sp, old_child)
        };
        if let Some(part) = old_part_path {
            let _ = std::fs::remove_file(part);
        }
        // Cancel and delete the hidden companion audio child task so it cannot fail or leak
        // orphaned `.audio.part` files once the parent task is promoted to combined muxed HLS.
        if let Some(cid) = old_child_id {
            if cid != task_id {
                info!(
                    "Task {task_id} promoted to combined HLS; removing companion hidden audio task {cid}"
                );
                let _ = self.delete_task(&cid, true);
            }
        }
        crate::bump_state_version();
    }

    /// Executes an automatic embedded `yt-dlp` track download directly to `output_part_path`
    /// (`mux_staging/<task_id>.video.part` or `.audio.part` or final path for single-track
    /// downloads). Live progress flows back into Rust's `SpeedEstimator` via
    /// `nativeUpdateExternalTaskProgress`, and completion hands off cleanly to `AndroidMediaMuxerBridge`.
    async fn run_ytdlp_native_track_fallback(
        &self,
        state: &Arc<TaskState>,
        output_part_path: &str,
        cancel_rx: &watch::Receiver<bool>,
    ) -> Result<(), EngineError> {
        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            return Ok(());
        }

        let (task_id, task_url, task_protocol, initial_total) = {
            let t = state.task.read();
            (t.id.clone(), t.url.clone(), t.protocol, t.total_bytes)
        };
        let is_audio = state.is_audio_track.load(Ordering::Acquire)
            || is_youtube_audio_stream_url(&task_url);
        let is_non_yt_hls = !is_youtube_or_googlevideo_host(&task_url)
            && (task_protocol == DownloadProtocol::Hls
                || task_url.to_ascii_lowercase().contains(".m3u8")
                || is_hls_url(&task_url));
        let webpage_url = if is_non_yt_hls {
            // Never pass an unsupported host page URL (e.g., `vidara.to/v/...`) to yt-dlp when
            // we already have the direct `.m3u8` manifest URL.
            task_url.clone()
        } else {
            state
                .yt_webpage_url
                .read()
                .clone()
                .filter(|s| !s.trim().is_empty())
                .or_else(|| {
                    state
                        .source_video_id
                        .read()
                        .as_deref()
                        .map(|vid| format!("https://www.youtube.com/watch?v={vid}"))
                })
                .ok_or_else(|| {
                    EngineError::InvalidState(
                        "YouTube yt-dlp fallback unavailable: missing video webpage URL".into(),
                    )
                })?
        };
        let format_id = state
            .yt_format_id
            .read()
            .clone()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| extract_gvs_itag(&task_url).map(|i| i.to_string()))
            .unwrap_or_else(|| {
                if is_audio {
                    "bestaudio".to_string()
                } else {
                    "bestvideo".to_string()
                }
            });

        // Remove any partial Rust staging bytes before `yt-dlp` writes a clean track file
        let _ = std::fs::remove_file(output_part_path);
        if let Some(parent) = Path::new(output_part_path).parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        state.sync_downloaded_bytes(0);
        {
            let mut task = state.task.write();
            task.downloaded_bytes = 0;
            task.error_message = None;
            let _ = self.storage.update_existing_task(&task);
        }
        crate::bump_state_version();

        info!(
            "Task {} activating automatic yt-dlp fallback (webpage='{}', format_id='{}', audio={}, out='{}')",
            task_id, webpage_url, format_id, is_audio, output_part_path
        );

        let jni_task_id = task_id.clone();
        let jni_webpage = webpage_url.clone();
        let jni_format = format_id.clone();
        let jni_out = output_part_path.to_string();
        // Keep `running_task_ids` locked until the blocking `yt-dlp` subprocess actually exits,
        // even if `pause_task` aborts the async future mid-flight (prevents `Process ID already exists`).
        let blocking_run_hold = state
            .active_run_slot
            .lock()
            .as_ref()
            .and_then(Weak::upgrade);

        let queued_state = Arc::clone(state);
        let fallback_res = tokio::task::spawn_blocking(move || {
            let _slot_hold = blocking_run_hold;
            if queued_state.cancelled.load(Ordering::Acquire) {
                return Err("cancelled before yt-dlp started".to_string());
            }
            crate::run_ytdlp_track_download_from_native(
                &jni_task_id,
                &jni_webpage,
                &jni_format,
                &jni_out,
                is_audio,
            )
        })
        .await
        .map_err(|je| EngineError::InvalidState(format!("yt-dlp fallback task aborted: {je}")))?;

        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            let _ = std::fs::remove_file(output_part_path);
            return Ok(());
        }

        fallback_res.map_err(|msg| EngineError::InvalidState(format!("yt-dlp fallback failed: {msg}")))?;

        let disk_size = std::fs::metadata(output_part_path)
            .map(|m| m.len())
            .unwrap_or(0);
        if disk_size == 0 {
            return Err(EngineError::InvalidState(format!(
                "yt-dlp fallback completed without producing output at '{output_part_path}'"
            )));
        }

        let final_size = disk_size.max(initial_total.min(disk_size));
        state.estimated_total_bytes.store(final_size, Ordering::Relaxed);
        state.sync_downloaded_bytes(final_size);
        {
            let mut task = state.task.write();
            task.total_bytes = final_size;
            task.downloaded_bytes = final_size;
            task.speed_bps = 0;
            task.eta_seconds = None;
            task.duration_secs = state.current_duration_secs();
            task.status = DownloadStatus::Completed;
            task.completed_at_epoch = Some(now_epoch_secs());
            task.error_message = None;
            if let Some(first_file) = task.files.first_mut() {
                first_file.size_bytes = final_size;
                first_file.downloaded_bytes = final_size;
            }
            let _ = self.storage.update_existing_task(&task);
        }
        crate::bump_state_version();
        info!(
            "Task {} completed via automatic yt-dlp fallback ({} bytes, path='{}')",
            task_id, final_size, output_part_path
        );
        Ok(())
    }

    async fn try_refresh_gvs_url_in_place(
        &self,
        state: &Arc<TaskState>,
        active_url: &mut String,
        active_headers: &mut HashMap<String, String>,
        cancel_rx: &watch::Receiver<bool>,
    ) -> GvsInPlaceRefreshOutcome {
        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            return GvsInPlaceRefreshOutcome::Cancelled;
        }
        let vid_opt = state.source_video_id.read().clone();
        let webpage_opt = state.yt_webpage_url.read().clone();
        let fid_opt = state.yt_format_id.read().clone();
        let is_audio = state.is_audio_track.load(Ordering::Acquire)
            || is_youtube_audio_stream_url(active_url);
        let hint_url = active_url.clone();
        let mut cancel_watch = cancel_rx.clone();

        {
            let mut task = state.task.write();
            task.status = DownloadStatus::Downloading;
            task.speed_bps = 0;
            let _ = self.storage.update_existing_task(&task);
        }
        crate::bump_state_version();

        let resolve_res = tokio::select! {
            changed = cancel_watch.changed() => {
                let _ = changed;
                return GvsInPlaceRefreshOutcome::Cancelled;
            }
            res = self.media_fetcher.await_resolved_youtube_format(
                vid_opt.as_deref(),
                webpage_opt.as_deref(),
                fid_opt.as_deref(),
                is_audio,
                &hint_url,
            ) => res,
        };

        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            return GvsInPlaceRefreshOutcome::Cancelled;
        }

        let resolved = match resolve_res {
            Ok(fmt) => fmt,
            Err(err) => {
                warn!(
                    "Task {} in-place pinned yt-dlp URL refresh failed ({}); escalating to yt-dlp track fallback",
                    state.task.read().id,
                    err
                );
                return GvsInPlaceRefreshOutcome::UseYtDlpTrackFallback;
            }
        };

        let resolved_url_raw = if is_audio {
            resolved
                .audio_url
                .clone()
                .or_else(|| resolved.paired_audio_url.clone())
                .unwrap_or_else(|| resolved.url.clone())
        } else {
            resolved.url.clone()
        };

        let task_protocol = state.task.read().protocol;
        let is_hls_now = resolved.is_hls
            || is_hls_or_dash_protocol(&resolved.protocol)
            || is_sabr_or_youtube_hls_url(&resolved_url_raw, task_protocol);
        let next_url = if is_googlevideo_url(&resolved_url_raw) {
            strip_gvs_transient_params(&resolved_url_raw)
        } else {
            resolved_url_raw
        };

        let refreshed_from_innertube = self
            .media_fetcher
            .is_innertube_stream_url(vid_opt.as_deref(), &next_url);
        state
            .yt_refreshed_from_ytdlp
            .store(!refreshed_from_innertube, Ordering::Release);
        state.yt_is_hls_or_dash.store(is_hls_now, Ordering::Release);

        let next_fid = if is_audio {
            resolved
                .audio_format_id
                .clone()
                .or_else(|| extract_gvs_itag(&next_url).map(|i| i.to_string()))
        } else {
            resolved
                .video_format_id
                .clone()
                .or_else(|| extract_gvs_itag(&next_url).map(|i| i.to_string()))
        };
        if let Some(ref fid) = next_fid {
            *state.yt_format_id.write() = Some(fid.clone());
        }

        if is_hls_now || !is_googlevideo_url(&next_url) {
            return GvsInPlaceRefreshOutcome::UseYtDlpTrackFallback;
        }

        let next_headers = merge_resolved_stream_headers(
            &next_url,
            active_headers,
            &resolved.required_headers,
            &resolved.http_headers_json,
        );
        let resolved_bytes = parse_gvs_clen(&next_url).unwrap_or(0).max(if is_audio {
            resolved.content_length_bytes.max(resolved.total_bytes)
        } else {
            resolved.content_length_bytes
        });

        *active_url = next_url.clone();
        *active_headers = next_headers.clone();

        {
            let mut task = state.task.write();
            task.url = next_url.clone();
            task.custom_headers = next_headers;
            task.supports_range = true;
            let user_conns = self.settings.read().default_connections.clamp(1, MAX_CONNECTIONS);
            let target_budget = if task.max_connections > 1 {
                task.max_connections.min(user_conns)
            } else {
                user_conns
            };
            task.max_connections = if is_youtube_audio_stream_url(&next_url) {
                gvs_audio_connection_cap(&next_url, resolved_bytes, target_budget)
            } else {
                target_budget.clamp(1, YT_VIDEO_PARALLEL_CONNS)
            };
            if resolved_bytes > 0 {
                task.total_bytes = resolved_bytes;
                if let Some(f0) = task.files.first_mut() {
                    f0.size_bytes = resolved_bytes;
                }
                state
                    .estimated_total_bytes
                    .store(resolved_bytes, Ordering::Relaxed);
            }
            let _ = self.storage.update_existing_task(&task);
        }
        crate::bump_state_version();
        GvsInPlaceRefreshOutcome::Refreshed {
            total_bytes: resolved_bytes,
        }
    }

    #[allow(clippy::too_many_arguments)]
    async fn run_gvs_403_fallback_ladder(
        &self,
        state: &Arc<TaskState>,
        file: &Arc<NativeFileHandle>,
        integrity: &Arc<IntegrityEngine>,
        active_url: &mut String,
        active_headers: &mut HashMap<String, String>,
        initial_total_bytes: u64,
        _skip_initial_plain_get: bool,
        settings: &AppSettings,
        cancel_rx: &watch::Receiver<bool>,
    ) -> Result<GvsFallbackOutcome, EngineError> {
        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            return Ok(GvsFallbackOutcome::Cancelled);
        }

        let task_id = state.task.read().id.clone();
        let mut current_total = initial_total_bytes;
        let mut contiguous_resume_offset = std::fs::metadata(file.path())
            .map(|m| m.len())
            .unwrap_or(0);
        if current_total > 0 {
            contiguous_resume_offset = contiguous_resume_offset.min(current_total);
        }
        let mut restart_from_zero = false;

        loop {
            match self
                .run_gvs_ranged_with_parallel(
                    state,
                    file,
                    integrity,
                    active_url,
                    active_headers,
                    current_total,
                    &mut contiguous_resume_offset,
                    settings,
                    cancel_rx,
                    restart_from_zero,
                )
                .await?
            {
                GvsAttemptOutcome::Done => return Ok(GvsFallbackOutcome::Completed),
                GvsAttemptOutcome::Cancelled => return Ok(GvsFallbackOutcome::Cancelled),
                GvsAttemptOutcome::Forbidden403 => {}
            }
            restart_from_zero = false;

            if self.is_task_cancelled_or_terminal(state, cancel_rx) {
                return Ok(GvsFallbackOutcome::Cancelled);
            }

            let can_use_ytdlp = state.yt_webpage_url.read().is_some()
                || state.source_video_id.read().is_some();

            // Level 1.5: If the current URL came from InnerTube or browser `playerResponse` (not
            // yet resolved by `yt-dlp` + QuickJS), evict any failing InnerTube entry and refresh
            // the signed URL in-place with top-priority pinning, then resume parallel GVS download.
            if can_use_ytdlp && !state.yt_refreshed_from_ytdlp.load(Ordering::Acquire) {
                warn!(
                    "Task {} GVS URL hit HTTP 403/410 at offset={}/{}; refreshing signed URL in-place (InnerTube -> yt-dlp fallback)",
                    task_id, contiguous_resume_offset, current_total
                );
                match self
                    .try_refresh_gvs_url_in_place(state, active_url, active_headers, cancel_rx)
                    .await
                {
                    GvsInPlaceRefreshOutcome::Cancelled => return Ok(GvsFallbackOutcome::Cancelled),
                    GvsInPlaceRefreshOutcome::UseYtDlpTrackFallback => {
                        return Ok(GvsFallbackOutcome::FallbackToYtDlp);
                    }
                    GvsInPlaceRefreshOutcome::Refreshed { total_bytes: new_total } => {
                        if new_total > 0 && current_total > 0 && new_total != current_total {
                            restart_from_zero = true;
                            contiguous_resume_offset = 0;
                        } else if contiguous_resume_offset == 0 {
                            restart_from_zero = true;
                        }
                        if new_total > 0 {
                            current_total = new_total;
                        }
                        info!(
                            "Task {} in-place GVS refresh succeeded (total={}); resuming parallel HTTP/1.1 GVS download",
                            task_id, current_total
                        );
                        continue;
                    }
                }
            }

            // Level 2: Automatic bulletproof embedded `yt-dlp` fallback (handles SABR, n-sig/PO-token
            // challenges via QuickJS `libqjs.so`, and persistent HTTP 403/410 seamlessly).
            if can_use_ytdlp {
                warn!(
                    "Task {} direct Rust YouTube download hit HTTP 403/410 at offset={}/{}; handing off seamlessly to embedded yt-dlp fallback",
                    task_id, contiguous_resume_offset, current_total
                );
                return Ok(GvsFallbackOutcome::FallbackToYtDlp);
            }

            return Err(EngineError::InvalidState(
                "YouTube GVS HTTP 403/410: direct stream rejected and no webpage URL available for yt-dlp fallback"
                    .into(),
            ));
        }
    }

    /// Dispatches YouTube `googlevideo.com` downloads strictly via explicit `&range={start}-{end}&rn={rn}&rbuf=0`
    /// chunks:
    /// - Video streams (`total_bytes >= 16 MiB`): runs **3 parallel HTTP/2 workers** pulling 8 MiB
    ///   slices with independent incrementing `rn`; if ANY parallel slice hits HTTP 403/410,
    ///   instantly downgrades to `conns = 1` sequential 8 MiB `&range=` over ONLY the remaining
    ///   missing chunks (zero bytes lost).
    /// - Audio streams (`audio/*`, 2 MiB) and small video streams: runs `conns = 1` sequential ranged loop.
    #[allow(clippy::too_many_arguments)]
    async fn run_gvs_ranged_with_parallel(
        &self,
        state: &Arc<TaskState>,
        file: &Arc<NativeFileHandle>,
        integrity: &Arc<IntegrityEngine>,
        active_url: &str,
        active_headers: &HashMap<String, String>,
        total_bytes: u64,
        contiguous_offset: &mut u64,
        settings: &AppSettings,
        cancel_rx: &watch::Receiver<bool>,
        restart_from_zero: bool,
    ) -> Result<GvsAttemptOutcome, EngineError> {
        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            return Ok(GvsAttemptOutcome::Cancelled);
        }
        if total_bytes == 0 {
            return Ok(GvsAttemptOutcome::Forbidden403);
        }

        if restart_from_zero {
            truncate_staging_file(file.path());
            *contiguous_offset = 0;
            state.sync_downloaded_bytes(0);
        }

        let cur_max_conns = state.task.read().max_connections;
        if is_parallel_youtube_gvs_eligible(active_url, total_bytes, cur_max_conns) {
            match self
                .run_gvs_parallel_ranged(
                    state,
                    file,
                    integrity,
                    active_url,
                    active_headers,
                    total_bytes,
                    contiguous_offset,
                    settings,
                    cancel_rx,
                )
                .await?
            {
                ParallelGvsOutcome::Done => return Ok(GvsAttemptOutcome::Done),
                ParallelGvsOutcome::Cancelled => return Ok(GvsAttemptOutcome::Cancelled),
                ParallelGvsOutcome::FallbackToYtDlp => return Ok(GvsAttemptOutcome::Forbidden403),
                ParallelGvsOutcome::DowngradeToSequential(completed_chunks, parallel_chunk_size) => {
                    let done_cnt = completed_chunks.iter().filter(|&&b| b).count();
                    warn!(
                        "Task {} YouTube parallel GVS hit HTTP 403; gracefully downgrading to conns=1 sequential {} KiB ranged loop ({}/{} chunks preserved, zero bytes lost)",
                        state.task.read().id,
                        parallel_chunk_size / 1024,
                        done_cnt,
                        completed_chunks.len()
                    );
                    return self
                        .run_gvs_level1_sequential_ranged(
                            state,
                            file,
                            integrity,
                            active_url,
                            active_headers,
                            total_bytes,
                            contiguous_offset,
                            settings,
                            cancel_rx,
                            Some((&completed_chunks, parallel_chunk_size)),
                        )
                        .await;
                }
            }
        }

        self.run_gvs_level1_sequential_ranged(
            state,
            file,
            integrity,
            active_url,
            active_headers,
            total_bytes,
            contiguous_offset,
            settings,
            cancel_rx,
            None,
        )
        .await
    }

    #[allow(clippy::too_many_arguments)]
    async fn run_gvs_parallel_ranged(
        &self,
        state: &Arc<TaskState>,
        file: &Arc<NativeFileHandle>,
        integrity: &Arc<IntegrityEngine>,
        active_url: &str,
        active_headers: &HashMap<String, String>,
        total_bytes: u64,
        contiguous_offset: &mut u64,
        settings: &AppSettings,
        cancel_rx: &watch::Receiver<bool>,
    ) -> Result<ParallelGvsOutcome, EngineError> {
        let is_audio_stream = is_youtube_audio_stream_url(active_url);
        let task_conns = state.task.read().max_connections;
        let max_allowed: usize = if is_audio_stream {
            compute_yt_audio_conns_for_size_capped(total_bytes, task_conns).clamp(1, 12) as usize
        } else {
            task_conns.clamp(1, 16) as usize
        };
        let chunk_size = if is_audio_stream {
            compute_yt_audio_chunk_bytes(total_bytes)
        } else {
            compute_yt_video_chunk_bytes(total_bytes, max_allowed as u8)
        };
        let num_chunks = total_bytes.div_ceil(chunk_size) as usize;
        if num_chunks == 0 {
            return Ok(ParallelGvsOutcome::Done);
        }

        let precompleted_count = ((*contiguous_offset).min(total_bytes) / chunk_size) as usize;
        if precompleted_count >= num_chunks {
            *contiguous_offset = total_bytes;
            state.sync_downloaded_bytes(total_bytes);
            return Ok(ParallelGvsOutcome::Done);
        }

        let initial_completed_bytes = (precompleted_count as u64)
            .saturating_mul(chunk_size)
            .min(total_bytes);
        let mut completed_init = vec![false; num_chunks];
        for flag in completed_init.iter_mut().take(precompleted_count) {
            *flag = true;
        }

        let remaining_chunks = num_chunks.saturating_sub(precompleted_count);
        let worker_count = remaining_chunks.min(max_allowed).max(1);
        let worker_slots: Vec<Arc<WorkerSlot>> = (0..worker_count)
            .map(|idx| {
                let s = Arc::new(WorkerSlot::new(idx as u8, 0, total_bytes - 1));
                s.reset_crc32c_tracking(false);
                s
            })
            .collect();

        state.sync_downloaded_bytes(initial_completed_bytes);
        *state.slots.write() = worker_slots.clone();
        {
            let mut task = state.task.write();
            task.max_connections = worker_count as u8;
            task.supports_range = true;
            task.downloaded_bytes = initial_completed_bytes;
            if let Some(first_file) = task.files.first_mut() {
                first_file.downloaded_bytes = initial_completed_bytes;
            }
            let _ = self.storage.update_existing_task(&task);
        }
        crate::bump_state_version();

        info!(
            "Task {} starting YouTube parallel HTTP/1.1 ranged download (conns={}, chunks={}/{}, chunk={}KiB, stagger={}ms, total={})",
            state.task.read().id,
            worker_count,
            precompleted_count,
            num_chunks,
            chunk_size / 1024,
            YT_VIDEO_WORKER_STAGGER_MS,
            total_bytes
        );

        let base_url = strip_gvs_transient_params(active_url);
        let use_tor = is_onion_url(&base_url) || state.pinned_use_tor.load(Ordering::Acquire);
        let (h1_client, h2_client) = if use_tor {
            (
                self.network.multisocket_http1_client(&base_url)?,
                self.network.client_for_url(&base_url)?,
            )
        } else {
            (
                self.network.direct_multisocket_http1_client(),
                self.network.clearnet_client(),
            )
        };
        let shared_next_chunk = Arc::new(std::sync::atomic::AtomicUsize::new(precompleted_count));
        let shared_rn = Arc::new(AtomicU32::new(0));
        let completed_chunks = Arc::new(Mutex::new(completed_init));
        let hit_403 = Arc::new(AtomicBool::new(false));
        let hit_410 = Arc::new(AtomicBool::new(false));
        let hit_429 = Arc::new(AtomicBool::new(false));

        let (phase_cancel_tx, phase_cancel_rx) = watch::channel(*cancel_rx.borrow());
        let forward_tx = phase_cancel_tx.clone();
        let mut user_cancel_fwd = cancel_rx.clone();
        let cancel_bridge = tokio::spawn(async move {
            loop {
                if *user_cancel_fwd.borrow() {
                    let _ = forward_tx.send(true);
                    break;
                }
                if user_cancel_fwd.changed().await.is_err() {
                    break;
                }
            }
        });

        let mut handles = Vec::with_capacity(worker_count);
        for (worker_idx, slot) in worker_slots.iter().enumerate() {
            let mut w_client = h1_client.clone();
            let w_h2_client = h2_client.clone();
            let w_base_url = base_url.clone();
            let w_headers =
                self.build_effective_headers(&base_url, settings, active_headers, None);
            let w_file = Arc::clone(file);
            let w_integrity = Arc::clone(integrity);
            let w_state = Arc::clone(state);
            let w_slot = Arc::clone(slot);
            let w_next_chunk = Arc::clone(&shared_next_chunk);
            let w_rn = Arc::clone(&shared_rn);
            let w_completed = Arc::clone(&completed_chunks);
            let w_hit_403 = Arc::clone(&hit_403);
            let w_hit_410 = Arc::clone(&hit_410);
            let w_hit_429 = Arc::clone(&hit_429);
            let w_phase_tx = phase_cancel_tx.clone();
            let mut w_cancel = phase_cancel_rx.clone();
            let mut w_net_rx = self.network.subscribe_network_changes();
            let stagger_ms = (worker_idx as u64).saturating_mul(YT_VIDEO_WORKER_STAGGER_MS);

            handles.push(tokio::spawn(async move {
                if stagger_ms > 0 {
                    tokio::select! {
                        _ = w_cancel.changed() => {
                            w_slot.set_status(SegmentStatus::Idle);
                            return Ok::<(), EngineError>(());
                        }
                        _ = tokio::time::sleep(Duration::from_millis(stagger_ms)) => {}
                    }
                }
                let mut write_buf: Vec<u8> = Vec::with_capacity(WRITE_COALESCE_BYTES);
                loop {
                    if *w_cancel.borrow() || w_state.cancelled.load(Ordering::Acquire) {
                        w_slot.set_status(SegmentStatus::Idle);
                        return Ok::<(), EngineError>(());
                    }
                    let chunk_idx = w_next_chunk.fetch_add(1, Ordering::AcqRel);
                    if chunk_idx >= num_chunks {
                        w_slot.pending_bytes.store(0, Ordering::Release);
                        w_slot.speed_bps.store(0, Ordering::Release);
                        w_slot.set_status(SegmentStatus::Completed);
                        crate::bump_state_version();
                        return Ok(());
                    }

                    let chunk_start = (chunk_idx as u64).saturating_mul(chunk_size);
                    let chunk_end = (total_bytes - 1)
                        .min(chunk_start.saturating_add(chunk_size).saturating_sub(1));
                    let chunk_len = chunk_end.saturating_sub(chunk_start).saturating_add(1);

                    w_slot.start_byte.store(chunk_start, Ordering::Release);
                    w_slot.end_byte.store(chunk_end, Ordering::Release);
                    w_slot.cursor_byte.store(chunk_start, Ordering::Release);
                    w_slot.downloaded_bytes.store(0, Ordering::Release);
                    w_slot.pending_bytes.store(0, Ordering::Release);
                    w_slot.set_status(SegmentStatus::Connecting);

                    let mut offset = chunk_start;
                    let mut retries: u32 = 0;
                    let mut tried_h2_fallback = false;

                    while offset <= chunk_end {
                        if *w_cancel.borrow() || w_state.cancelled.load(Ordering::Acquire) {
                            w_slot.set_status(SegmentStatus::Idle);
                            return Ok(());
                        }
                        let rn = w_rn.fetch_add(1, Ordering::AcqRel).saturating_add(1);
                        let req_url = set_gvs_range_rn_query(&w_base_url, offset, chunk_end, rn);
                        match w_client.get(&req_url).headers(w_headers.clone()).send().await {
                            Ok(resp) => {
                                let code = resp.status();
                                if (code.as_u16() == 426 || code.as_u16() == 505)
                                    && !tried_h2_fallback
                                {
                                    tried_h2_fallback = true;
                                    w_client = w_h2_client.clone();
                                    continue;
                                }
                                if code == StatusCode::FORBIDDEN
                                    || code == StatusCode::GONE
                                    || code == StatusCode::TOO_MANY_REQUESTS
                                {
                                    warn!(
                                        "YouTube parallel worker {} hit HTTP {} on chunk #{} [&range={}-{}&rn={}]",
                                        w_slot.connection_index, code.as_u16(), chunk_idx, offset, chunk_end, rn
                                    );
                                    if code == StatusCode::GONE {
                                        w_hit_410.store(true, Ordering::Release);
                                    } else if code == StatusCode::TOO_MANY_REQUESTS {
                                        w_hit_429.store(true, Ordering::Release);
                                    }
                                    w_hit_403.store(true, Ordering::Release);
                                    let _ = w_phase_tx.send(true);
                                    w_slot.set_status(SegmentStatus::Retrying);
                                    return Ok(());
                                }
                                if code.is_success() {
                                    let prev_off = offset;
                                    let mut stream = resp.bytes_stream();
                                    write_buf.clear();
                                    w_slot.pending_bytes.store(0, Ordering::Release);
                                    let mut marked_active = false;
                                    let mut stream_err: Option<EngineError> = None;

                                    loop {
                                        if *w_cancel.borrow()
                                            || w_state.cancelled.load(Ordering::Acquire)
                                        {
                                            w_slot.pending_bytes.store(0, Ordering::Release);
                                            w_slot.speed_bps.store(0, Ordering::Release);
                                            w_slot.set_status(SegmentStatus::Idle);
                                            return Ok(());
                                        }
                                        let next_item = tokio::select! {
                                            biased;
                                            _ = w_cancel.changed() => {
                                                w_slot.pending_bytes.store(0, Ordering::Release);
                                                w_slot.speed_bps.store(0, Ordering::Release);
                                                w_slot.set_status(SegmentStatus::Idle);
                                                return Ok(());
                                            }
                                            item = tokio::time::timeout(Duration::from_secs(20), stream.next()) => item,
                                        };
                                        match next_item {
                                            Ok(Some(Ok(bytes))) => {
                                                if bytes.is_empty() {
                                                    continue;
                                                }
                                                let remain_in_chunk = (chunk_end + 1)
                                                    .saturating_sub(offset)
                                                    .saturating_sub(write_buf.len() as u64);
                                                if remain_in_chunk == 0 {
                                                    break;
                                                }
                                                if !marked_active {
                                                    marked_active = true;
                                                    w_slot.set_status(SegmentStatus::Active);
                                                    crate::bump_state_version();
                                                }
                                                let take =
                                                    (bytes.len() as u64).min(remain_in_chunk) as usize;
                                                write_buf.extend_from_slice(&bytes[..take]);
                                                w_slot
                                                    .pending_bytes
                                                    .fetch_add(take as u64, Ordering::Relaxed);
                                                w_state.add_live_packet_bytes(
                                                    &w_slot,
                                                    take as u64,
                                                    total_bytes,
                                                );
                                                if write_buf.len() >= WRITE_COALESCE_BYTES {
                                                    let wlen = write_buf.len() as u64;
                                                    w_file.pwrite_all(offset, &write_buf)?;
                                                    let written_off = offset;
                                                    offset = offset.saturating_add(wlen);
                                                    w_slot.cursor_byte.store(offset, Ordering::Release);
                                                    w_slot.downloaded_bytes.store(
                                                        offset.saturating_sub(chunk_start).min(chunk_len),
                                                        Ordering::Release,
                                                    );
                                                    w_slot.pending_bytes.store(0, Ordering::Release);
                                                    w_slot
                                                        .cumulative_written_bytes
                                                        .fetch_add(wlen, Ordering::Relaxed);
                                                    let _ = w_state.total_downloaded.try_update(
                                                        Ordering::Release,
                                                        Ordering::Relaxed,
                                                        |cur| Some(cur.saturating_add(wlen).min(total_bytes)),
                                                    );
                                                    crate::bump_state_version();
                                                    let _ = w_integrity.on_bytes_written(
                                                        &w_file,
                                                        written_off,
                                                        wlen,
                                                        &w_base_url,
                                                    );
                                                    write_buf.clear();
                                                }
                                                if offset.saturating_add(write_buf.len() as u64)
                                                    > chunk_end
                                                {
                                                    break;
                                                }
                                            }
                                            Ok(Some(Err(err))) => {
                                                stream_err = Some(EngineError::Http(err));
                                                break;
                                            }
                                            Ok(None) => break,
                                            Err(_) => {
                                                stream_err = Some(EngineError::InvalidState(
                                                    "YouTube parallel chunk stalled (>20s)".into(),
                                                ));
                                                break;
                                            }
                                        }
                                    }

                                    if !write_buf.is_empty() {
                                        let remain_in_chunk =
                                            (chunk_end + 1).saturating_sub(offset);
                                        let allowed =
                                            (write_buf.len() as u64).min(remain_in_chunk) as usize;
                                        if allowed > 0 {
                                            w_file.pwrite_all(offset, &write_buf[..allowed])?;
                                            let written_off = offset;
                                            let wlen = allowed as u64;
                                            offset = offset.saturating_add(wlen);
                                            w_slot.cursor_byte.store(offset, Ordering::Release);
                                            w_slot.downloaded_bytes.store(
                                                offset.saturating_sub(chunk_start).min(chunk_len),
                                                Ordering::Release,
                                            );
                                            w_slot
                                                .cumulative_written_bytes
                                                .fetch_add(wlen, Ordering::Relaxed);
                                            let _ = w_state.total_downloaded.try_update(
                                                Ordering::Release,
                                                Ordering::Relaxed,
                                                |cur| Some(cur.saturating_add(wlen).min(total_bytes)),
                                            );
                                            crate::bump_state_version();
                                            let _ = w_integrity.on_bytes_written(
                                                &w_file,
                                                written_off,
                                                wlen,
                                                &w_base_url,
                                            );
                                        }
                                        write_buf.clear();
                                        w_slot.pending_bytes.store(0, Ordering::Release);
                                    }

                                    if let Some(err) = stream_err {
                                        if offset > prev_off {
                                            retries = 1;
                                        } else {
                                            retries += 1;
                                        }
                                        w_slot.retry_count.fetch_add(1, Ordering::AcqRel);
                                        w_slot.set_status(SegmentStatus::Retrying);
                                        if retries > 6 {
                                            return Err(err);
                                        }
                                        let backoff = (150u64 << retries.min(4)).min(3_000);
                                        tokio::select! {
                                            _ = w_cancel.changed() => return Ok(()),
                                            _ = w_net_rx.changed() => {}
                                            _ = tokio::time::sleep(Duration::from_millis(backoff)) => {}
                                        }
                                        continue;
                                    }

                                    if offset == prev_off {
                                        w_hit_403.store(true, Ordering::Release);
                                        let _ = w_phase_tx.send(true);
                                        return Ok(());
                                    }
                                    retries = 0;
                                } else if code.is_server_error()
                                    || code == StatusCode::TOO_MANY_REQUESTS
                                    || code == StatusCode::REQUEST_TIMEOUT
                                {
                                    retries += 1;
                                    w_slot.retry_count.fetch_add(1, Ordering::AcqRel);
                                    w_slot.set_status(SegmentStatus::Retrying);
                                    if retries > 6 {
                                        return Err(EngineError::InvalidState(format!(
                                            "YouTube parallel chunk transient HTTP {}",
                                            code.as_u16()
                                        )));
                                    }
                                    let backoff = (150u64 << retries.min(4)).min(3_000);
                                    tokio::select! {
                                        _ = w_cancel.changed() => return Ok(()),
                                        _ = w_net_rx.changed() => {}
                                        _ = tokio::time::sleep(Duration::from_millis(backoff)) => {}
                                    }
                                } else {
                                    w_hit_403.store(true, Ordering::Release);
                                    let _ = w_phase_tx.send(true);
                                    return Ok(());
                                }
                            }
                            Err(err) => {
                                retries += 1;
                                w_slot.retry_count.fetch_add(1, Ordering::AcqRel);
                                w_slot.set_status(SegmentStatus::Retrying);
                                if retries == 1 && !tried_h2_fallback {
                                    tried_h2_fallback = true;
                                    w_client = w_h2_client.clone();
                                }
                                if retries > 6 {
                                    return Err(EngineError::Http(err));
                                }
                                let backoff = (150u64 << retries.min(4)).min(3_000);
                                tokio::select! {
                                    _ = w_cancel.changed() => return Ok(()),
                                    _ = w_net_rx.changed() => {}
                                    _ = tokio::time::sleep(Duration::from_millis(backoff)) => {}
                                }
                            }
                        }
                    }

                    // Mark this entire 8 MiB chunk durably written on disk
                    w_completed.lock()[chunk_idx] = true;
                }
            }));
        }

        let mut worker_err: Option<EngineError> = None;
        for h in handles {
            match h.await {
                Ok(Ok(())) => {}
                Ok(Err(e)) => {
                    if worker_err.is_none() {
                        worker_err = Some(e);
                    }
                }
                Err(je) => {
                    if worker_err.is_none() {
                        worker_err = Some(EngineError::InvalidState(je.to_string()));
                    }
                }
            }
        }
        cancel_bridge.abort();

        let completed_snapshot = completed_chunks.lock().clone();
        // Advance authoritative contiguous completed prefix
        let mut contig_chunks = 0usize;
        while contig_chunks < num_chunks && completed_snapshot[contig_chunks] {
            contig_chunks += 1;
        }
        *contiguous_offset = (contig_chunks as u64)
            .saturating_mul(chunk_size)
            .min(total_bytes);

        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            // Truncate any trailing out-of-order chunks above the verified contiguous prefix
            // so a future resume never skips sparse holes between chunks.
            if contig_chunks < num_chunks {
                let _ = std::fs::OpenOptions::new()
                    .write(true)
                    .open(file.path())
                    .and_then(|f| f.set_len(*contiguous_offset));
                state.sync_downloaded_bytes(*contiguous_offset);
            }
            return Ok(ParallelGvsOutcome::Cancelled);
        }

        if hit_410.load(Ordering::Acquire) {
            return Ok(ParallelGvsOutcome::FallbackToYtDlp);
        }

        if hit_429.load(Ordering::Acquire) {
            self.note_gvs_rate_limited();
            return Ok(ParallelGvsOutcome::DowngradeToSequential(
                completed_snapshot,
                chunk_size,
            ));
        }

        if hit_403.load(Ordering::Acquire) {
            let any_chunk_done = completed_snapshot.iter().any(|&b| b);
            if !any_chunk_done && !state.yt_refreshed_from_ytdlp.load(Ordering::Acquire) {
                return Ok(ParallelGvsOutcome::FallbackToYtDlp);
            }
            return Ok(ParallelGvsOutcome::DowngradeToSequential(
                completed_snapshot,
                chunk_size,
            ));
        }

        if let Some(err) = worker_err {
            return Err(err);
        }

        if contig_chunks >= num_chunks {
            *contiguous_offset = total_bytes;
            state.sync_downloaded_bytes(total_bytes);
            return Ok(ParallelGvsOutcome::Done);
        }

        Ok(ParallelGvsOutcome::DowngradeToSequential(
            completed_snapshot,
            chunk_size,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    async fn run_gvs_level1_sequential_ranged(
        &self,
        state: &Arc<TaskState>,
        file: &Arc<NativeFileHandle>,
        integrity: &Arc<IntegrityEngine>,
        active_url: &str,
        active_headers: &HashMap<String, String>,
        total_bytes: u64,
        contiguous_offset: &mut u64,
        settings: &AppSettings,
        cancel_rx: &watch::Receiver<bool>,
        precompleted_chunks: Option<(&[bool], u64)>,
    ) -> Result<GvsAttemptOutcome, EngineError> {
        if self.is_task_cancelled_or_terminal(state, cancel_rx) {
            return Ok(GvsAttemptOutcome::Cancelled);
        }
        if total_bytes == 0 {
            return Ok(GvsAttemptOutcome::Forbidden403);
        }

        let base_url = strip_gvs_transient_params(active_url);
        let is_audio_stream = is_youtube_audio_stream_url(&base_url);
        let url_has_spc = base_url.contains("spc=");
        let chunk_size = if let Some((_, prev_chunk_size)) = precompleted_chunks {
            prev_chunk_size.max(YT_AUDIO_SPC_FALLBACK_CHUNK_BYTES)
        } else if is_audio_stream {
            if url_has_spc {
                YT_AUDIO_SPC_FALLBACK_CHUNK_BYTES
            } else {
                YT_AUDIO_CHUNK_BYTES
            }
        } else {
            let conns = state
                .task
                .read()
                .max_connections
                .clamp(1, YT_VIDEO_PARALLEL_CONNS);
            compute_yt_video_chunk_bytes(total_bytes, conns)
        };
        let mut active_sub_chunk_bytes = chunk_size;

        let num_chunks = total_bytes.div_ceil(chunk_size) as usize;
        let mut completed_map: Vec<bool> = match precompleted_chunks {
            Some((existing, _)) if existing.len() == num_chunks => existing.to_vec(),
            _ => {
                let mut m = vec![false; num_chunks];
                let full_done = ((*contiguous_offset).min(total_bytes) / chunk_size) as usize;
                for flag in m.iter_mut().take(full_done.min(num_chunks)) {
                    *flag = true;
                }
                m
            }
        };

        let compute_done_bytes = |map: &[bool]| -> u64 {
            let mut sum = 0u64;
            for (idx, &done) in map.iter().enumerate() {
                if done {
                    let s = (idx as u64).saturating_mul(chunk_size);
                    let e = (total_bytes - 1).min(s.saturating_add(chunk_size).saturating_sub(1));
                    sum = sum.saturating_add(e.saturating_sub(s).saturating_add(1));
                }
            }
            sum.min(total_bytes)
        };

        let mut total_done_bytes = if precompleted_chunks.is_some() {
            compute_done_bytes(&completed_map)
        } else {
            (*contiguous_offset).min(total_bytes)
        };

        if total_done_bytes >= total_bytes && completed_map.iter().all(|&b| b) {
            *contiguous_offset = total_bytes;
            state.sync_downloaded_bytes(total_bytes);
            return Ok(GvsAttemptOutcome::Done);
        }

        let single_slot = Arc::new(WorkerSlot::new(0, 0, total_bytes - 1));
        single_slot
            .cursor_byte
            .store(total_done_bytes, Ordering::Release);
        single_slot
            .downloaded_bytes
            .store(total_done_bytes, Ordering::Release);
        single_slot
            .cumulative_written_bytes
            .store(total_done_bytes, Ordering::Release);
        single_slot
            .live_received_bytes
            .store(total_done_bytes, Ordering::Release);
        single_slot
            .last_sample_bytes
            .store(total_done_bytes, Ordering::Release);
        single_slot.speed_estimator.lock().reset(total_done_bytes);
        single_slot.reset_crc32c_tracking(false);
        state.sync_downloaded_bytes(total_done_bytes);
        *state.slots.write() = vec![Arc::clone(&single_slot)];
        {
            let mut task = state.task.write();
            task.max_connections = 1;
            task.downloaded_bytes = total_done_bytes;
            if let Some(first_file) = task.files.first_mut() {
                first_file.downloaded_bytes = total_done_bytes;
            }
            let _ = self.storage.update_existing_task(&task);
        }
        crate::bump_state_version();

        let use_tor = is_onion_url(&base_url) || state.pinned_use_tor.load(Ordering::Acquire);
        let (mut client, h2_client) = if use_tor {
            (
                self.network.multisocket_http1_client(&base_url)?,
                self.network.client_for_url(&base_url)?,
            )
        } else {
            (
                self.network.direct_multisocket_http1_client(),
                self.network.clearnet_client(),
            )
        };
        let mut tried_h2_fallback = false;
        let mut write_buf: Vec<u8> = Vec::with_capacity(WRITE_COALESCE_BYTES);
        let mut local_cancel = cancel_rx.clone();
        let mut net_rx = self.network.subscribe_network_changes();
        let mut req_num: u32 = 0;
        let mut consecutive_stream_errs: u32 = 0;

        for chunk_idx in 0..num_chunks {
            if completed_map[chunk_idx] {
                continue;
            }
            let chunk_start = (chunk_idx as u64).saturating_mul(chunk_size);
            let chunk_end = (total_bytes - 1)
                .min(chunk_start.saturating_add(chunk_size).saturating_sub(1));
            // Resume mid-chunk cleanly if sequential offset already wrote part of this first missing chunk
            let mut offset = if precompleted_chunks.is_none()
                && *contiguous_offset > chunk_start
                && *contiguous_offset <= chunk_end
            {
                *contiguous_offset
            } else {
                chunk_start
            };

            while offset <= chunk_end {
                if self.is_task_cancelled_or_terminal(state, &local_cancel) {
                    single_slot.set_status(SegmentStatus::Idle);
                    return Ok(GvsAttemptOutcome::Cancelled);
                }
                let req_end = chunk_end.min(offset.saturating_add(active_sub_chunk_bytes).saturating_sub(1));
                single_slot.cursor_byte.store(offset, Ordering::Release);
                single_slot.end_byte.store(req_end, Ordering::Release);
                single_slot.set_status(SegmentStatus::Connecting);

                req_num = req_num.saturating_add(1);
                let req_url = set_gvs_range_rn_query(&base_url, offset, req_end, req_num);
                let headers =
                    self.build_effective_headers(&req_url, settings, active_headers, None);

                let mut attempt: u32 = 0;
                loop {
                    if self.is_task_cancelled_or_terminal(state, &local_cancel) {
                        single_slot.set_status(SegmentStatus::Idle);
                        return Ok(GvsAttemptOutcome::Cancelled);
                    }
                    match client.get(&req_url).headers(headers.clone()).send().await {
                        Ok(resp) => {
                            let code = resp.status();
                            if (code.as_u16() == 426 || code.as_u16() == 505)
                                && !tried_h2_fallback
                            {
                                tried_h2_fallback = true;
                                client = h2_client.clone();
                                continue;
                            }
                            if code == StatusCode::FORBIDDEN || code == StatusCode::GONE {
                                // On YouTube audio 403 at 2 MiB chunk size, try 512 KiB fallback chunk
                                // before escalating to embedded yt-dlp fallback.
                                if code == StatusCode::FORBIDDEN
                                    && is_audio_stream
                                    && active_sub_chunk_bytes > YT_AUDIO_SPC_FALLBACK_CHUNK_BYTES
                                {
                                    warn!(
                                        "GVS audio 2 MiB chunk returned HTTP 403 at offset={}/{}; falling back to 512 KiB chunks",
                                        offset, total_bytes
                                    );
                                    active_sub_chunk_bytes = YT_AUDIO_SPC_FALLBACK_CHUNK_BYTES;
                                    break;
                                }
                                warn!(
                                    "GVS sequential &range={}-{}&rn={}&rbuf=0 returned HTTP {} (offset={}/{})",
                                    offset, req_end, req_num, code.as_u16(), offset, total_bytes
                                );
                                return Ok(GvsAttemptOutcome::Forbidden403);
                            }
                            if code.is_success() {
                                let prev_offset = offset;
                                let mut stream = resp.bytes_stream();
                                write_buf.clear();
                                single_slot.pending_bytes.store(0, Ordering::Release);
                                let mut marked_active = false;
                                let mut stream_err: Option<EngineError> = None;

                                loop {
                                    if self.is_task_cancelled_or_terminal(state, &local_cancel) {
                                        if !write_buf.is_empty() {
                                            let remain = (req_end + 1).saturating_sub(offset);
                                            let allowed = (write_buf.len() as u64).min(remain) as usize;
                                            if allowed > 0
                                                && file.pwrite_all(offset, &write_buf[..allowed]).is_ok()
                                            {
                                                let wlen = allowed as u64;
                                                offset = offset.saturating_add(wlen);
                                                total_done_bytes =
                                                    total_done_bytes.saturating_add(wlen).min(total_bytes);
                                                if chunk_idx == 0
                                                    || completed_map[..chunk_idx].iter().all(|&b| b)
                                                {
                                                    *contiguous_offset = offset.min(total_bytes);
                                                }
                                                single_slot.cursor_byte.store(offset, Ordering::Release);
                                                single_slot.downloaded_bytes.store(total_done_bytes, Ordering::Release);
                                                single_slot.cumulative_written_bytes.store(total_done_bytes, Ordering::Release);
                                                state.total_downloaded.store(total_done_bytes, Ordering::Release);
                                            }
                                            write_buf.clear();
                                        }
                                        single_slot.set_status(SegmentStatus::Idle);
                                        return Ok(GvsAttemptOutcome::Cancelled);
                                    }

                                    let next_item = tokio::select! {
                                        biased;
                                        _ = local_cancel.changed() => {
                                            single_slot.set_status(SegmentStatus::Idle);
                                            return Ok(GvsAttemptOutcome::Cancelled);
                                        }
                                        item = tokio::time::timeout(Duration::from_secs(20), stream.next()) => item,
                                    };

                                    match next_item {
                                        Ok(Some(Ok(bytes))) => {
                                            if bytes.is_empty() {
                                                continue;
                                            }
                                            let max_can_accept = (req_end + 1)
                                                .saturating_sub(offset)
                                                .saturating_sub(write_buf.len() as u64);
                                            if max_can_accept == 0 {
                                                break;
                                            }
                                            if !marked_active {
                                                marked_active = true;
                                                single_slot.set_status(SegmentStatus::Active);
                                                crate::bump_state_version();
                                            }
                                            let take = (bytes.len() as u64).min(max_can_accept) as usize;
                                            write_buf.extend_from_slice(&bytes[..take]);
                                            single_slot
                                                .pending_bytes
                                                .fetch_add(take as u64, Ordering::Relaxed);
                                            state.add_live_packet_bytes(
                                                &single_slot,
                                                take as u64,
                                                total_bytes,
                                            );
                                            if write_buf.len() >= WRITE_COALESCE_BYTES {
                                                let wlen = write_buf.len() as u64;
                                                file.pwrite_all(offset, &write_buf)?;
                                                let written_off = offset;
                                                offset = offset.saturating_add(wlen);
                                                total_done_bytes =
                                                    total_done_bytes.saturating_add(wlen).min(total_bytes);
                                                if chunk_idx == 0
                                                    || completed_map[..chunk_idx].iter().all(|&b| b)
                                                {
                                                    *contiguous_offset = offset.min(total_bytes);
                                                }
                                                single_slot.cursor_byte.store(offset, Ordering::Release);
                                                single_slot.downloaded_bytes.store(total_done_bytes, Ordering::Release);
                                                single_slot.pending_bytes.store(0, Ordering::Release);
                                                single_slot
                                                    .cumulative_written_bytes
                                                    .store(total_done_bytes, Ordering::Release);
                                                state.total_downloaded.store(total_done_bytes, Ordering::Release);
                                                crate::bump_state_version();
                                                let _ = integrity.on_bytes_written(
                                                    file,
                                                    written_off,
                                                    wlen,
                                                    &base_url,
                                                );
                                                write_buf.clear();
                                            }
                                            if offset.saturating_add(write_buf.len() as u64)
                                                > req_end
                                            {
                                                break;
                                            }
                                        }
                                        Ok(Some(Err(err))) => {
                                            stream_err = Some(EngineError::Http(err));
                                            break;
                                        }
                                        Ok(None) => break,
                                        Err(_) => {
                                            stream_err = Some(EngineError::InvalidState(
                                                "GVS sequential chunk read stalled (>20s)".into(),
                                            ));
                                            break;
                                        }
                                    }
                                }

                                // Flush remaining coalesced bytes strictly at `offset`
                                if !write_buf.is_empty() {
                                    let remain = (req_end + 1).saturating_sub(offset);
                                    let allowed = (write_buf.len() as u64).min(remain) as usize;
                                    if allowed > 0 {
                                        file.pwrite_all(offset, &write_buf[..allowed])?;
                                        let written_off = offset;
                                        let wlen = allowed as u64;
                                        offset = offset.saturating_add(wlen);
                                        total_done_bytes =
                                            total_done_bytes.saturating_add(wlen).min(total_bytes);
                                        if chunk_idx == 0
                                            || completed_map[..chunk_idx].iter().all(|&b| b)
                                        {
                                            *contiguous_offset = offset.min(total_bytes);
                                        }
                                        single_slot.cursor_byte.store(offset, Ordering::Release);
                                        single_slot.downloaded_bytes.store(total_done_bytes, Ordering::Release);
                                        single_slot
                                            .cumulative_written_bytes
                                            .store(total_done_bytes, Ordering::Release);
                                        state.total_downloaded.store(total_done_bytes, Ordering::Release);
                                        crate::bump_state_version();
                                        let _ = integrity.on_bytes_written(
                                            file,
                                            written_off,
                                            wlen,
                                            &base_url,
                                        );
                                    }
                                    write_buf.clear();
                                    single_slot.pending_bytes.store(0, Ordering::Release);
                                }

                                if let Some(err) = stream_err {
                                    if offset > prev_offset {
                                        consecutive_stream_errs = 1;
                                    } else {
                                        consecutive_stream_errs += 1;
                                    }
                                    single_slot.retry_count.fetch_add(1, Ordering::AcqRel);
                                    single_slot.set_status(SegmentStatus::Retrying);
                                    if consecutive_stream_errs > 4 {
                                        return Err(err);
                                    }
                                    let backoff =
                                        (250u64 << consecutive_stream_errs.min(5)).min(8_000);
                                    tokio::select! {
                                        _ = local_cancel.changed() => {
                                            single_slot.set_status(SegmentStatus::Idle);
                                            return Ok(GvsAttemptOutcome::Cancelled);
                                        }
                                        _ = net_rx.changed() => {
                                            if self.is_task_cancelled_or_terminal(state, &local_cancel) {
                                                single_slot.set_status(SegmentStatus::Idle);
                                                return Ok(GvsAttemptOutcome::Cancelled);
                                            }
                                        }
                                        _ = tokio::time::sleep(Duration::from_millis(backoff)) => {}
                                    }
                                    break;
                                }

                                if offset == prev_offset {
                                    return Ok(GvsAttemptOutcome::Forbidden403);
                                }
                                consecutive_stream_errs = 0;
                                break;
                            } else if code.is_server_error()
                                || code == StatusCode::TOO_MANY_REQUESTS
                                || code == StatusCode::REQUEST_TIMEOUT
                            {
                                attempt += 1;
                                if attempt > 5 {
                                    return Err(EngineError::InvalidState(format!(
                                        "GVS sequential ranged transient HTTP {}",
                                        code.as_u16()
                                    )));
                                }
                                let backoff = (300u64 << attempt.min(5)).min(8_000);
                                tokio::select! {
                                    _ = local_cancel.changed() => {
                                        single_slot.set_status(SegmentStatus::Idle);
                                        return Ok(GvsAttemptOutcome::Cancelled);
                                    }
                                    _ = net_rx.changed() => {
                                        if self.is_task_cancelled_or_terminal(state, &local_cancel) {
                                            single_slot.set_status(SegmentStatus::Idle);
                                            return Ok(GvsAttemptOutcome::Cancelled);
                                        }
                                    }
                                    _ = tokio::time::sleep(Duration::from_millis(backoff)) => {}
                                }
                            } else {
                                return Ok(GvsAttemptOutcome::Forbidden403);
                            }
                        }
                        Err(err) => {
                            attempt += 1;
                            if attempt == 1 && !tried_h2_fallback {
                                tried_h2_fallback = true;
                                client = h2_client.clone();
                            }
                            if attempt > 5 {
                                return Err(EngineError::Http(err));
                            }
                            let backoff = (300u64 << attempt.min(5)).min(8_000);
                            tokio::select! {
                                _ = local_cancel.changed() => {
                                    single_slot.set_status(SegmentStatus::Idle);
                                    return Ok(GvsAttemptOutcome::Cancelled);
                                }
                                _ = net_rx.changed() => {
                                    if self.is_task_cancelled_or_terminal(state, &local_cancel) {
                                        single_slot.set_status(SegmentStatus::Idle);
                                        return Ok(GvsAttemptOutcome::Cancelled);
                                    }
                                }
                                _ = tokio::time::sleep(Duration::from_millis(backoff)) => {}
                            }
                        }
                    }
                }
            }

            completed_map[chunk_idx] = true;
            let mut contig = 0usize;
            while contig < num_chunks && completed_map[contig] {
                contig += 1;
            }
            *contiguous_offset = (contig as u64)
                .saturating_mul(chunk_size)
                .min(total_bytes);
        }

        *contiguous_offset = total_bytes;
        state.sync_downloaded_bytes(total_bytes);
        single_slot.cursor_byte.store(total_bytes, Ordering::Release);
        single_slot
            .downloaded_bytes
            .store(total_bytes, Ordering::Release);
        single_slot.end_byte.store(total_bytes - 1, Ordering::Release);
        single_slot.pending_bytes.store(0, Ordering::Release);
        single_slot.speed_bps.store(0, Ordering::Release);
        single_slot.set_status(SegmentStatus::Completed);
        crate::bump_state_version();
        Ok(GvsAttemptOutcome::Done)
    }

    fn build_effective_headers(
        &self,
        url: &str,
        settings: &AppSettings,
        custom_headers: &HashMap<String, String>,
        range_spec: Option<&str>,
    ) -> reqwest::header::HeaderMap {
        if is_googlevideo_url(url) {
            // Preserve exact YouTube headers (client UA or browser mobile Origin/Referer,
            // Accept: */*, Accept-Encoding: identity), injecting configured mobile Chrome UA
            // when the browser fast-path didn't attach one, and NEVER attaching HTTP `Range:`
            // on googlevideo.com (GVS uses `&range=` query params).
            let sanitized = sanitize_youtube_stream_headers(url, custom_headers);
            let mut headers = reqwest::header::HeaderMap::new();
            for (k, v) in &sanitized {
                let key_lower = k.trim().to_ascii_lowercase();
                let val_trimmed = v.trim();
                if key_lower.is_empty() || val_trimmed.is_empty() || key_lower == "range" {
                    continue;
                }
                if let (Ok(name), Ok(val)) = (
                    HeaderName::from_bytes(key_lower.as_bytes()),
                    HeaderValue::from_str(val_trimmed),
                ) {
                    headers.insert(name, val);
                }
            }
            if !headers.contains_key(USER_AGENT) {
                let ua_str = resolve_user_agent_for_url(url, settings);
                if let Ok(ua_val) = HeaderValue::from_str(&ua_str) {
                    headers.insert(USER_AGENT, ua_val);
                }
            }
            headers
        } else {
            self.network
                .build_request_headers(url, settings, custom_headers, range_spec)
        }
    }

    /// Performs a single 4 KiB origin byte-range spot-check around `offending_offset` using the
    /// task's exact pinned Tor/clearnet route and headers.
    #[allow(clippy::too_many_arguments)]
    async fn spot_check_origin_range(
        &self,
        active_url: &str,
        active_headers: &HashMap<String, String>,
        settings: &AppSettings,
        local_path: &str,
        offending_offset: u64,
        file_len: u64,
        use_tor: bool,
        circuit_epoch: u32,
    ) -> OriginSpotCheckResult {
        use std::io::{Read, Seek, SeekFrom};

        if file_len == 0 {
            return OriginSpotCheckResult::Unavailable("empty file length".to_string());
        }
        let check_start = offending_offset.saturating_sub(2048).min(file_len - 1);
        let check_end = check_start.saturating_add(4095).min(file_len - 1);
        let expected_len = match check_end
            .checked_sub(check_start)
            .and_then(|d| d.checked_add(1))
        {
            Some(v) if v > 0 && v <= 16 * 1024 => v as usize,
            _ => {
                return OriginSpotCheckResult::Unavailable(
                    "invalid spot-check window".to_string(),
                )
            }
        };

        let mut local_bytes = vec![0u8; expected_len];
        let local_read_res = std::fs::File::open(local_path).and_then(|mut f| {
            f.seek(SeekFrom::Start(check_start))?;
            f.read_exact(&mut local_bytes)
        });
        if let Err(err) = local_read_res {
            return OriginSpotCheckResult::Unavailable(format!("local read failed: {err}"));
        }

        let tor_active = is_onion_url(active_url) || use_tor;
        let range_spec = format!("bytes={check_start}-{check_end}");
        let mut headers = self.build_effective_headers(
            active_url,
            settings,
            active_headers,
            Some(range_spec.as_str()),
        );
        headers.insert(ACCEPT_ENCODING, HeaderValue::from_static("identity"));

        let (client, timeout) = if tor_active {
            match self.network.tor_client_for_worker(0, circuit_epoch).await {
                Ok((tor_client, _proxy_url)) => (tor_client, Duration::from_secs(25)),
                Err(err) => return OriginSpotCheckResult::Unavailable(err.to_string()),
            }
        } else {
            (
                self.network.direct_multisocket_http1_client(),
                Duration::from_secs(12),
            )
        };

        let send_res = tokio::time::timeout(
            timeout,
            client.get(active_url).headers(headers).send(),
        )
        .await;
        let resp = match send_res {
            Ok(Ok(r)) => r,
            Ok(Err(e)) => {
                return OriginSpotCheckResult::Unavailable(format_error_chain(&e));
            }
            Err(_) => {
                return OriginSpotCheckResult::Unavailable(format!(
                    "origin spot-check timed out after {}s",
                    timeout.as_secs()
                ));
            }
        };

        let status = resp.status();
        let full_file_ok = status == StatusCode::OK
            && check_start == 0
            && check_end.saturating_add(1) == file_len;
        if status != StatusCode::PARTIAL_CONTENT && !full_file_ok {
            return OriginSpotCheckResult::Unavailable(format!(
                "origin returned HTTP {}",
                status.as_u16()
            ));
        }

        let mut origin_bytes = Vec::with_capacity(expected_len);
        let mut stream = resp.bytes_stream();
        while origin_bytes.len() < expected_len {
            match tokio::time::timeout(timeout, stream.next()).await {
                Ok(Some(Ok(chunk))) => {
                    let take = (expected_len - origin_bytes.len()).min(chunk.len());
                    origin_bytes.extend_from_slice(&chunk[..take]);
                }
                Ok(Some(Err(e))) => {
                    return OriginSpotCheckResult::Unavailable(format_error_chain(&e));
                }
                Ok(None) => break,
                Err(_) => {
                    return OriginSpotCheckResult::Unavailable(format!(
                        "origin spot-check body timed out after {}s",
                        timeout.as_secs()
                    ));
                }
            }
        }

        if origin_bytes.len() != local_bytes.len() {
            return OriginSpotCheckResult::Unavailable(format!(
                "origin returned {}B for {}B window",
                origin_bytes.len(),
                local_bytes.len()
            ));
        }
        if origin_bytes == local_bytes {
            OriginSpotCheckResult::Match
        } else {
            OriginSpotCheckResult::Mismatch {
                origin_len: origin_bytes.len(),
                local_len: local_bytes.len(),
            }
        }
    }

    /// Re-downloads the segment/repair window covering `offending_offset` (capped at 4 MiB)
    /// using the task's pinned client and writes the fresh bytes in-place to `local_path`.
    #[allow(clippy::too_many_arguments)]
    async fn repair_corrupted_window(
        &self,
        state: &TaskState,
        active_url: &str,
        active_headers: &HashMap<String, String>,
        settings: &AppSettings,
        local_path: &str,
        offending_offset: u64,
        file_len: u64,
        use_tor: bool,
        circuit_epoch: u32,
    ) -> Result<(), String> {
        use std::io::{Seek, SeekFrom, Write};

        if file_len == 0 {
            return Err("empty file".to_string());
        }
        const MAX_REPAIR_WINDOW: u64 = 4 * 1024 * 1024;
        let max_end = file_len - 1;
        let (mut win_start, mut win_end) = {
            let slots = state.slots.read();
            slots
                .iter()
                .find_map(|s| {
                    let st = s.start_byte.load(Ordering::Acquire);
                    let en = s.end_byte.load(Ordering::Acquire).min(max_end);
                    if offending_offset >= st && offending_offset <= en {
                        Some((st, en))
                    } else {
                        None
                    }
                })
                .unwrap_or_else(|| {
                    let st = offending_offset.saturating_sub(256 * 1024);
                    let en = st.saturating_add(1024 * 1024 - 1).min(max_end);
                    (st, en)
                })
        };
        if win_end.saturating_sub(win_start).saturating_add(1) > MAX_REPAIR_WINDOW {
            win_start = offending_offset.saturating_sub(MAX_REPAIR_WINDOW / 2);
            win_end = win_start
                .saturating_add(MAX_REPAIR_WINDOW - 1)
                .min(max_end);
            win_start = win_end.saturating_sub(MAX_REPAIR_WINDOW - 1);
        }
        let expected_len = win_end
            .checked_sub(win_start)
            .and_then(|d| d.checked_add(1))
            .ok_or_else(|| "repair window overflow".to_string())? as usize;

        let tor_active = is_onion_url(active_url) || use_tor;
        let range_spec = format!("bytes={win_start}-{win_end}");
        let mut headers = self.build_effective_headers(
            active_url,
            settings,
            active_headers,
            Some(range_spec.as_str()),
        );
        headers.insert(ACCEPT_ENCODING, HeaderValue::from_static("identity"));
        headers.insert(CONNECTION, HeaderValue::from_static("close"));

        let (client, timeout) = if tor_active {
            let (tor_client, _proxy_url) = self
                .network
                .tor_client_for_worker(0, circuit_epoch)
                .await
                .map_err(|e| e.to_string())?;
            (tor_client, Duration::from_secs(45))
        } else {
            let fresh = self
                .network
                .direct_fresh_single_socket_client()
                .map_err(|e| e.to_string())?;
            (fresh, Duration::from_secs(20))
        };

        let resp = tokio::time::timeout(
            timeout,
            client.get(active_url).headers(headers).send(),
        )
        .await
        .map_err(|_| format!("repair GET timed out after {}s", timeout.as_secs()))?
        .map_err(|e| format_error_chain(&e))?;

        let status = resp.status();
        let full_ok =
            status == StatusCode::OK && win_start == 0 && win_end.saturating_add(1) == file_len;
        if status != StatusCode::PARTIAL_CONTENT && !full_ok {
            return Err(format!("repair GET returned HTTP {}", status.as_u16()));
        }

        let mut buf = Vec::with_capacity(expected_len);
        let mut stream = resp.bytes_stream();
        while buf.len() < expected_len {
            match tokio::time::timeout(timeout, stream.next()).await {
                Ok(Some(Ok(chunk))) => {
                    let take = (expected_len - buf.len()).min(chunk.len());
                    buf.extend_from_slice(&chunk[..take]);
                }
                Ok(Some(Err(e))) => return Err(format_error_chain(&e)),
                Ok(None) => break,
                Err(_) => {
                    return Err(format!(
                        "repair stream timed out after {}s",
                        timeout.as_secs()
                    ))
                }
            }
        }
        if buf.len() != expected_len {
            return Err(format!(
                "repair window short read ({}B != {}B)",
                buf.len(),
                expected_len
            ));
        }

        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .open(local_path)
            .map_err(|e| format!("repair open failed: {e}"))?;
        file.seek(SeekFrom::Start(win_start))
            .map_err(|e| format!("repair seek failed: {e}"))?;
        file.write_all(&buf)
            .map_err(|e| format!("repair write failed: {e}"))?;
        file.sync_all()
            .map_err(|e| format!("repair fsync failed: {e}"))?;
        Ok(())
    }

    /// Selects the optimal HTTP client for segmented byte-range transfers using the task's
    /// pinned `use_tor` mode so toggling global Orbot mid-download never reroutes an active task:
    /// - `.onion` or `use_tor = true`: always uses Tor HTTP/1.1 clients (never HTTP/2+HTTP/3).
    /// - Pinned clearnet (`use_tor = false`): always uses direct clearnet clients even if global
    ///   Orbot is enabled later (`clearnet_client` for GVS/H2 fallback, `direct_multisocket_http1_client`
    ///   for parallel HTTP/1.1 workers, and `direct_fresh_single_socket_client` on retries).
    fn select_segment_client(
        &self,
        url: &str,
        is_gvs: bool,
        multi_socket: bool,
        force_fresh_socket: bool,
        fallback_http2: bool,
        use_tor: bool,
    ) -> Result<reqwest::Client, EngineError> {
        let is_onion = is_onion_url(url);
        let tor_active = is_onion || use_tor;
        // NEVER route .onion or Tor traffic onto HTTP/2+HTTP/3 or clearnet clients.
        if tor_active {
            if force_fresh_socket {
                return Ok(self.network.fresh_single_socket_client(url)?);
            }
            return Ok(self.network.multisocket_http1_client(url)?);
        }
        // Task is pinned to direct clearnet: bypass global Orbot toggle completely.
        if is_gvs || fallback_http2 {
            return Ok(self.network.clearnet_client());
        }
        if force_fresh_socket {
            return Ok(self.network.direct_fresh_single_socket_client()?);
        }
        if multi_socket {
            return Ok(self.network.direct_multisocket_http1_client());
        }
        Ok(self.network.direct_multisocket_http1_client())
    }

    async fn send_initial_probe(
        &self,
        url: &str,
        settings: &AppSettings,
        custom_headers: &HashMap<String, String>,
        gvs_plain_full_get: bool,
        use_tor: bool,
    ) -> Result<Response, EngineError> {
        let is_gvs = is_googlevideo_url(url);
        let is_onion = is_onion_url(url);
        let tor_active = is_onion || use_tor;
        let (target_url, range_header) = if is_gvs && gvs_plain_full_get {
            // Level 2 plain full-stream GET: NO `&range=` query param and NO HTTP `Range:` header
            (strip_gvs_transient_params(url), None)
        } else if is_gvs {
            // Default GVS probe: native `&range=0-65535` query param and NO HTTP `Range:` header
            (
                set_gvs_range_query(&strip_gvs_transient_params(url), 0, GVS_PROBE_RANGE_END),
                None,
            )
        } else {
            // Zero-probe instant launch: send real payload `GET Range: bytes=0-` for ALL HTTP,
            // HTTPS, and `.onion` downloads so byte 0 starts streaming immediately on header receipt.
            (url.to_string(), Some("bytes=0-".to_string()))
        };

        let mut headers = self.build_effective_headers(
            &target_url,
            settings,
            custom_headers,
            range_header.as_deref(),
        );

        if is_gvs {
            let client = if tor_active {
                self.network.client_for_url(&target_url)?
            } else {
                self.network.clearnet_client()
            };
            let resp = client.get(&target_url).headers(headers).send().await?;
            return Ok(resp);
        }

        // Non-GVS HTTP/HTTPS/`.onion`: force identity encoding for exact byte offsets.
        headers.insert(ACCEPT_ENCODING, HeaderValue::from_static("identity"));

        if tor_active {
            // Strictly use Tor IsolateSOCKSAuth client (9050 -> 8118 failover, zero clearnet leak).
            let (tor_client, proxy_url) = self
                .network
                .tor_client_for_worker(0, 0)
                .await
                .map_err(|e| EngineError::InvalidState(e.to_string()))?;
            let resp = tor_client
                .get(&target_url)
                .headers(headers.clone())
                .send()
                .await
                .map_err(|e| {
                    let chain = format_error_chain(&e);
                    if is_socks5_auth_rejected_error(&chain.to_ascii_lowercase()) {
                        mark_tor_socks_auth_rejected();
                    }
                    EngineError::InvalidState(format!(
                        "Tor HTTP/1.1 request failed via {}: {chain}",
                        proxy_url.split_once('@').map(|(_, r)| r).unwrap_or(&proxy_url)
                    ))
                })?;
            // Case 3: Server rejected `Range: bytes=0-` with 416 / 400 / 501 -> immediate plain GET (1/1).
            if matches!(resp.status().as_u16(), 400 | 416 | 501) {
                warn!(
                    "Tor server rejected Range: bytes=0- with HTTP {} for {}; falling back to plain GET (1/1)",
                    resp.status().as_u16(),
                    truncate_url_for_log(&target_url)
                );
                let mut plain_headers = headers;
                plain_headers.remove(reqwest::header::RANGE);
                return tor_client
                    .get(&target_url)
                    .headers(plain_headers)
                    .send()
                    .await
                    .map_err(|e| {
                        let chain = format_error_chain(&e);
                        EngineError::InvalidState(format!(
                            "Tor plain GET fallback failed via {proxy_url}: {chain}"
                        ))
                    });
            }
            return Ok(resp);
        }

        let h1_client = self.network.direct_multisocket_http1_client();
        match h1_client
            .get(&target_url)
            .headers(headers.clone())
            .send()
            .await
        {
            Ok(resp) if matches!(resp.status().as_u16(), 400 | 416 | 501) => {
                warn!(
                    "Server rejected Range: bytes=0- with HTTP {} for {}; falling back to plain GET (1/1)",
                    resp.status().as_u16(),
                    truncate_url_for_log(&target_url)
                );
                let mut plain_headers = headers;
                plain_headers.remove(reqwest::header::RANGE);
                let plain_resp = h1_client
                    .get(&target_url)
                    .headers(plain_headers)
                    .send()
                    .await?;
                Ok(plain_resp)
            }
            Ok(resp) if !matches!(resp.status().as_u16(), 426 | 505) => Ok(resp),
            Ok(resp) => {
                warn!(
                    "Initial HTTP/1.1 GET received HTTP {} for {}; falling back to HTTP/2+HTTP/3 client",
                    resp.status().as_u16(),
                    truncate_url_for_log(&target_url)
                );
                let h2_client = self.network.clearnet_client();
                let fallback_resp = h2_client.get(&target_url).headers(headers).send().await?;
                Ok(fallback_resp)
            }
            Err(h1_err) => {
                let h1_chain = format_error_chain(&h1_err);
                warn!(
                    "Initial HTTP/1.1 GET failed for {} ({h1_chain}); retrying over HTTP/2+HTTP/3 client",
                    truncate_url_for_log(&target_url)
                );
                let h2_client = self.network.clearnet_client();
                let fallback_resp = h2_client
                    .get(&target_url)
                    .headers(headers)
                    .send()
                    .await?;
                Ok(fallback_resp)
            }
        }
    }

    async fn fetch_safe_sidecar_bytes(
        &self,
        sidecar_url: &str,
        settings: &AppSettings,
        max_bytes: usize,
    ) -> Option<Vec<u8>> {
        let client = self.network.client_for_url(sidecar_url).ok()?;
        let headers = self
            .network
            .build_request_headers(sidecar_url, settings, &HashMap::new(), None);
        let resp = tokio::time::timeout(
            Duration::from_secs(10),
            client.get(sidecar_url).headers(headers).send(),
        )
        .await
        .ok()?
        .ok()?;
        if !resp.status().is_success() {
            return None;
        }
        let bytes = resp.bytes().await.ok()?;
        if bytes.is_empty() || bytes.len() > max_bytes {
            return None;
        }
        Some(bytes.to_vec())
    }

    #[allow(clippy::too_many_arguments)]
    async fn run_worker(
        self: Arc<Self>,
        state: Arc<TaskState>,
        file: Arc<NativeFileHandle>,
        slot: Arc<WorkerSlot>,
        integrity: Arc<IntegrityEngine>,
        mut cancel_rx: watch::Receiver<bool>,
        gvs_403_hook: Option<(Arc<AtomicBool>, watch::Sender<bool>)>,
        mut initial_response: Option<Response>,
        supports_range: bool,
    ) -> Result<(), EngineError> {
        let mut net_rx = self.network.subscribe_network_changes();
        let initial_url = state.task.read().url.clone();
        let is_gvs_task = is_googlevideo_url(&initial_url);
        let is_onion_task = is_onion_url(&initial_url);
        let mut fallback_http2 = false;
        let mut gvs_rn: u32 = 0;
        // Allocated once per worker and reused across slices/retries for zero-allocation hot I/O.
        let mut write_buf: Vec<u8> = Vec::with_capacity(WRITE_COALESCE_BYTES);

        // Launch `.onion` workers `0..4` immediately at t = 0ms for fast TTFB, and stagger
        // workers `4..N` by 50ms each (`<= 600ms` total ramp for 16 workers) so Orbot accepts
        // all 16 streams cleanly without burst socket drops. Clearnet uses 0ms stagger.
        if is_onion_task
            && slot.connection_index >= TOR_ONION_IMMEDIATE_WORKERS
            && initial_response.is_none()
        {
            let ramp_idx = u64::from(slot.connection_index - TOR_ONION_IMMEDIATE_WORKERS + 1);
            let pace_ms = ramp_idx.saturating_mul(TOR_ONION_RAMP_STAGGER_MS);
            tokio::select! {
                _ = cancel_rx.changed() => {
                    slot.set_status(SegmentStatus::Idle);
                    return Ok(());
                }
                _ = tokio::time::sleep(Duration::from_millis(pace_ms)) => {}
            }
            if usize::from(slot.connection_index) >= state.target_concurrency.load(Ordering::Acquire)
                && supports_range
            {
                if let Some((cur, end)) = slot.drain_remaining_range() {
                    state.repair_queue.lock().push_back(RepairOrder {
                        start_byte: cur,
                        end_byte: end,
                        reason: format!(
                            "Retired paced Tor worker {} after concurrency step-down",
                            slot.connection_index
                        ),
                        override_mirror_url: None,
                    });
                }
                slot.speed_bps.store(0, Ordering::Release);
                slot.set_status(SegmentStatus::Idle);
                return Ok(());
            }
        }

        loop {
            if self.is_task_cancelled_or_terminal(&state, &cancel_rx)
                || state.onion_restart_single_stream.load(Ordering::Acquire)
            {
                slot.set_status(SegmentStatus::Idle);
                return Ok(());
            }

            let (cur_pos, cur_end) = *slot.range_lock.lock();
            let is_open_ended = cur_end == u64::MAX;

            // Check whether current slice is already finished
            if !is_open_ended && cur_pos > cur_end {
                if usize::from(slot.connection_index)
                    >= state.target_concurrency.load(Ordering::Acquire)
                {
                    if is_onion_task && supports_range {
                        if self
                            .park_onion_worker(&state, &slot, &mut cancel_rx)
                            .await
                        {
                            continue;
                        }
                    }
                    slot.speed_bps.store(0, Ordering::Release);
                    slot.set_status(SegmentStatus::Idle);
                    return Ok(());
                }
                // 1. Prioritize pinpoint repair orders (16 KiB / 180 KiB / mirror-rotated piece / flaky block)
                let repair_order = state.repair_queue.lock().pop_front();
                if let Some(order) = repair_order {
                    info!(
                        "Worker {} executing pinpoint repair [{}..{}] ({})",
                        slot.connection_index, order.start_byte, order.end_byte, order.reason
                    );
                    slot.set_range(order.start_byte, order.end_byte, order.start_byte);
                    slot.downloaded_bytes.store(0, Ordering::Release);
                    slot.pending_bytes.store(0, Ordering::Release);
                    slot.reset_crc32c_tracking(true);
                    *slot.override_url.write() = if self.settings_snapshot().cross_mirror_failover_repair {
                        order.override_mirror_url
                    } else {
                        None
                    };
                    slot.set_status(SegmentStatus::Retrying);
                    crate::bump_state_version();
                    continue;
                }

                // 2. Work-stealing dynamic splitting: DISABLED on YouTube googlevideo.com to avoid
                //    anti-bot 403 triggers from sudden socket/range splits; race-free & `.onion`-aware!
                if supports_range && !is_gvs_task && self.try_steal_work(&state, &slot) {
                    *slot.override_url.write() = None;
                    continue;
                }

                slot.pending_bytes.store(0, Ordering::Release);
                slot.speed_bps.store(0, Ordering::Release);
                slot.set_status(SegmentStatus::Completed);
                crate::bump_state_version();
                return Ok(());
            }

            // Stream current slice with automatic exponential-backoff retry + If-Range ETag guard
            let mut attempt: u32 = 0;
            loop {
                if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                    slot.set_status(SegmentStatus::Idle);
                    return Ok(());
                }

                let active_url = slot
                    .override_url
                    .read()
                    .clone()
                    .unwrap_or_else(|| integrity.current_download_url());

                let is_gvs = is_googlevideo_url(&active_url);
                let mut expected_req_end = slot.end_byte.load(Ordering::Acquire);

                let response_res: Result<Response, EngineError> =
                    if let Some(resp) = initial_response.take() {
                        Ok(resp)
                    } else {
                        let (req_start, req_end) = *slot.range_lock.lock();
                        if req_end != u64::MAX && req_start > req_end {
                            break;
                        }
                        if slot.status() != SegmentStatus::Stolen {
                            slot.set_status(SegmentStatus::Connecting);
                        }

                        // Cap every YouTube GVS slice to 2 MiB (audio) / 4 MiB (video)
                        let req_chunk_end = if is_gvs && supports_range && req_end != u64::MAX {
                            let yt_chunk = if is_youtube_audio_stream_url(&active_url) {
                                YT_AUDIO_CHUNK_BYTES
                            } else {
                                YT_VIDEO_CHUNK_MAX_BYTES
                            };
                            req_end.min(
                                req_start
                                    .saturating_add(yt_chunk)
                                    .saturating_sub(1),
                            )
                        } else {
                            req_end
                        };
                        expected_req_end = req_chunk_end;

                        let custom_headers = state.task.read().custom_headers.clone();
                        let settings = self.settings.read().clone();
                        let multi_socket = !is_gvs && state.slots.read().len() > 1;
                        let force_fresh_socket = !is_gvs && attempt > 0 && !fallback_http2;
                        let is_onion_req = is_onion_task || is_onion_url(&active_url);
                        let tor_active =
                            is_onion_req || state.pinned_use_tor.load(Ordering::Acquire);
                        let client = if tor_active {
                            let epoch = slot.circuit_epoch.load(Ordering::Acquire);
                            self.acquire_tor_client_with_wait(
                                &state,
                                usize::from(slot.connection_index),
                                epoch,
                                &mut cancel_rx,
                            )
                            .await?
                        } else {
                            self.select_segment_client(
                                &active_url,
                                is_gvs,
                                multi_socket,
                                force_fresh_socket,
                                fallback_http2,
                                false,
                            )?
                        };

                        // For googlevideo.com: use native `&range=start-end&rn={n}&rbuf=0` query param
                        // (when ranged) or plain continuous GET (when non-ranged), NEVER HTTP `Range:` header!
                        let (request_url, range_header) =
                            if is_gvs && supports_range && req_chunk_end != u64::MAX {
                                gvs_rn = gvs_rn.saturating_add(1);
                                (
                                    set_gvs_range_rn_query(
                                        &strip_gvs_transient_params(&active_url),
                                        req_start,
                                        req_chunk_end,
                                        gvs_rn,
                                    ),
                                    None,
                                )
                            } else if is_gvs {
                                (strip_gvs_transient_params(&active_url), None)
                            } else if supports_range && req_chunk_end != u64::MAX {
                                (
                                    active_url.clone(),
                                    Some(format!("bytes={req_start}-{req_chunk_end}")),
                                )
                            } else if supports_range && req_start > 0 {
                                (active_url.clone(), Some(format!("bytes={req_start}-")))
                            } else {
                                (active_url.clone(), None)
                            };

                        let mut headers = self.build_effective_headers(
                            &request_url,
                            &settings,
                            &custom_headers,
                            range_header.as_deref(),
                        );

                        if !is_gvs {
                            // Guarantee raw byte-range offsets with zero transparent compression.
                            headers.insert(ACCEPT_ENCODING, HeaderValue::from_static("identity"));
                            if force_fresh_socket {
                                // Abandon any stalled/tarpitted socket on retry attempts.
                                headers.insert(CONNECTION, HeaderValue::from_static("close"));
                            }
                        }

                        // Tier 4 / Tier 3 RFC 9110 `If-Range` Guard: strong ETag preferred,
                        // falling back to `Last-Modified` on non-GVS Range requests.
                        let sent_if_range = if !is_gvs && range_header.is_some() {
                            if let Some(validator) = integrity.if_range_validator() {
                                if let Ok(val) = HeaderValue::from_str(&validator) {
                                    headers.insert(HeaderName::from_static("if-range"), val);
                                    true
                                } else {
                                    false
                                }
                            } else {
                                false
                            }
                        } else {
                            false
                        };

                        let task_name_snapshot = state.task.read().name.clone();
                        let est_total_snapshot =
                            state.estimated_total_bytes.load(Ordering::Acquire);

                        let header_timeout = if tor_active {
                            WORKER_HEADER_TIMEOUT_TOR
                        } else {
                            WORKER_HEADER_TIMEOUT_CLEARNET
                        };

                        let send_outcome = tokio::time::timeout(
                            header_timeout,
                            client.get(&request_url).headers(headers).send(),
                        )
                        .await;

                        match send_outcome {
                            Err(_) => {
                                let reason = format!("header timeout {}s", header_timeout.as_secs());
                                if !is_onion_req
                                    && self.maybe_step_down_concurrency(
                                        &state,
                                        &slot,
                                        supports_range,
                                        &reason,
                                    )
                                {
                                    return Ok(());
                                }
                                Err(EngineError::InvalidState(format!(
                                    "Worker #{} {reason}",
                                    slot.connection_index
                                )))
                            }
                            Ok(send_result) => match send_result {
                            Ok(resp) => {
                                let code = resp.status();
                                let resp_ct = resp
                                    .headers()
                                    .get(CONTENT_TYPE)
                                    .and_then(|v| v.to_str().ok())
                                    .unwrap_or("");
                                let ct_short =
                                    resp_ct.split(';').next().unwrap_or(resp_ct).trim().to_ascii_lowercase();

                                // CRITICAL: Reject HTML/XML/plain-text error pages on media downloads
                                // BEFORE writing a single byte to disk.
                                if !is_gvs
                                    && is_html_or_text_error_mime(&ct_short)
                                    && is_media_like_target(&task_name_snapshot, &active_url)
                                {
                                    return Err(EngineError::InvalidState(format!(
                                        "Server returned an error page ({ct_short}) instead of the media file"
                                    )));
                                }

                                // CRITICAL: Reject `multipart/byteranges` on single-range requests.
                                if !is_gvs && ct_short == "multipart/byteranges" {
                                    if is_onion_req
                                        && !state
                                            .onion_single_stream_restarted
                                            .load(Ordering::Acquire)
                                    {
                                        warn!(
                                            "Tor worker {} received multipart/byteranges; triggering clean single-stream restart",
                                            slot.connection_index
                                        );
                                        trigger_onion_single_stream_restart(&state, &gvs_403_hook);
                                        slot.set_status(SegmentStatus::Idle);
                                        return Ok(());
                                    }
                                    return Err(EngineError::InvalidState(
                                        "Server returned unsupported multipart/byteranges response".into(),
                                    ));
                                }

                                // CRITICAL: If server returned `200 OK` to ANY ranged request
                                // (EVEN WITHOUT `If-Range`!), NEVER write byte-0 data at offset
                                // `req_start`. On `.onion`, if `req_start == 0` reuse this exact
                                // live HTTP 200 response directly in `conns=1` mode with zero
                                // wasted roundtrip!
                                if !is_gvs && range_header.is_some() && code == StatusCode::OK {
                                    if is_onion_req
                                        && state.slots.read().len() > 1
                                        && !state
                                            .onion_single_stream_restarted
                                            .load(Ordering::Acquire)
                                    {
                                        if req_start == 0 {
                                            let mut slot_resp =
                                                state.onion_handoff_http200_resp.lock();
                                            if slot_resp.is_none() {
                                                *slot_resp = Some(resp);
                                            }
                                            drop(slot_resp);
                                            warn!(
                                                "Tor worker {} received HTTP 200 OK for ranged request at byte 0; switching to conns=1 reusing live response body",
                                                slot.connection_index
                                            );
                                            trigger_onion_single_stream_restart(
                                                &state,
                                                &gvs_403_hook,
                                            );
                                            slot.set_status(SegmentStatus::Idle);
                                            return Ok(());
                                        }
                                        if sent_if_range {
                                            integrity.mark_version_change_detected();
                                        }
                                        warn!(
                                            "Tor worker {} received HTTP 200 OK for ranged request starting at {}; restarting cleanly as single stream",
                                            slot.connection_index, req_start
                                        );
                                        trigger_onion_single_stream_restart(
                                            &state,
                                            &gvs_403_hook,
                                        );
                                        slot.set_status(SegmentStatus::Idle);
                                        return Ok(());
                                    } else if req_start > 0 {
                                        if sent_if_range {
                                            integrity.mark_version_change_detected();
                                        }
                                        return Err(EngineError::InvalidState(if sent_if_range {
                                            "Remote file changed on server (If-Range mismatch: 200 OK instead of 206 Partial Content)".into()
                                        } else {
                                            format!(
                                                "Server ignored Range request at offset {req_start} (returned HTTP 200 OK)"
                                            )
                                        }));
                                    }
                                }

                                // Strict RFC 9110 `206 Partial Content` `Content-Range` validation
                                // BEFORE writing a single byte to disk.
                                if !is_gvs
                                    && range_header.is_some()
                                    && code == StatusCode::PARTIAL_CONTENT
                                {
                                    let cr_raw = resp
                                        .headers()
                                        .get(CONTENT_RANGE)
                                        .and_then(|v| v.to_str().ok())
                                        .unwrap_or("");
                                    let parsed_cr = parse_content_range_strict(cr_raw);
                                    let range_ok = match parsed_cr {
                                        Some((r_start, r_end, r_total)) => {
                                            let start_ok = r_start == req_start;
                                            let end_ok = expected_req_end == u64::MAX
                                                || r_end == expected_req_end;
                                            let total_ok = est_total_snapshot == 0
                                                || r_total == Some(est_total_snapshot);
                                            start_ok && end_ok && total_ok
                                        }
                                        None => false,
                                    };
                                    if !range_ok {
                                        if is_onion_req
                                            && !state
                                                .onion_single_stream_restarted
                                                .load(Ordering::Acquire)
                                        {
                                            warn!(
                                                "Tor worker {} Content-Range mismatch (got '{}', expected {}-{}/{}); restarting cleanly as single stream",
                                                slot.connection_index, cr_raw, req_start, expected_req_end, est_total_snapshot
                                            );
                                            trigger_onion_single_stream_restart(
                                                &state,
                                                &gvs_403_hook,
                                            );
                                            slot.set_status(SegmentStatus::Idle);
                                            return Ok(());
                                        }
                                        return Err(EngineError::InvalidState(format!(
                                            "Invalid Content-Range '{cr_raw}' for requested slice {req_start}-{expected_req_end} (expected total {est_total_snapshot})"
                                        )));
                                    }
                                }

                                if code.is_success() {
                                    Ok(resp)
                                } else if !is_gvs
                                    && !tor_active
                                    && !fallback_http2
                                    && matches!(code.as_u16(), 426 | 505)
                                {
                                    warn!(
                                        "Worker {} received HTTP {} on HTTP/1.1 for {}; switching to HTTP/2+HTTP/3 client",
                                        slot.connection_index,
                                        code.as_u16(),
                                        truncate_url_for_log(&active_url)
                                    );
                                    fallback_http2 = true;
                                    Err(EngineError::InvalidState(format!(
                                        "Origin refused HTTP/1.1 (HTTP {}); retrying over HTTP/2+HTTP/3",
                                        code.as_u16()
                                    )))
                                } else if code == StatusCode::RANGE_NOT_SATISFIABLE {
                                    if is_onion_req
                                        && req_start == 0
                                        && !state
                                            .onion_single_stream_restarted
                                            .load(Ordering::Acquire)
                                    {
                                        trigger_onion_single_stream_restart(&state, &gvs_403_hook);
                                        slot.set_status(SegmentStatus::Idle);
                                        return Ok(());
                                    }
                                    return Err(EngineError::InvalidState(format!(
                                        "Server returned HTTP 416 (Range Not Satisfiable) on segment {}",
                                        slot.connection_index
                                    )));
                                } else if is_gvs && code == StatusCode::FORBIDDEN {
                                    // Non-fatal GVS HTTP 403: signal all sibling workers to stop cleanly
                                    // and escalate into the 3-level fallback ladder in run_download_task!
                                    if let Some((ref flag, ref tx)) = gvs_403_hook {
                                        warn!(
                                            "Worker {} received HTTP 403 on googlevideo.com slice [{}..{}]; escalating to non-fatal 3-level GVS fallback ladder",
                                            slot.connection_index, req_start, req_chunk_end
                                        );
                                        flag.store(true, Ordering::Release);
                                        let _ = tx.send(true);
                                        slot.set_status(SegmentStatus::Retrying);
                                        return Ok(());
                                    }
                                    return Err(EngineError::InvalidState(format!(
                                        "Fatal HTTP 403 on segment {}",
                                        slot.connection_index
                                    )));
                                } else if matches!(
                                    code,
                                    StatusCode::UNAUTHORIZED
                                        | StatusCode::FORBIDDEN
                                        | StatusCode::NOT_FOUND
                                        | StatusCode::GONE
                                ) {
                                    let status_u16 = code.as_u16();
                                    if slot.connection_index > 0
                                        && matches!(status_u16, 403 | 410)
                                        && self.maybe_step_down_concurrency(
                                            &state,
                                            &slot,
                                            supports_range,
                                            &format!("HTTP {status_u16}"),
                                        )
                                    {
                                        return Ok(());
                                    }
                                    return Err(EngineError::InvalidState(format!(
                                        "Server rejected download (HTTP {status_u16})"
                                    )));
                                } else if code.is_server_error()
                                    || code == StatusCode::TOO_MANY_REQUESTS
                                    || code == StatusCode::REQUEST_TIMEOUT
                                    || code.as_u16() == 509
                                {
                                    let status_u16 = code.as_u16();
                                    if is_onion_req && matches!(status_u16, 429 | 502 | 503 | 504) {
                                        slot.circuit_epoch.fetch_add(1, Ordering::AcqRel);
                                        *state.onion_last_error_at.lock() = Some(Instant::now());
                                        if self.maybe_step_down_concurrency(
                                            &state,
                                            &slot,
                                            supports_range,
                                            &format!("Tor HTTP {status_u16}"),
                                        ) {
                                            if supports_range
                                                && self
                                                    .park_onion_worker(
                                                        &state,
                                                        &slot,
                                                        &mut cancel_rx,
                                                    )
                                                    .await
                                            {
                                                break;
                                            }
                                            return Ok(());
                                        }
                                        let rl_task_id = state.task.read().id.clone();
                                        warn!(
                                            "Tor rate-limit pause {}s on task_id={} worker={} http_status={} range={}..={}",
                                            ONION_RATE_LIMIT_PAUSE_SECS,
                                            rl_task_id,
                                            slot.connection_index,
                                            status_u16,
                                            req_start,
                                            req_chunk_end
                                        );
                                        tokio::select! {
                                            _ = cancel_rx.changed() => {
                                                slot.set_status(SegmentStatus::Idle);
                                                return Ok(());
                                            }
                                            _ = tokio::time::sleep(Duration::from_secs(ONION_RATE_LIMIT_PAUSE_SECS)) => {}
                                        }
                                    } else if matches!(status_u16, 429 | 503 | 509)
                                        && self.maybe_step_down_concurrency(
                                            &state,
                                            &slot,
                                            supports_range,
                                            &format!("HTTP {status_u16}"),
                                        )
                                    {
                                        return Ok(());
                                    }
                                    Err(EngineError::InvalidState(format!(
                                        "Transient HTTP {status_u16}"
                                    )))
                                } else {
                                    return Err(EngineError::InvalidState(format!(
                                        "Fatal HTTP {} on segment {}",
                                        code.as_u16(),
                                        slot.connection_index
                                    )));
                                }
                            }
                            Err(err) => {
                                let err_chain = format_error_chain(&err);
                                let msg_lower = err_chain.to_ascii_lowercase();
                                if is_onion_req {
                                    if is_socks5_auth_rejected_error(&msg_lower) {
                                        mark_tor_socks_auth_rejected();
                                    }
                                    slot.circuit_epoch.fetch_add(1, Ordering::AcqRel);
                                    if self.record_onion_error_burst_and_stepdown(
                                        &state,
                                        &slot,
                                        supports_range,
                                        "Tor connection/SOCKS burst",
                                    ) {
                                        if supports_range
                                            && self
                                                .park_onion_worker(&state, &slot, &mut cancel_rx)
                                                .await
                                        {
                                            break;
                                        }
                                        return Ok(());
                                    }
                                    if is_orbot_unreachable_error(&msg_lower) {
                                        let (host, port) = self.network.orbot_proxy_endpoint();
                                        warn!(
                                            "Orbot proxy interrupted on {host}:{port} ({err_chain}); waiting up to {}s for recovery/failover",
                                            ONION_ORBOT_WAIT_MAX_SECS
                                        );
                                    }
                                }
                                if !is_onion_req
                                    && attempt >= 1
                                    && is_rapid_reset_or_refusal(&msg_lower)
                                    && self.maybe_step_down_concurrency(
                                        &state,
                                        &slot,
                                        supports_range,
                                        "connection reset/refusal",
                                    )
                                {
                                    return Ok(());
                                }
                                if !is_gvs
                                    && !tor_active
                                    && !fallback_http2
                                    && (msg_lower.contains("http2")
                                        || msg_lower.contains("invalid http version"))
                                {
                                    warn!(
                                        "Worker {} hit HTTP/1.1 protocol error ({err_chain}); switching to HTTP/2+HTTP/3 client",
                                        slot.connection_index
                                    );
                                    fallback_http2 = true;
                                }
                                Err(EngineError::Http(err))
                            }
                        },
                        }
                    };

                let is_onion_active = is_onion_task || is_onion_url(&active_url);

                match response_res {
                    Ok(resp) => {
                        *slot.last_error.write() = None;
                        let cursor_before_stream = slot.cursor_byte.load(Ordering::Acquire);

                        let active_use_tor =
                            is_onion_active || state.pinned_use_tor.load(Ordering::Acquire);
                        let stream_res = self
                            .pump_response_stream(
                                &state,
                                &file,
                                &slot,
                                &integrity,
                                &active_url,
                                resp,
                                expected_req_end,
                                &mut write_buf,
                                &mut cancel_rx,
                                active_use_tor,
                            )
                            .await;

                        match stream_res {
                            Ok(()) => {
                                if is_gvs
                                    && expected_req_end != u64::MAX
                                    && slot.cursor_byte.load(Ordering::Acquire) <= expected_req_end
                                {
                                    if let Some((ref flag, ref tx)) = gvs_403_hook {
                                        warn!(
                                            "Worker {} YouTube GVS stream ended early at {}/{}; handing off to ranged resume & same-itag rotation",
                                            slot.connection_index,
                                            slot.cursor_byte.load(Ordering::Acquire),
                                            expected_req_end + 1
                                        );
                                        flag.store(true, Ordering::Release);
                                        let _ = tx.send(true);
                                        slot.set_status(SegmentStatus::Retrying);
                                        return Ok(());
                                    }
                                }
                                break;
                            }
                            Err(err) => {
                                if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                                    slot.set_status(SegmentStatus::Idle);
                                    return Ok(());
                                }
                                // On YouTube GVS, any mid-stream transport error immediately hands off
                                // to the sequential 8MiB ranged resume + fresh same-itag URL ladder
                                // instead of blindly restarting from byte 0.
                                if is_gvs {
                                    if let Some((ref flag, ref tx)) = gvs_403_hook {
                                        warn!(
                                            "Worker {} YouTube GVS stream interrupted at byte {} ({}); escalating to ranged resume ladder",
                                            slot.connection_index,
                                            slot.cursor_byte.load(Ordering::Acquire),
                                            err
                                        );
                                        flag.store(true, Ordering::Release);
                                        let _ = tx.send(true);
                                        slot.set_status(SegmentStatus::Retrying);
                                        return Ok(());
                                    }
                                }
                                let (flaky_start, flaky_end) = *slot.range_lock.lock();
                                if flaky_end != u64::MAX && flaky_start <= flaky_end {
                                    integrity.record_flaky_range(flaky_start, flaky_end);
                                }
                                // Reset consecutive retry counter to 0 once >= 32 KiB of new progress arrived.
                                if flaky_start.saturating_sub(cursor_before_stream)
                                    >= RETRY_PROGRESS_RESET_BYTES
                                {
                                    attempt = 0;
                                } else {
                                    attempt += 1;
                                }
                                if is_onion_active {
                                    slot.circuit_epoch.fetch_add(1, Ordering::AcqRel);
                                    if self.record_onion_error_burst_and_stepdown(
                                        &state,
                                        &slot,
                                        supports_range,
                                        "Tor stream error/stall burst",
                                    ) {
                                        if supports_range
                                            && self
                                                .park_onion_worker(&state, &slot, &mut cancel_rx)
                                                .await
                                        {
                                            break;
                                        }
                                        return Ok(());
                                    }
                                }
                                let err_text = format_engine_error(&err);
                                if !is_gvs
                                    && !is_onion_active
                                    && slot.connection_index > 0
                                    && (err_text.contains("Stalled read timeout")
                                        || is_rapid_reset_or_refusal(&err_text.to_ascii_lowercase()))
                                    && self.maybe_step_down_concurrency(
                                        &state,
                                        &slot,
                                        supports_range,
                                        &err_text,
                                    )
                                {
                                    return Ok(());
                                }
                                slot.retry_count.fetch_add(1, Ordering::AcqRel);
                                slot.risk_profile.record_retry();
                                slot.risk_profile.record_socket_reset();
                                slot.crc32c_valid.store(false, Ordering::Release);
                                *slot.last_error.write() = Some(err_text.clone());
                                slot.set_status(SegmentStatus::Retrying);

                                // Rotate healthy mirror on repeated transient failure in Tier 3
                                if attempt >= 2 {
                                    if let Some(next_mirror) =
                                        integrity.rotate_mirror(Some(&active_url))
                                    {
                                        *slot.override_url.write() = Some(next_mirror);
                                    }
                                }

                                let max_retries = if is_onion_active {
                                    TOR_ONION_MAX_TRANSIENT_RETRIES
                                } else {
                                    MAX_SEGMENT_RETRIES
                                };
                                let retry_task_id = state.task.read().id.clone();
                                warn!(
                                    "Worker retry task_id={} worker={} attempt={}/{} range={}..={} onion={} err='{}'",
                                    retry_task_id,
                                    slot.connection_index,
                                    attempt,
                                    max_retries,
                                    flaky_start,
                                    flaky_end,
                                    is_onion_active,
                                    err_text
                                );
                                if attempt > max_retries {
                                    if is_onion_active
                                        && supports_range
                                        && self.try_handoff_onion_slice(&state, &slot, &err)
                                    {
                                        return Ok(());
                                    }
                                    return Err(err);
                                }
                                let backoff_ms = if is_onion_active {
                                    let idx = attempt
                                        .saturating_sub(1)
                                        .min((ONION_BACKOFF_SCHEDULE_MS.len() - 1) as u32)
                                        as usize;
                                    let jitter = (u64::from(slot.connection_index) * 97
                                        + u64::from(attempt) * 131)
                                        % 350;
                                    ONION_BACKOFF_SCHEDULE_MS[idx] + jitter
                                } else {
                                    let base = (1_000u64 << attempt.saturating_sub(1).min(4)).min(15_000);
                                    let jitter = (u64::from(slot.connection_index) * 53
                                        + u64::from(attempt) * 97)
                                        % 250;
                                    base + jitter
                                };
                                tokio::select! {
                                    _ = cancel_rx.changed() => {
                                        slot.set_status(SegmentStatus::Idle);
                                        return Ok(());
                                    }
                                    _ = net_rx.changed() => {
                                        if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                                            slot.set_status(SegmentStatus::Idle);
                                            return Ok(());
                                        }
                                        slot.risk_profile.record_quic_migration();
                                    }
                                    _ = tokio::time::sleep(Duration::from_millis(backoff_ms)) => {}
                                }
                            }
                        }
                    }
                    Err(err) => {
                        if integrity.is_version_change_detected() {
                            return Err(err);
                        }
                        if state.onion_restart_single_stream.load(Ordering::Acquire) {
                            slot.set_status(SegmentStatus::Idle);
                            return Ok(());
                        }
                        let (flaky_start, flaky_end) = *slot.range_lock.lock();
                        if flaky_end != u64::MAX && flaky_start <= flaky_end {
                            integrity.record_flaky_range(flaky_start, flaky_end);
                        }
                        if is_onion_active {
                            slot.circuit_epoch.fetch_add(1, Ordering::AcqRel);
                            *state.onion_last_error_at.lock() = Some(Instant::now());
                        }
                        attempt += 1;
                        slot.retry_count.fetch_add(1, Ordering::AcqRel);
                        slot.risk_profile.record_retry();
                        match &err {
                            EngineError::Http(http_err) if http_err.is_timeout() => {
                                slot.risk_profile.record_stalled_read();
                            }
                            _ => {
                                slot.risk_profile.record_socket_reset();
                            }
                        }
                        slot.crc32c_valid.store(false, Ordering::Release);
                        let err_text = format_engine_error(&err);
                        *slot.last_error.write() = Some(err_text.clone());
                        slot.set_status(SegmentStatus::Retrying);

                        if attempt >= 2 {
                            if let Some(next_mirror) = integrity.rotate_mirror(Some(&active_url)) {
                                *slot.override_url.write() = Some(next_mirror);
                            }
                        }

                        let max_retries = if is_onion_active {
                            TOR_ONION_MAX_TRANSIENT_RETRIES
                        } else {
                            MAX_SEGMENT_RETRIES
                        };
                        let retry_task_id = state.task.read().id.clone();
                        warn!(
                            "Worker retry task_id={} worker={} attempt={}/{} range={}..={} onion={} err='{}'",
                            retry_task_id,
                            slot.connection_index,
                            attempt,
                            max_retries,
                            flaky_start,
                            flaky_end,
                            is_onion_active,
                            err_text
                        );
                        if attempt > max_retries {
                            if is_onion_active
                                && supports_range
                                && self.try_handoff_onion_slice(&state, &slot, &err)
                            {
                                return Ok(());
                            }
                            return Err(err);
                        }
                        let backoff_ms = if is_onion_active {
                            let idx = attempt
                                .saturating_sub(1)
                                .min((ONION_BACKOFF_SCHEDULE_MS.len() - 1) as u32)
                                as usize;
                            let jitter = (u64::from(slot.connection_index) * 97
                                + u64::from(attempt) * 131)
                                % 350;
                            ONION_BACKOFF_SCHEDULE_MS[idx] + jitter
                        } else {
                            let base = (1_000u64 << attempt.saturating_sub(1).min(4)).min(15_000);
                            let jitter = (u64::from(slot.connection_index) * 53
                                + u64::from(attempt) * 97)
                                % 250;
                            base + jitter
                        };
                        tokio::select! {
                            _ = cancel_rx.changed() => {
                                slot.set_status(SegmentStatus::Idle);
                                return Ok(());
                            }
                            _ = net_rx.changed() => {
                                if self.is_task_cancelled_or_terminal(&state, &cancel_rx) {
                                    slot.set_status(SegmentStatus::Idle);
                                    return Ok(());
                                }
                                slot.risk_profile.record_quic_migration();
                            }
                            _ = tokio::time::sleep(Duration::from_millis(backoff_ms)) => {}
                        }
                    }
                }
            }

            if is_open_ended {
                slot.speed_bps.store(0, Ordering::Release);
                slot.set_status(SegmentStatus::Completed);
                return Ok(());
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    async fn pump_response_stream(
        &self,
        state: &TaskState,
        file: &NativeFileHandle,
        slot: &WorkerSlot,
        integrity: &IntegrityEngine,
        active_url: &str,
        response: Response,
        expected_req_end: u64,
        write_buf: &mut Vec<u8>,
        cancel_rx: &mut watch::Receiver<bool>,
        use_tor: bool,
    ) -> Result<(), EngineError> {
        let mut stream = response.bytes_stream();
        let mut writer = CoalescedSegmentWriter::new(
            state,
            file,
            slot,
            integrity,
            active_url,
            write_buf,
        );

        let stall_timeout = if is_onion_url(active_url) || use_tor {
            WORKER_READ_IDLE_TIMEOUT_TOR
        } else if is_googlevideo_url(active_url) {
            Duration::from_secs(45)
        } else {
            WORKER_READ_IDLE_TIMEOUT_CLEARNET
        };

        loop {
            let next_item = tokio::select! {
                _ = cancel_rx.changed() => {
                    let end = slot.end_byte.load(Ordering::Acquire).min(expected_req_end);
                    writer.truncate_to_end(end);
                    let _ = writer.flush();
                    writer.commit_span();
                    return Ok(());
                }
                timed = tokio::time::timeout(stall_timeout, stream.next()) => {
                    match timed {
                        Ok(item) => item,
                        Err(_) => {
                            let end = slot.end_byte.load(Ordering::Acquire).min(expected_req_end);
                            writer.truncate_to_end(end);
                            let _ = writer.flush();
                            writer.commit_span();
                            slot.risk_profile.record_stalled_read();
                            return Err(EngineError::InvalidState(format!(
                                "Stalled read timeout ({}s) on segment {}",
                                stall_timeout.as_secs(),
                                slot.connection_index
                            )));
                        }
                    }
                }
            };

            let Some(chunk_res) = next_item else {
                let end = slot.end_byte.load(Ordering::Acquire).min(expected_req_end);
                writer.truncate_to_end(end);
                if let Err(err) = writer.flush() {
                    writer.commit_span();
                    return Err(err);
                }
                writer.commit_span();
                let cur = slot.cursor_byte.load(Ordering::Acquire);
                if end != u64::MAX && cur <= end {
                    return Err(EngineError::InvalidState(format!(
                        "Stream ended early at offset {cur} (expected through {end})"
                    )));
                }
                return Ok(());
            };

            let chunk = match chunk_res {
                Ok(c) => c,
                Err(e) => {
                    let end = slot.end_byte.load(Ordering::Acquire).min(expected_req_end);
                    writer.truncate_to_end(end);
                    let _ = writer.flush();
                    writer.commit_span();
                    return Err(EngineError::Http(e));
                }
            };
            if chunk.is_empty() {
                continue;
            }

            let end = slot.end_byte.load(Ordering::Acquire).min(expected_req_end);
            let logical_cur = writer.logical_cursor();

            let write_slice: &[u8] = if end == u64::MAX {
                &chunk
            } else {
                if logical_cur > end {
                    writer.truncate_to_end(end);
                    if let Err(err) = writer.flush() {
                        writer.commit_span();
                        return Err(err);
                    }
                    writer.commit_span();
                    return Ok(());
                }
                let max_needed = (end - logical_cur + 1).min(chunk.len() as u64) as usize;
                &chunk[..max_needed]
            };

            if !write_slice.is_empty() {
                if slot.status() != SegmentStatus::Active {
                    slot.set_status(SegmentStatus::Active);
                    crate::bump_state_version();
                }
                let is_first = !state.first_bytes_received.swap(true, Ordering::AcqRel);
                if let Err(err) = writer.push(write_slice) {
                    writer.commit_span();
                    return Err(err);
                }
                if is_first {
                    if let Err(err) = writer.flush() {
                        writer.commit_span();
                        return Err(err);
                    }
                    let elapsed_ms = state.launch_instant.read().elapsed().as_millis();
                    let task_id = state.task.read().id.clone();
                    info!(
                        "Task {task_id} first_bytes_received on worker {} ({} bytes in {}ms, onion={})",
                        slot.connection_index,
                        write_slice.len(),
                        elapsed_ms,
                        is_onion_url(active_url)
                    );
                    crate::bump_state_version();
                }
            }

            if end != u64::MAX && writer.logical_cursor() > end {
                writer.truncate_to_end(end);
                if let Err(err) = writer.flush() {
                    writer.commit_span();
                    return Err(err);
                }
                writer.commit_span();
                return Ok(());
            }
        }
    }

    /// Gracefully halves `target_concurrency` (`16 -> 8 -> 4 -> 2 -> 1`) when a server responds
    /// with `429`/`503`/`509` or repeated rapid connection resets while at least 1 sibling worker
    /// is healthy. Re-queues this worker's unfinished byte range into `repair_queue` so surviving
    /// workers complete every byte cleanly with zero data loss.
    fn maybe_step_down_concurrency(
        &self,
        state: &TaskState,
        slot: &WorkerSlot,
        supports_range: bool,
        reason: &str,
    ) -> bool {
        let cur_target = state.target_concurrency.load(Ordering::Acquire);
        if cur_target <= 1 {
            return false;
        }
        let has_healthy_sibling = state.first_bytes_received.load(Ordering::Acquire) || {
            let slots = state.slots.read();
            slots.iter().any(|s| {
                s.connection_index != slot.connection_index
                    && (matches!(
                        s.status(),
                        SegmentStatus::Active | SegmentStatus::Connecting | SegmentStatus::Stolen
                    ) || (s.status() == SegmentStatus::Completed
                        && s.downloaded_bytes.load(Ordering::Acquire) > 0))
            })
        };
        if !has_healthy_sibling {
            return false;
        }

        let next_target = {
            let mut last_at = state.throttle_stepdown_at.lock();
            let can_step = match *last_at {
                Some(prev) => prev.elapsed() >= THROTTLE_STEPDOWN_COOLDOWN,
                None => true,
            };
            if can_step {
                let halved = (cur_target / 2).max(1);
                if halved < cur_target {
                    *last_at = Some(Instant::now());
                    state.target_concurrency.store(halved, Ordering::Release);
                    state
                        .onion_allowed_conns
                        .store(halved.min(u8::MAX as usize) as u8, Ordering::Release);
                    let task_id_log = state.task.read().id.clone();
                    warn!(
                        "Onion reactive stepdown: cap {cur_target} -> {halved} for task {task_id_log} ({reason})"
                    );
                    halved
                } else {
                    cur_target
                }
            } else {
                cur_target
            }
        };

        if next_target < cur_target {
            let mut task = state.task.write();
            task.max_connections = next_target.min(u8::MAX as usize) as u8;
            let _ = self.storage.update_existing_task(&task);
            crate::bump_state_version();
        }

        if usize::from(slot.connection_index) >= next_target && supports_range {
            if let Some((cur, end)) = slot.drain_remaining_range() {
                state.repair_queue.lock().push_back(RepairOrder {
                    start_byte: cur,
                    end_byte: end,
                    reason: format!(
                        "Concurrency step-down {cur_target} -> {next_target} ({reason}) from worker {}",
                        slot.connection_index
                    ),
                    override_mirror_url: None,
                });
            }
            warn!(
                "Worker #{} retired after concurrency step-down {cur_target} -> {next_target} ({reason}); chunk requeued",
                slot.connection_index
            );
            slot.pending_bytes.store(0, Ordering::Release);
            slot.speed_bps.store(0, Ordering::Release);
            slot.set_status(SegmentStatus::Idle);
            crate::bump_state_version();
            return true;
        }
        false
    }

    /// Acquires a per-worker `IsolateSOCKSAuth` Tor client, pausing and retrying for up to 60s
    /// when Orbot is temporarily restarting (automatically failing over `9050 -> 8118`).
    async fn acquire_tor_client_with_wait(
        &self,
        state: &TaskState,
        worker_id: usize,
        circuit_epoch: u32,
        cancel_rx: &mut watch::Receiver<bool>,
    ) -> Result<reqwest::Client, EngineError> {
        let deadline = Instant::now() + Duration::from_secs(ONION_ORBOT_WAIT_MAX_SECS);
        let mut logged_wait = false;
        loop {
            if self.is_task_cancelled_or_terminal(state, cancel_rx) {
                return Err(EngineError::InvalidState("Cancelled while waiting for Orbot".into()));
            }
            match self
                .network
                .tor_client_for_worker(worker_id, circuit_epoch)
                .await
            {
                Ok((client, _proxy_url)) => return Ok(client),
                Err(NetworkError::OrbotUnavailable(reason)) => {
                    if Instant::now() >= deadline {
                        return Err(EngineError::Network(NetworkError::OrbotUnavailable(reason)));
                    }
                    if !logged_wait {
                        logged_wait = true;
                        let task_id_log = state.task.read().id.clone();
                        warn!(
                            "Task {} worker #{} waiting up to {}s for Orbot proxy recovery (9050/8118): {}",
                            task_id_log, worker_id, ONION_ORBOT_WAIT_MAX_SECS, reason
                        );
                    }
                    tokio::select! {
                        _ = cancel_rx.changed() => {
                            return Err(EngineError::InvalidState("Cancelled while waiting for Orbot".into()));
                        }
                        _ = tokio::time::sleep(Duration::from_secs(ONION_ORBOT_WAIT_POLL_SECS)) => {}
                    }
                }
                Err(err) => return Err(EngineError::Network(err)),
            }
        }
    }

    /// Tracks `.onion` connection/SOCKS errors inside a 12s burst window; triggers reactive
    /// concurrency halving once >= 3 errors occur in the window.
    fn record_onion_error_burst_and_stepdown(
        &self,
        state: &TaskState,
        slot: &WorkerSlot,
        supports_range: bool,
        reason: &str,
    ) -> bool {
        let now = Instant::now();
        *state.onion_last_error_at.lock() = Some(now);
        let burst_hit = {
            let mut ts = state.onion_error_timestamps.lock();
            while ts
                .front()
                .is_some_and(|t| now.duration_since(*t) > ONION_ERROR_BURST_WINDOW)
            {
                let _ = ts.pop_front();
            }
            ts.push_back(now);
            if ts.len() >= ONION_ERROR_BURST_THRESHOLD {
                ts.clear();
                true
            } else {
                false
            }
        };
        if burst_hit {
            self.maybe_step_down_concurrency(state, slot, supports_range, reason)
        } else {
            false
        }
    }

    /// Parks an excess `.onion` worker after reactive step-down. Returns `true` if the worker
    /// should resume work (after `+2` auto-recovery raised `target_concurrency`), or `false` when
    /// the task is cancelled, restarting single-stream, or all remaining work is complete.
    async fn park_onion_worker(
        &self,
        state: &TaskState,
        slot: &WorkerSlot,
        cancel_rx: &mut watch::Receiver<bool>,
    ) -> bool {
        slot.pending_bytes.store(0, Ordering::Release);
        slot.speed_bps.store(0, Ordering::Release);
        slot.set_status(SegmentStatus::Idle);
        loop {
            if self.is_task_cancelled_or_terminal(state, cancel_rx)
                || state.onion_restart_single_stream.load(Ordering::Acquire)
            {
                return false;
            }
            let cap = state.target_concurrency.load(Ordering::Acquire);
            if usize::from(slot.connection_index) < cap {
                return true;
            }
            let has_queued = !state.repair_queue.lock().is_empty();
            let any_sibling_working = {
                let slots = state.slots.read();
                slots.iter().any(|s| {
                    s.connection_index != slot.connection_index
                        && matches!(
                            s.status(),
                            SegmentStatus::Active
                                | SegmentStatus::Connecting
                                | SegmentStatus::Retrying
                                | SegmentStatus::Stolen
                        )
                })
            };
            if !has_queued && !any_sibling_working {
                return false;
            }
            let notified = state.onion_park_notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            tokio::select! {
                _ = cancel_rx.changed() => return false,
                _ = &mut notified => continue,
                _ = tokio::time::sleep(Duration::from_secs(2)) => continue,
            }
        }
    }

    /// When a single `.onion` worker exhausts its transient circuit retries while other sibling
    /// workers are actively transferring over healthy Tor circuits, hands off its remaining byte
    /// range to `repair_queue` so a faster sibling worker completes it seamlessly without aborting
    /// the entire download.
    fn try_handoff_onion_slice(
        &self,
        state: &TaskState,
        slot: &WorkerSlot,
        err: &EngineError,
    ) -> bool {
        if !is_transient_tor_error(err) {
            return false;
        }
        let Some((cur, end)) = slot.drain_remaining_range() else {
            slot.speed_bps.store(0, Ordering::Release);
            slot.set_status(SegmentStatus::Completed);
            return true;
        };

        let has_healthy_sibling = {
            let slots = state.slots.read();
            slots.iter().any(|s| {
                s.connection_index != slot.connection_index
                    && matches!(
                        s.status(),
                        SegmentStatus::Active
                            | SegmentStatus::Connecting
                            | SegmentStatus::Stolen
                    )
            })
        };
        if !has_healthy_sibling {
            // Restore drained range so retry/resume persistence reflects the exact unfinished bytes.
            let start = slot.start_byte.load(Ordering::Acquire);
            slot.set_range(start, end, cur);
            return false;
        }

        let prev_handoffs = state.onion_slice_handoffs.fetch_add(1, Ordering::AcqRel);
        if prev_handoffs >= TOR_ONION_MAX_SLICE_HANDOFFS {
            let start = slot.start_byte.load(Ordering::Acquire);
            slot.set_range(start, end, cur);
            return false;
        }

        state.repair_queue.lock().push_back(RepairOrder {
            start_byte: cur,
            end_byte: end,
            reason: format!(
                "Tor circuit handoff from worker {} ({err})",
                slot.connection_index
            ),
            override_mirror_url: None,
        });
        slot.pending_bytes.store(0, Ordering::Release);
        slot.speed_bps.store(0, Ordering::Release);
        slot.set_status(SegmentStatus::Idle);
        crate::bump_state_version();
        warn!(
            "Tor worker {} exhausted {} transient retries at [{}..{}]; handed remaining slice to healthy sibling workers",
            slot.connection_index, TOR_ONION_MAX_TRANSIENT_RETRIES, cur, end
        );
        true
    }

    fn resolve_unique_task_output_path(
        &self,
        resolved_dir: &str,
        file_name: &str,
        exclude_task_id: &str,
    ) -> String {
        let initial_path = resolve_unique_output_path(resolved_dir, file_name);
        let has_task_collision = |candidate: &str| {
            let cand_lower = candidate.to_ascii_lowercase();
            self.tasks.iter().any(|entry| {
                let t = entry.value().task.read();
                t.id != exclude_task_id
                    && t.final_path.to_ascii_lowercase() == cand_lower
            })
        };
        if !has_task_collision(&initial_path) {
            return initial_path;
        }
        let (stem, ext) = match file_name.rfind('.') {
            Some(dot) if dot > 0 => (&file_name[..dot], &file_name[dot..]),
            _ => (file_name, ""),
        };
        for idx in 1u32..=10_000 {
            let numbered = format!("{stem} ({idx}){ext}");
            let candidate = join_download_path(resolved_dir, &numbered);
            if !Path::new(&candidate).exists() && !has_task_collision(&candidate) {
                return candidate;
            }
        }
        initial_path
    }

    /// Race-free mutex-protected dynamic work-stealing splitter:
    /// - Clearnet: `min_steal = 512 KiB` (`remaining >= 1 MiB`)
    /// - `.onion`: `min_steal = 2 MiB` (`remaining >= 4 MiB`), allowed ONLY if donor has stalled
    ///   for `>= 15s` OR donor has `>= 8 MiB` remaining while thief has a proven Tor stream.
    /// Locks donor `range_lock` independently from thief `range_lock` (zero lock nesting, zero overlap).
    fn try_steal_work(&self, state: &TaskState, thief: &WorkerSlot) -> bool {
        let is_onion = is_onion_url(&state.task.read().url);
        let min_steal = if is_onion {
            MIN_WORK_STEAL_BYTES_ONION
        } else {
            MIN_WORK_STEAL_BYTES
        };
        let min_remaining = min_steal.saturating_mul(2);
        let thief_proven_onion = !is_onion
            || thief.cumulative_written_bytes.load(Ordering::Acquire) >= 256 * 1024
            || thief.speed_bps.load(Ordering::Acquire) > 0;

        let candidates: Vec<Arc<WorkerSlot>> = state.slots.read().clone();
        let mut best_donor: Option<(Arc<WorkerSlot>, u64)> = None;
        for candidate in candidates {
            if candidate.connection_index == thief.connection_index {
                continue;
            }
            let st = candidate.status();
            if st != SegmentStatus::Active
                && st != SegmentStatus::Connecting
                && st != SegmentStatus::Retrying
            {
                continue;
            }
            let (cur, end) = *candidate.range_lock.lock();
            if end == u64::MAX || end <= cur {
                continue;
            }
            let remaining = end - cur + 1;
            if remaining < min_remaining {
                continue;
            }
            if is_onion {
                let donor_stalled = candidate.last_progress_at.lock().elapsed()
                    >= Duration::from_secs(ONION_STEAL_STALL_SECS);
                let donor_large = remaining >= ONION_STEAL_LARGE_REMAINING_BYTES;
                if !donor_stalled && !(donor_large && thief_proven_onion) {
                    continue;
                }
            }
            let is_better = best_donor
                .as_ref()
                .map_or(true, |(_, best_rem)| remaining > *best_rem);
            if is_better {
                best_donor = Some((candidate, remaining));
            }
        }

        let Some((donor, _)) = best_donor else {
            return false;
        };

        let stolen_range = {
            let mut donor_range = donor.range_lock.lock();
            let (cur, old_end) = *donor_range;
            if old_end == u64::MAX || old_end <= cur {
                return false;
            }
            let remaining = old_end - cur + 1;
            if remaining < min_remaining {
                return false;
            }
            let mid = cur + (remaining / 2) - 1;
            let stolen_start = mid.saturating_add(1);
            if stolen_start > old_end || (old_end - stolen_start + 1) < min_steal {
                return false;
            }
            donor_range.1 = mid;
            donor.end_byte.store(mid, Ordering::Release);
            (stolen_start, old_end, mid)
        };

        let (stolen_start, old_end, mid) = stolen_range;
        thief.set_range(stolen_start, old_end, stolen_start);
        thief.downloaded_bytes.store(0, Ordering::Release);
        thief.pending_bytes.store(0, Ordering::Release);
        thief.reset_crc32c_tracking(true);
        thief.set_status(SegmentStatus::Stolen);
        crate::bump_state_version();
        info!(
            "Worker {} stole range [{stolen_start}..{old_end}] ({} bytes, onion={is_onion}) from worker {} (new donor end={mid})",
            thief.connection_index,
            old_end - stolen_start + 1,
            donor.connection_index
        );
        true
    }

    fn record_telemetry_tick(&self, state: &TaskState, _elapsed_ms: u64, persist_to_sqlite: bool) {
        let slots = state.slots.read();
        let mut any_delta = false;
        let mut active_conns: u16 = 0;
        let mut digest: u64 = 0xcbf2_9ce4_8422_2325;
        let mut snapshots = if persist_to_sqlite {
            Vec::with_capacity(slots.len())
        } else {
            Vec::new()
        };

        for slot in slots.iter() {
            let st = slot.status();
            let start = slot.start_byte.load(Ordering::Relaxed);
            let end = slot.end_byte.load(Ordering::Relaxed);
            let retries = slot.retry_count.load(Ordering::Relaxed);
            if is_connection_in_flight(st) {
                active_conns = active_conns.saturating_add(1);
            }
            digest ^= u64::from(slot.connection_index);
            digest = digest.wrapping_mul(0x0100_0000_01b3);
            digest ^= u64::from(st.as_u8());
            digest = digest.wrapping_mul(0x0100_0000_01b3);
            digest ^= start;
            digest = digest.wrapping_mul(0x0100_0000_01b3);
            digest ^= end;
            digest = digest.wrapping_mul(0x0100_0000_01b3);
            digest ^= u64::from(retries);
            digest = digest.wrapping_mul(0x0100_0000_01b3);

            let now_live = slot
                .live_received_bytes
                .load(Ordering::Relaxed)
                .max(slot.cumulative_written_bytes.load(Ordering::Relaxed));
            let prev = slot.last_sample_bytes.swap(now_live, Ordering::Relaxed);
            if now_live != prev {
                any_delta = true;
            }
            let seg_bps = if matches!(st, SegmentStatus::Completed | SegmentStatus::Idle) {
                0
            } else {
                slot.speed_estimator.lock().sample(now_live)
            };
            slot.speed_bps.store(seg_bps, Ordering::Relaxed);
            if persist_to_sqlite {
                snapshots.push(slot.snapshot());
            }
        }
        drop(slots);

        let target_conns = state.target_concurrency.load(Ordering::Relaxed) as u64;
        digest ^= u64::from(active_conns);
        digest = digest.wrapping_mul(0x0100_0000_01b3);
        digest ^= target_conns;
        let prev_digest = state
            .last_slot_telemetry_digest
            .swap(digest, Ordering::Relaxed);

        let durable_downloaded = state.total_downloaded.load(Ordering::Relaxed);
        let running = state.is_running.load(Ordering::Relaxed);
        let live_bytes = if running {
            state
                .live_downloaded_bytes
                .load(Ordering::Relaxed)
                .max(durable_downloaded)
        } else {
            durable_downloaded
        };
        let total_speed = if running {
            state.speed_estimator.lock().sample(live_bytes)
        } else {
            0
        };
        let elapsed_secs = state.current_duration_secs_f64().max(0.25);
        let avg_speed = if live_bytes > 0 {
            ((live_bytes as f64) / elapsed_secs).round().max(0.0) as u64
        } else {
            0
        };
        state.avg_speed_bps.store(avg_speed, Ordering::Relaxed);
        state.record_speed_history_sample(total_speed);

        let est_total = state.estimated_total_bytes.load(Ordering::Relaxed);
        let new_eta = if running && total_speed > 0 && est_total > live_bytes {
            (est_total - live_bytes).div_ceil(total_speed)
        } else {
            ETA_NONE_SENTINEL
        };

        let prev_agg = state
            .aggregate_speed_bps
            .swap(total_speed, Ordering::Relaxed);
        let prev_eta = state.eta_seconds.swap(new_eta, Ordering::Relaxed);
        if running
            || any_delta
            || digest != prev_digest
            || total_speed != prev_agg
            || new_eta != prev_eta
        {
            crate::bump_state_version();
        }

        if persist_to_sqlite {
            let duration = state.current_duration_secs();
            let task_id = state.task.read().id.clone();

            match self.storage.save_segments_checkpoint(
                &task_id,
                durable_downloaded,
                total_speed,
                duration,
                &snapshots,
            ) {
                Ok(true) => {}
                Ok(false) => {
                    // Parent task row was deleted by user: stop workers cleanly without FK noise
                    if let Some(tx) = state.cancel_tx.lock().as_ref() {
                        let _ = tx.send(true);
                    }
                }
                Err(err) => {
                    warn!("SQLite segment checkpoint warning for {task_id}: {err}");
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn write_and_account_slice(
    state: &TaskState,
    file: &NativeFileHandle,
    slot: &WorkerSlot,
    integrity: &IntegrityEngine,
    active_url: &str,
    offset: u64,
    data: &[u8],
    span_len: &mut u64,
    span_crc32c: &mut u32,
) -> Result<(u64, bool), EngineError> {
    if data.is_empty() {
        return Ok((0, false));
    }
    let is_gvs = is_googlevideo_url(active_url);

    // Hold per-segment `range_lock` across boundary clamp + `pwrite_all` + cursor advance so a
    // concurrent `try_steal_work` can NEVER shrink `end_byte` beneath an in-flight write.
    let (write_offset, written_len, slice_exhausted, actual_slice) = if is_gvs {
        file.pwrite_all(offset, data)?;
        (offset, data.len() as u64, false, data)
    } else {
        let mut range = slot.range_lock.lock();
        let (cur, end) = *range;
        if end != u64::MAX && cur > end {
            return Ok((0, true));
        }
        let skip = if cur > offset {
            (cur - offset).min(data.len() as u64) as usize
        } else {
            0
        };
        let remaining_data = &data[skip..];
        if remaining_data.is_empty() {
            return Ok((0, end != u64::MAX && cur > end));
        }
        let write_pos = if cur > offset { cur } else { offset };
        let allowed = if end == u64::MAX {
            remaining_data.len()
        } else if write_pos > end {
            return Ok((0, true));
        } else {
            remaining_data
                .len()
                .min((end - write_pos + 1) as usize)
        };
        if allowed == 0 {
            return Ok((0, true));
        }
        let bounded = &remaining_data[..allowed];
        file.pwrite_all(write_pos, bounded)?;
        let written_u64 = allowed as u64;
        let next_cursor = write_pos.saturating_add(written_u64);
        range.0 = next_cursor;
        slot.cursor_byte.store(next_cursor, Ordering::Release);
        let exhausted = end != u64::MAX && next_cursor > end;
        (write_pos, written_u64, exhausted, bounded)
    };

    // Record exact inclusive non-overlapping byte coverage & adaptive Tor ramp-up on healthy writes.
    if !is_gvs {
        let exact_total = {
            let mut intervals = state.written_intervals.lock();
            merge_written_interval(&mut intervals, write_offset, written_len);
            sum_written_intervals(&intervals)
        };
        slot.downloaded_bytes
            .fetch_add(written_len, Ordering::Relaxed);
        slot.cumulative_written_bytes
            .fetch_add(written_len, Ordering::Relaxed);
        state.total_downloaded.store(exact_total, Ordering::Release);
    } else {
        let prev_cursor = slot.cursor_byte.fetch_add(written_len, Ordering::AcqRel);
        let new_cursor = prev_cursor.saturating_add(written_len);
        let est_total = state.estimated_total_bytes.load(Ordering::Relaxed);
        let clamped = if est_total > 0 {
            new_cursor.min(est_total)
        } else {
            new_cursor
        };
        slot.downloaded_bytes.store(clamped, Ordering::Release);
        slot.cumulative_written_bytes
            .store(clamped, Ordering::Release);
        state.total_downloaded.store(clamped, Ordering::Release);
    }

    *slot.last_progress_at.lock() = Instant::now();
    if is_onion_url(active_url) {
        let cur_cap = state.target_concurrency.load(Ordering::Acquire);
        let max_cap = state.onion_max_concurrency.load(Ordering::Acquire);
        if cur_cap < max_cap {
            let now = Instant::now();
            let err_cool = state
                .onion_last_error_at
                .lock()
                .map_or(true, |t| now.duration_since(t) >= Duration::from_secs(ONION_AUTO_RECOVERY_SECS));
            if err_cool {
                let mut rec_guard = state.onion_last_recovery_at.lock();
                let rec_cool = rec_guard
                    .map_or(true, |t| now.duration_since(t) >= Duration::from_secs(ONION_AUTO_RECOVERY_SECS));
                if rec_cool {
                    let next_cap = cur_cap.saturating_add(2).min(max_cap);
                    if next_cap > cur_cap {
                        *rec_guard = Some(now);
                        state.target_concurrency.store(next_cap, Ordering::Release);
                        state
                            .onion_allowed_conns
                            .store(next_cap.min(u8::MAX as usize) as u8, Ordering::Release);
                        drop(rec_guard);
                        let task_id_log = state.task.read().id.clone();
                        info!(
                            "Onion reactive recovery: cap {cur_cap} -> {next_cap} for task {task_id_log}"
                        );
                        state.onion_park_notify.notify_waiters();
                    }
                }
            }
        }
    }

    // Hardware-accelerated CRC32C on the exact written bytes in RAM (zero disk re-read)
    *span_crc32c = crc32c_buffer_fast(actual_slice, *span_crc32c);
    *span_len = span_len.saturating_add(written_len);
    crate::bump_state_version();

    // Out-of-order block verification & pinpoint repair dispatcher
    let repair_orders = integrity.on_bytes_written(file, write_offset, written_len, active_url);
    if !repair_orders.is_empty() {
        let mut q = state.repair_queue.lock();
        for order in repair_orders {
            q.push_back(order);
        }
    }
    Ok((written_len, slice_exhausted))
}

struct CoalescedSegmentWriter<'a> {
    state: &'a TaskState,
    file: &'a NativeFileHandle,
    slot: &'a WorkerSlot,
    integrity: &'a IntegrityEngine,
    active_url: &'a str,
    buf: &'a mut Vec<u8>,
    buf_start_offset: u64,
    span_start: u64,
    span_len: u64,
    span_crc32c: u32,
}

impl<'a> CoalescedSegmentWriter<'a> {
    fn new(
        state: &'a TaskState,
        file: &'a NativeFileHandle,
        slot: &'a WorkerSlot,
        integrity: &'a IntegrityEngine,
        active_url: &'a str,
        buf: &'a mut Vec<u8>,
    ) -> Self {
        buf.clear();
        slot.pending_bytes.store(0, Ordering::Release);
        let start = slot.range_lock.lock().0;
        Self {
            state,
            file,
            slot,
            integrity,
            active_url,
            buf,
            buf_start_offset: start,
            span_start: start,
            span_len: 0,
            span_crc32c: 0,
        }
    }

    #[inline]
    fn logical_cursor(&self) -> u64 {
        self.buf_start_offset.saturating_add(self.buf.len() as u64)
    }

    fn truncate_to_end(&mut self, end_inclusive: u64) {
        if end_inclusive == u64::MAX {
            return;
        }
        if self.buf_start_offset > end_inclusive {
            self.buf.clear();
            self.slot.pending_bytes.store(0, Ordering::Release);
            return;
        }
        let max_allowed = end_inclusive - self.buf_start_offset + 1;
        if (self.buf.len() as u64) > max_allowed {
            self.buf.truncate(max_allowed as usize);
            self.slot
                .pending_bytes
                .store(self.buf.len() as u64, Ordering::Release);
        }
    }

    fn flush(&mut self) -> Result<(), EngineError> {
        self.truncate_to_end(self.slot.end_byte.load(Ordering::Acquire));
        if self.buf.is_empty() {
            self.slot.pending_bytes.store(0, Ordering::Release);
            return Ok(());
        }
        let offset = self.buf_start_offset;
        let res = write_and_account_slice(
            self.state,
            self.file,
            self.slot,
            self.integrity,
            self.active_url,
            offset,
            self.buf,
            &mut self.span_len,
            &mut self.span_crc32c,
        );
        match res {
            Ok((_written_len, _exhausted)) => {
                self.buf_start_offset = self.slot.cursor_byte.load(Ordering::Acquire);
                self.buf.clear();
                self.slot.pending_bytes.store(0, Ordering::Release);
                Ok(())
            }
            Err(err) => Err(err),
        }
    }

    fn push(&mut self, mut data: &[u8]) -> Result<(), EngineError> {
        if !data.is_empty() {
            let cap_total = self.state.estimated_total_bytes.load(Ordering::Relaxed);
            self.state
                .add_live_packet_bytes(self.slot, data.len() as u64, cap_total);
        }
        while !data.is_empty() {
            if self.buf.is_empty() && data.len() >= WRITE_COALESCE_BYTES {
                let offset = self.buf_start_offset;
                let (_written_len, _exhausted) = write_and_account_slice(
                    self.state,
                    self.file,
                    self.slot,
                    self.integrity,
                    self.active_url,
                    offset,
                    data,
                    &mut self.span_len,
                    &mut self.span_crc32c,
                )?;
                self.buf_start_offset = self.slot.cursor_byte.load(Ordering::Acquire);
                self.slot.pending_bytes.store(0, Ordering::Release);
                return Ok(());
            }
            let space = WRITE_COALESCE_BYTES.saturating_sub(self.buf.len());
            let take = data.len().min(space);
            self.buf.extend_from_slice(&data[..take]);
            self.slot
                .pending_bytes
                .store(self.buf.len() as u64, Ordering::Release);
            data = &data[take..];
            if self.buf.len() >= WRITE_COALESCE_BYTES {
                self.flush()?;
            }
        }
        Ok(())
    }

    fn commit_span(&self) {
        if self.span_len > 0 {
            self.integrity
                .record_segment_crc32c(self.span_start, self.span_len, self.span_crc32c);
            if self.span_start == self.slot.start_byte.load(Ordering::Acquire)
                && self.slot.crc32c_valid.load(Ordering::Acquire)
            {
                self.slot
                    .in_flight_crc32c
                    .store(self.span_crc32c, Ordering::Release);
                self.slot
                    .crc32c_bytes
                    .store(self.span_len, Ordering::Release);
            }
        }
    }
}

impl<'a> Drop for CoalescedSegmentWriter<'a> {
    fn drop(&mut self) {
        self.slot.pending_bytes.store(0, Ordering::Release);
    }
}

struct ProbeMetadata {
    total_bytes: u64,
    supports_range: bool,
    suggested_filename: Option<String>,
}

fn inspect_probe_response(resp: &Response) -> ProbeMetadata {
    let status = resp.status();
    let headers = resp.headers();

    let mut total_bytes = 0u64;
    let mut supports_range = false;
    let ct_short = headers
        .get(CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .map(|s| s.split(';').next().unwrap_or("").trim().to_ascii_lowercase())
        .unwrap_or_default();

    if status == StatusCode::PARTIAL_CONTENT {
        if ct_short != "multipart/byteranges" {
            if let Some(cr_raw) = headers.get(CONTENT_RANGE).and_then(|v| v.to_str().ok()) {
                if let Some((_r_start, _r_end, Some(r_total))) = parse_content_range_strict(cr_raw) {
                    supports_range = true;
                    total_bytes = r_total;
                }
            }
        }
        // NEVER fall back to Content-Length (1 byte!) on 206 Partial Content!
    } else if status == StatusCode::OK {
        // Probe explicitly sent `Range: bytes=0-0` (or `bytes=0-`). If the server still replied
        // 200 OK, do NOT trust `Accept-Ranges: bytes`; force single-connection sequential download.
        supports_range = false;
        if let Some(cl) = headers
            .get(CONTENT_LENGTH)
            .and_then(|v| v.to_str().ok())
            .and_then(|s| s.trim().parse::<u64>().ok())
        {
            total_bytes = cl;
        }
    }

    let suggested_filename = headers
        .get(CONTENT_DISPOSITION)
        .and_then(|v| v.to_str().ok())
        .and_then(parse_content_disposition_filename);

    ProbeMetadata {
        total_bytes,
        supports_range,
        suggested_filename,
    }
}

fn parse_content_range_strict(header_value: &str) -> Option<(u64, u64, Option<u64>)> {
    let trimmed = header_value.trim();
    if trimmed.len() < 6 || !trimmed[..6].eq_ignore_ascii_case("bytes ") {
        return None;
    }
    let body = trimmed[6..].trim();
    let (range_part, total_part) = body.split_once('/')?;
    let (start_s, end_s) = range_part.trim().split_once('-')?;
    let r_start = start_s.trim().parse::<u64>().ok()?;
    let r_end = end_s.trim().parse::<u64>().ok()?;
    if r_start > r_end {
        return None;
    }
    let total_trimmed = total_part.trim();
    let r_total = if total_trimmed == "*" {
        None
    } else {
        let total = total_trimmed.parse::<u64>().ok()?;
        if total <= r_end {
            return None;
        }
        Some(total)
    };
    Some((r_start, r_end, r_total))
}

#[inline]
fn is_html_or_text_error_mime(ct: &str) -> bool {
    let short = ct.split(';').next().unwrap_or(ct).trim().to_ascii_lowercase();
    matches!(
        short.as_str(),
        "text/html" | "application/xhtml+xml" | "text/plain"
    )
}

fn is_media_like_target(name: &str, url: &str) -> bool {
    let check = |s: &str| -> bool {
        let base = s.split(['?', '#']).next().unwrap_or(s);
        let lower = base.to_ascii_lowercase();
        [
            ".mp4", ".m4v", ".mov", ".m4a", ".mkv", ".webm", ".avi", ".flv", ".ts", ".m2ts",
            ".mts", ".3gp", ".f4v", ".mp3", ".ogg", ".opus", ".flac", ".wav", ".zip", ".rar",
            ".7z", ".tar", ".gz", ".iso", ".apk", ".pdf",
        ]
        .iter()
        .any(|ext| lower.ends_with(ext))
    };
    check(name) || check(url)
}

#[inline]
fn is_orbot_unreachable_error(msg_lower: &str) -> bool {
    msg_lower.contains("connection refused")
        || msg_lower.contains("socks")
        || msg_lower.contains("proxy")
        || msg_lower.contains("failed to connect")
}

fn trigger_onion_single_stream_restart(
    state: &TaskState,
    phase_hook: &Option<(Arc<AtomicBool>, watch::Sender<bool>)>,
) {
    state
        .onion_restart_single_stream
        .store(true, Ordering::Release);
    if let Some((_, ref tx)) = phase_hook {
        let _ = tx.send(true);
    }
}

fn is_generic_or_extensionless_filename(name: &str) -> bool {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return true;
    }
    let lower = trimmed.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "load" | "download" | "file" | "index" | "get" | "media" | "video" | "stream" | "bin"
    ) {
        return true;
    }
    match trimmed.rsplit_once('.') {
        Some((stem, ext)) => {
            stem.trim().is_empty() || ext.trim().is_empty() || ext.len() > 10
        }
        None => true,
    }
}

fn resolve_filename_from_headers(
    current_name: &str,
    headers: &reqwest::header::HeaderMap,
) -> Option<String> {
    let ct_short = headers
        .get(CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .map(|s| s.split(';').next().unwrap_or("").trim().to_ascii_lowercase())
        .unwrap_or_default();
    let mime_ext = map_mime_to_extension(&ct_short);

    if let Some(cd_name) = headers
        .get(CONTENT_DISPOSITION)
        .and_then(|v| v.to_str().ok())
        .and_then(parse_content_disposition_filename)
    {
        let resolved = if !mime_ext.is_empty() && is_generic_or_extensionless_filename(&cd_name) {
            enforce_preserved_extension(&cd_name, mime_ext)
        } else {
            cd_name
        };
        if !resolved.trim().is_empty() {
            return Some(sanitize_filename(&resolved));
        }
    }

    if is_generic_or_extensionless_filename(current_name) && !mime_ext.is_empty() {
        let with_ext = enforce_preserved_extension(current_name, mime_ext);
        if !with_ext.trim().is_empty() && with_ext != current_name {
            return Some(sanitize_filename(&with_ext));
        }
    }
    None
}

fn merge_written_interval(intervals: &mut Vec<(u64, u64)>, start: u64, len: u64) {
    if len == 0 {
        return;
    }
    let end = start.saturating_add(len - 1);
    let mut new_start = start;
    let mut new_end = end;
    let mut i = 0usize;
    while i < intervals.len() {
        let (s, e) = intervals[i];
        if e.saturating_add(1) < new_start {
            i += 1;
            continue;
        }
        if new_end.saturating_add(1) < s {
            break;
        }
        new_start = new_start.min(s);
        new_end = new_end.max(e);
        intervals.remove(i);
    }
    intervals.insert(i, (new_start, new_end));
}

#[inline]
fn sum_written_intervals(intervals: &[(u64, u64)]) -> u64 {
    intervals.iter().fold(0u64, |acc, &(s, e)| {
        if e >= s {
            acc.saturating_add(e - s + 1)
        } else {
            acc
        }
    })
}

fn verify_exact_byte_coverage(intervals: &[(u64, u64)], total_bytes: u64) -> Result<(), String> {
    if intervals.is_empty() {
        return Err("Download wrote 0 verified byte ranges".to_string());
    }
    if intervals[0].0 != 0 {
        return Err(format!(
            "Incomplete download: missing initial bytes [0..{}]",
            intervals[0].0.saturating_sub(1)
        ));
    }
    let mut covered_end = intervals[0].1;
    for &(s, e) in &intervals[1..] {
        if s > covered_end.saturating_add(1) {
            return Err(format!(
                "Incomplete download: missing byte gap [{}..{}]",
                covered_end.saturating_add(1),
                s.saturating_sub(1)
            ));
        }
        if e > covered_end {
            covered_end = e;
        }
    }
    if total_bytes > 0 && covered_end < total_bytes - 1 {
        return Err(format!(
            "Incomplete download: received through byte {covered_end} of expected {}",
            total_bytes - 1
        ));
    }
    Ok(())
}

fn publish_staged_file_atomically(staging_path: &str, dest_path: &str) -> Result<String, String> {
    let parent = Path::new(dest_path)
        .parent()
        .ok_or_else(|| "Destination path has no parent directory".to_string())?;
    let _ = std::fs::create_dir_all(parent);
    let file_name = Path::new(dest_path)
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| "Destination filename is empty".to_string())?;
    let final_dest = resolve_unique_output_path(&parent.to_string_lossy(), file_name);

    // Fast path: atomic same-filesystem rename
    if std::fs::rename(staging_path, &final_dest).is_ok() {
        return Ok(final_dest);
    }

    // Cross-mount / Scoped Storage path: stream copy to sibling hidden temp file, sync_all,
    // atomic rename into place, then remove staging `.ofapart`.
    let final_fname = Path::new(&final_dest)
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or(file_name);
    let tmp_dest = parent.join(format!(".{final_fname}.ofatmp"));
    let copy_res = (|| -> Result<(), String> {
        let mut src = std::fs::File::open(staging_path)
            .map_err(|e| format!("Failed to open staging file: {e}"))?;
        let mut dst = std::fs::OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .open(&tmp_dest)
            .map_err(|e| format!("Failed to create destination temp file: {e}"))?;
        let mut buf = vec![0u8; 256 * 1024];
        loop {
            let n = match std::io::Read::read(&mut src, &mut buf) {
                Ok(0) => break,
                Ok(read_n) => read_n,
                Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(format!("Failed reading staging file: {e}")),
            };
            std::io::Write::write_all(&mut dst, &buf[..n])
                .map_err(|e| format!("Failed writing destination file: {e}"))?;
        }
        dst.sync_all()
            .map_err(|e| format!("Failed syncing destination file: {e}"))?;
        drop(dst);
        std::fs::rename(&tmp_dest, &final_dest)
            .map_err(|e| format!("Failed committing destination file: {e}"))?;
        Ok(())
    })();

    if let Err(err) = copy_res {
        let _ = std::fs::remove_file(&tmp_dest);
        return Err(err);
    }
    let _ = std::fs::remove_file(staging_path);
    Ok(final_dest)
}

fn parse_content_disposition_filename(header_value: &str) -> Option<String> {
    for part in header_value.split(';') {
        let trimmed = part.trim();
        let lower = trimmed.to_ascii_lowercase();
        if let Some(rest) = lower.strip_prefix("filename*=") {
            let offset = trimmed.len() - rest.len();
            let raw = trimmed[offset..].trim().trim_matches('"');
            let value = raw.split("''").nth(1).unwrap_or(raw);
            let clean = sanitize_filename(value);
            if !clean.is_empty() {
                return Some(clean);
            }
        } else if let Some(rest) = lower.strip_prefix("filename=") {
            let offset = trimmed.len() - rest.len();
            let raw = trimmed[offset..].trim().trim_matches('"');
            let clean = sanitize_filename(raw);
            if !clean.is_empty() {
                return Some(clean);
            }
        }
    }
    None
}

fn derive_filename_from_url(url: &Url) -> String {
    if let Some(segments) = url.path_segments() {
        if let Some(last) = segments.filter(|s| !s.is_empty()).next_back() {
            let clean = sanitize_filename(last);
            if !clean.is_empty() {
                return clean;
            }
        }
    }
    format!("download_{}.bin", now_epoch_secs())
}

/// Delegates to the authoritative clean 140-char word-boundary sanitizer in `models.rs`.
fn sanitize_filename(raw: &str) -> String {
    sanitize_download_filename(raw, DEFAULT_MAX_FILENAME_STEM_CHARS)
}

fn parse_gvs_clen(url_str: &str) -> Option<u64> {
    let parsed = Url::parse(url_str).ok()?;
    for (k, v) in parsed.query_pairs() {
        if k == "clen" {
            if let Ok(len) = v.parse::<u64>() {
                if len > 0 {
                    return Some(len);
                }
            }
        }
    }
    None
}

fn join_download_path(dir: &str, filename: &str) -> String {
    let trimmed_dir = dir.trim_end_matches('/');
    format!("{trimmed_dir}/{filename}")
}

#[inline]
fn is_connection_in_flight(status: SegmentStatus) -> bool {
    matches!(
        status,
        SegmentStatus::Active
            | SegmentStatus::Connecting
            | SegmentStatus::Retrying
            | SegmentStatus::Stolen
    )
}

/// Pre-populates `0..N` `Connecting` placeholder slots on launch when `total_bytes` is not yet
/// known (Fast Path B) so all requested connections appear immediately before the first byte.
fn build_connecting_slots(connections: u8) -> Vec<Arc<WorkerSlot>> {
    let count = connections.clamp(MIN_CONNECTIONS, MAX_CONNECTIONS);
    let mut slots = Vec::with_capacity(usize::from(count));
    for idx in 0..count {
        slots.push(Arc::new(WorkerSlot::new(idx, 0, u64::MAX)));
    }
    slots
}

fn build_initial_slots(
    total_bytes: u64,
    supports_range: bool,
    connections: u8,
) -> Vec<Arc<WorkerSlot>> {
    if !supports_range || total_bytes == 0 || connections <= 1 {
        let end = if total_bytes > 0 {
            total_bytes - 1
        } else {
            u64::MAX
        };
        return vec![Arc::new(WorkerSlot::new(0, 0, end))];
    }

    let count = u64::from(connections.clamp(MIN_CONNECTIONS, MAX_CONNECTIONS));
    let chunk = total_bytes / count;
    let mut slots = Vec::with_capacity(count as usize);

    for idx in 0..count {
        let start = idx * chunk;
        let end = if idx == count - 1 {
            total_bytes - 1
        } else {
            (idx + 1) * chunk - 1
        };
        slots.push(Arc::new(WorkerSlot::new(idx as u8, start, end)));
    }
    slots
}

fn normalize_hls_filename(raw: &str) -> String {
    let clean = sanitize_filename(raw);
    let lower = clean.to_ascii_lowercase();
    if lower.ends_with(".m3u8") {
        let stem = &clean[..clean.len() - 5];
        return format!("{}.ts", if stem.is_empty() { "hls_video" } else { stem });
    }
    if lower.ends_with(".m3u") {
        let stem = &clean[..clean.len() - 4];
        return format!("{}.ts", if stem.is_empty() { "hls_video" } else { stem });
    }
    if lower.ends_with(".ts") || lower.ends_with(".mp4") || lower.ends_with(".mkv") {
        return clean;
    }
    if clean.is_empty() {
        format!("hls_{}.ts", now_epoch_secs())
    } else {
        format!("{clean}.ts")
    }
}

/// Strictly matches genuine YouTube/GoogleVideo hosts (exact domain or subdomain).
pub fn is_youtube_or_googlevideo_host(url_str: &str) -> bool {
    let trimmed = url_str.trim();
    if trimmed.is_empty() {
        return false;
    }
    let Ok(parsed) = Url::parse(trimmed) else {
        return false;
    };
    let Some(host) = parsed.host_str() else {
        return false;
    };
    let h = host.trim_end_matches('.').to_ascii_lowercase();
    matches!(
        h.as_str(),
        "youtube.com" | "youtu.be" | "googlevideo.com" | "ytimg.com"
    ) || h.ends_with(".youtube.com")
        || h.ends_with(".youtu.be")
        || h.ends_with(".googlevideo.com")
        || h.ends_with(".ytimg.com")
}

enum OriginSpotCheckResult {
    Match,
    Mismatch { origin_len: usize, local_len: usize },
    Unavailable(String),
}

/// Captures a task's effective routing mode once at enqueue/restore time:
/// - `.onion` URLs ALWAYS pin to Tor SOCKS5h (`true`).
/// - Clearnet YouTube/GoogleVideo/ytdlp:// tasks ALWAYS pin to direct clearnet (`false`) so
///   toggling global Orbot ON mid-download never breaks IP-bound GVS URLs.
/// - Other clearnet tasks snapshot `global_orbot_enabled` at task creation time.
fn compute_pinned_use_tor(url: &str, global_orbot_enabled: bool) -> bool {
    if is_onion_url(url) {
        return true;
    }
    if is_youtube_or_googlevideo_host(url) || is_ytdlp_resolve_uri(url) {
        return false;
    }
    global_orbot_enabled
}

/// Merges existing task headers with resolved `yt-dlp` / InnerTube `http_headers` (`User-Agent`,
/// `Referer`, `Accept`, `Accept-Language`, etc.), deduplicating case-insensitively so negotiated
/// headers from the resolved format always win.
fn merge_resolved_stream_headers(
    url: &str,
    existing: &HashMap<String, String>,
    resolved_required: &HashMap<String, String>,
    resolved_json: &str,
) -> HashMap<String, String> {
    let mut merged: HashMap<String, String> = HashMap::new();
    let overlay = |dst: &mut HashMap<String, String>, src: &HashMap<String, String>| {
        for (k, v) in src {
            let kt = k.trim();
            let vt = v.trim();
            if kt.is_empty() || vt.is_empty() {
                continue;
            }
            dst.retain(|ek, _| !ek.eq_ignore_ascii_case(kt));
            dst.insert(kt.to_string(), vt.to_string());
        }
    };
    overlay(&mut merged, existing);
    let trimmed_json = resolved_json.trim();
    if !trimmed_json.is_empty() && trimmed_json != "{}" {
        if let Ok(parsed) = serde_json::from_str::<HashMap<String, String>>(trimmed_json) {
            overlay(&mut merged, &parsed);
        }
    }
    overlay(&mut merged, resolved_required);
    if is_googlevideo_url(url) {
        sanitize_youtube_stream_headers(url, &merged)
    } else {
        strip_poisoned_browser_headers(&merged)
    }
}

fn is_strict_youtube_manifest_task(
    url: &str,
    protocol: DownloadProtocol,
    yt_webpage_url: Option<&str>,
    _source_video_id: Option<&str>,
    yt_is_hls_or_dash: bool,
) -> bool {
    let url_is_yt = is_youtube_or_googlevideo_host(url);
    let url_is_ytdlp = is_ytdlp_resolve_uri(url);
    let webpage_is_yt = yt_webpage_url.is_some_and(is_youtube_or_googlevideo_host);
    if !url_is_yt && !url_is_ytdlp && !(protocol == DownloadProtocol::YouTube && webpage_is_yt) {
        return false;
    }
    yt_is_hls_or_dash || is_sabr_or_youtube_hls_url(url, protocol)
}

fn origin_from_url_str(url_str: &str) -> Option<String> {
    let parsed = Url::parse(url_str.trim()).ok()?;
    let host = parsed.host_str()?;
    let scheme = parsed.scheme();
    if scheme != "http" && scheme != "https" {
        return None;
    }
    match parsed.port() {
        Some(port) => Some(format!("{scheme}://{host}:{port}")),
        None => Some(format!("{scheme}://{host}")),
    }
}

fn synthesize_hls_task_headers(
    playlist_url: &str,
    yt_webpage_url: Option<&str>,
    base_headers: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut out = base_headers.clone();
    let has_referer = out
        .iter()
        .any(|(k, v)| k.trim().eq_ignore_ascii_case("referer") && !v.trim().is_empty());
    let has_origin = out
        .iter()
        .any(|(k, v)| k.trim().eq_ignore_ascii_case("origin") && !v.trim().is_empty());

    let fallback_referer = yt_webpage_url
        .map(str::trim)
        .filter(|s| s.starts_with("http://") || s.starts_with("https://"))
        .map(str::to_string)
        .or_else(|| origin_from_url_str(playlist_url).map(|o| format!("{o}/")));

    if !has_referer {
        if let Some(ref rf) = fallback_referer {
            out.insert("Referer".to_string(), rf.clone());
        }
    }
    if !has_origin {
        let ref_val = out
            .iter()
            .find(|(k, _)| k.trim().eq_ignore_ascii_case("referer"))
            .map(|(_, v)| v.as_str())
            .or(fallback_referer.as_deref());
        if let Some(origin) = ref_val
            .and_then(origin_from_url_str)
            .or_else(|| origin_from_url_str(playlist_url))
        {
            out.insert("Origin".to_string(), origin);
        }
    }
    out
}

fn extract_height_hint_from_name(name: &str) -> Option<u32> {
    let lower = name.to_ascii_lowercase();
    for h in [2160u32, 1440, 1080, 720, 540, 480, 360, 240, 144] {
        let token = format!("{h}p");
        if let Some(idx) = lower.find(&token) {
            let before_ok = idx == 0 || !lower.as_bytes()[idx - 1].is_ascii_digit();
            let after_idx = idx + token.len();
            let after_ok =
                after_idx == lower.len() || !lower.as_bytes()[after_idx].is_ascii_alphanumeric();
            if before_ok && after_ok {
                return Some(h);
            }
        }
    }
    None
}

struct SegmentHlsSink {
    state: Arc<TaskState>,
    storage: Arc<StorageDb>,
}

impl HlsProgressSink for SegmentHlsSink {
    fn on_playlist_ready(&self, total_segments: usize, estimated_bytes: u64, worker_count: u8) {
        let count = worker_count.clamp(1, MAX_CONNECTIONS);
        let segs_per_slot =
            ((total_segments as u64).max(1) + u64::from(count) - 1) / u64::from(count);
        let mut built = Vec::with_capacity(count as usize);
        for idx in 0..count {
            let start = u64::from(idx) * segs_per_slot;
            let end = start.saturating_add(segs_per_slot).saturating_sub(1);
            built.push(Arc::new(WorkerSlot::new(idx, start, end)));
        }
        *self.state.slots.write() = built.clone();
        self.state
            .target_concurrency
            .store(usize::from(count), Ordering::Relaxed);

        let mut task = self.state.task.write();
        task.max_connections = count;
        task.target_connections = u16::from(count);
        task.active_connections = u16::from(count);
        task.supports_range = false;
        if estimated_bytes > 0 {
            task.total_bytes = estimated_bytes;
            self.state
                .estimated_total_bytes
                .store(estimated_bytes, Ordering::Relaxed);
            if let Some(first_file) = task.files.first_mut() {
                first_file.size_bytes = estimated_bytes;
            }
        }
        task.segments = built.iter().map(|s| s.snapshot()).collect();
        let _ = self.storage.update_existing_task(&task);
        crate::bump_state_version();
    }

    fn on_worker_status(&self, worker_idx: u8, status: SegmentStatus, last_error: Option<String>) {
        let slots = self.state.slots.read();
        if let Some(slot) = slots.get(worker_idx as usize) {
            slot.set_status(status);
            if status == SegmentStatus::Completed || status == SegmentStatus::Idle {
                slot.speed_bps.store(0, Ordering::Relaxed);
            }
            if last_error.is_some() {
                *slot.last_error.write() = last_error;
            } else if status == SegmentStatus::Active {
                *slot.last_error.write() = None;
            }
        }
    }

    fn on_worker_bytes(&self, worker_idx: u8, delta_bytes: u64) {
        if delta_bytes == 0 {
            return;
        }
        // Strictly lock-free Relaxed atomic updates on the hot HLS packet path (zero task.write() lock)
        let slots = self.state.slots.read();
        if let Some(slot) = slots.get(worker_idx as usize) {
            slot.live_received_bytes
                .fetch_add(delta_bytes, Ordering::Relaxed);
            slot.cumulative_written_bytes
                .fetch_add(delta_bytes, Ordering::Relaxed);
        }
        drop(slots);
        self.state
            .live_downloaded_bytes
            .fetch_add(delta_bytes, Ordering::Relaxed);
        let new_total = self
            .state
            .total_downloaded
            .fetch_add(delta_bytes, Ordering::Relaxed)
            .saturating_add(delta_bytes);
        let current_est = self.state.estimated_total_bytes.load(Ordering::Relaxed);
        if current_est > 0 && new_total > current_est {
            self.state
                .estimated_total_bytes
                .fetch_max(new_total, Ordering::Relaxed);
        }
    }

    fn on_worker_bytes_rollback(&self, worker_idx: u8, rollback_bytes: u64) {
        if rollback_bytes == 0 {
            return;
        }
        let slots = self.state.slots.read();
        if let Some(slot) = slots.get(worker_idx as usize) {
            let mut new_val = 0u64;
            let _ = slot.cumulative_written_bytes.try_update(
                Ordering::Relaxed,
                Ordering::Relaxed,
                |cur| {
                    new_val = cur.saturating_sub(rollback_bytes);
                    Some(new_val)
                },
            );
            let _ = slot.live_received_bytes.try_update(
                Ordering::Relaxed,
                Ordering::Relaxed,
                |cur| Some(cur.saturating_sub(rollback_bytes)),
            );
            slot.last_sample_bytes
                .fetch_min(new_val, Ordering::Relaxed);
        }
        drop(slots);
        let _ = self.state.live_downloaded_bytes.try_update(
            Ordering::Relaxed,
            Ordering::Relaxed,
            |cur| Some(cur.saturating_sub(rollback_bytes)),
        );
        let _ = self.state.total_downloaded.try_update(
            Ordering::Relaxed,
            Ordering::Relaxed,
            |cur| Some(cur.saturating_sub(rollback_bytes)),
        );
    }

    fn on_worker_retry(&self, worker_idx: u8, err: &str) {
        let slots = self.state.slots.read();
        if let Some(slot) = slots.get(worker_idx as usize) {
            slot.retry_count.fetch_add(1, Ordering::Relaxed);
            slot.set_status(SegmentStatus::Retrying);
            *slot.last_error.write() = Some(err.to_string());
        }
    }

    fn on_segment_fetched(&self, worker_idx: u8, fetched_segments: usize, total_segments: usize) {
        // Advance live progress immediately as out-of-order segments complete (zero UI stall behind #7)
        let slots = self.state.slots.read();
        if let Some(slot) = slots.get(worker_idx as usize) {
            let max_span = slot
                .end_byte
                .load(Ordering::Relaxed)
                .saturating_sub(slot.start_byte.load(Ordering::Relaxed))
                .saturating_add(1);
            let prev = slot.downloaded_bytes.load(Ordering::Relaxed);
            let next = prev.saturating_add(1).min(max_span);
            slot.downloaded_bytes.store(next, Ordering::Relaxed);
            slot.cursor_byte.store(
                slot.start_byte.load(Ordering::Relaxed).saturating_add(next),
                Ordering::Relaxed,
            );
        }
        drop(slots);

        let live_downloaded = self.state.total_downloaded.load(Ordering::Relaxed);
        if total_segments > 0 && fetched_segments > 0 && live_downloaded > 0 {
            let avg_seg_bytes = live_downloaded / (fetched_segments as u64);
            let projected_total = avg_seg_bytes
                .saturating_mul(total_segments as u64)
                .max(live_downloaded);
            self.state
                .estimated_total_bytes
                .store(projected_total, Ordering::Relaxed);
        }
        crate::bump_state_version();
    }

    fn on_segment_committed(
        &self,
        _worker_idx: u8,
        committed_segments: usize,
        total_segments: usize,
        total_written_bytes: u64,
    ) {
        if total_segments > 0 && committed_segments > 0 {
            let avg_seg_bytes = total_written_bytes / (committed_segments as u64);
            let projected_total = avg_seg_bytes
                .saturating_mul(total_segments as u64)
                .max(total_written_bytes);
            self.state
                .estimated_total_bytes
                .store(projected_total, Ordering::Relaxed);
            let mut task = self.state.task.write();
            task.total_bytes = projected_total;
            if let Some(first_file) = task.files.first_mut() {
                first_file.size_bytes = projected_total;
                first_file.downloaded_bytes = total_written_bytes;
            }
        }
        crate::bump_state_version();
    }
}


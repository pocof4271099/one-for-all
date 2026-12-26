use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use dashmap::mapref::entry::Entry as DashEntry;
use dashmap::DashMap;
use futures_util::future::join_all;
use log::{info, warn};
use parking_lot::{Mutex, RwLock};
use reqwest::header::{
    HeaderName, HeaderValue, ACCEPT_RANGES, CONTENT_LENGTH, CONTENT_RANGE, CONTENT_TYPE, ETAG,
    LAST_MODIFIED, USER_AGENT,
};
use reqwest::StatusCode;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use tokio::sync::{watch, Notify};
use url::Url;

use crate::hls_downloader::{is_hls_mime, is_hls_url, probe_hls_playlist};
use crate::integrity_engine::is_strong_etag;
use crate::models::{now_epoch_secs, AppSettings, DownloadProtocol};
use crate::youtube_innertube::{self, INNERTUBE_EXTRACTOR_NAME, WEBVIEW_DIRECT_EXTRACTOR_NAME};
use crate::network::{
    format_error_chain, is_poisoned_browser_header_name, is_socks5_auth_rejected_error,
    mark_tor_socks_auth_rejected, resolve_client_hints_for_ua, resolve_user_agent_for_url,
    strip_poisoned_browser_headers, NetworkError, NetworkManager,
};
use crate::protocols::{parse_ed2k_uri, run_supervised_tool, ProtocolError};
pub use crate::storage::{resolve_display_extension, resolve_display_extension_with_size};
use crate::storage::{
    enforce_preserved_extension, extension_to_canonical_mime, map_mime_to_extension,
    normalize_extension, sniff_extension_from_magic_bytes,
};

/// 30-minute TTL for parsed YouTube metadata (validating stream `expire=` > `now + 120s`
/// so revisiting a video or tapping Download resolves in 0ms).
const YTDLP_CACHE_TTL: Duration = Duration::from_secs(30 * 60);
const YOUTUBE_CACHE_EXPIRE_MARGIN_SECS: u64 = 120;
/// 10-minute TTL for direct HTTP/HTTPS/`.onion` probe metadata (eliminates double-fetching on Download).
const DIRECT_PROBE_TTL: Duration = Duration::from_secs(10 * 60);
const MAX_YTDLP_CACHE_ENTRIES: usize = 64;
const MAX_DIRECT_PROBE_ENTRIES: usize = 128;
/// Cooldown after a video's InnerTube stream URL returns HTTP 403/410 so retries go straight to yt-dlp.
const INNERTUBE_403_COOLDOWN: Duration = Duration::from_secs(5 * 60);
/// Total cancelable dwell time before spawning heavy Python `yt-dlp` on speculative (`pinned=false`) prewarms.
const SPECULATIVE_YTDLP_DEBOUNCE_MS: u64 = 2500;
/// Maximum Phase 2 wait for a late PlayCore/WebView `poToken` on speculative (`pinned=false`) prewarms.
const POT_LATE_WAIT_UNPINNED_MS: u64 = 1600;
/// Maximum Phase 2 wait for a late `poToken` on pinned downloads ONLY while WebView is actively loading the same video.
const POT_LATE_WAIT_PINNED_MS: u64 = 900;
/// Realistic probe timeouts: cold Tor v3 rendezvous circuits need up to 30s; clearnet answers within 10s.
const UNIVERSAL_PROBE_TIMEOUT_ONION: Duration = Duration::from_secs(30);
const UNIVERSAL_PROBE_TIMEOUT_CLEARNET: Duration = Duration::from_secs(10);
/// Up to 2 automatic `.onion` probe attempts (rotating `circuit_epoch` on timeout/SOCKS errors).
const ONION_PROBE_MAX_ATTEMPTS: u32 = 2;
/// Maximum initial payload bytes sniffed for magic-byte & manifest classification.
const UNIVERSAL_SNIFF_BODY_MAX_BYTES: usize = 64 * 1024;
/// Maximum HTML bytes scanned natively for `<meta refresh>`, `<video>`, `<audio>`, `<source>`, og:video, JSON-LD, and links.
const UNIVERSAL_HTML_SCAN_MAX_BYTES: usize = 512 * 1024;
/// Modern Chrome Mobile UA used on Pass 3 anti-hotlink 401/403 retry when no custom UA was given.
const CHROME_MOBILE_FALLBACK_UA: &str =
    "Mozilla/5.0 (Linux; Android 16; Pixel 9 Pro) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.6998.135 Mobile Safari/537.36";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SniffedMediaInput {
    pub url: String,
    #[serde(default)]
    pub mime_type: Option<String>,
    #[serde(default)]
    pub referer: Option<String>,
    #[serde(default)]
    pub origin: Option<String>,
    #[serde(default)]
    pub cookie: Option<String>,
    #[serde(default)]
    pub user_agent: Option<String>,
    #[serde(default)]
    pub video_id: Option<String>,
    #[serde(default)]
    pub hls_manifest_url: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MediaStreamFormat {
    pub itag: Option<u32>,
    #[serde(default)]
    pub video_format_id: Option<String>,
    #[serde(default)]
    pub audio_format_id: Option<String>,
    pub url: String,
    #[serde(default)]
    pub video_url: Option<String>,
    pub audio_url: Option<String>,
    #[serde(default)]
    pub paired_audio_url: Option<String>,
    #[serde(default)]
    pub paired_audio_mime: Option<String>,
    #[serde(default)]
    pub paired_audio_bytes: u64,
    pub mime_type: String,
    pub container: String,
    #[serde(default)]
    pub container_ext: String,
    #[serde(default)]
    pub extension: String,
    pub quality_label: String,
    pub width: Option<u32>,
    pub height: Option<u32>,
    pub fps: Option<u32>,
    pub bitrate_bps: u64,
    pub content_length_bytes: u64,
    #[serde(default)]
    pub total_bytes: u64,
    pub size_mb: f64,
    pub is_progressive: bool,
    pub has_video: bool,
    pub has_audio: bool,
    pub needs_ffmpeg_mux: bool,
    #[serde(default)]
    pub is_hls: bool,
    #[serde(default = "default_stream_protocol")]
    pub protocol: String,
    pub codec: Option<String>,
    #[serde(default)]
    pub required_headers: HashMap<String, String>,
    #[serde(default)]
    pub http_headers_json: String,
    #[serde(default)]
    pub webpage_url: Option<String>,
    #[serde(default)]
    pub is_capped_fallback: bool,
    #[serde(default)]
    pub needs_ytdlp_url_resolve: bool,
}

fn default_stream_protocol() -> String {
    "http".to_string()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MediaFetchResult {
    pub source_url: String,
    pub extractor: String,
    pub video_id: Option<String>,
    pub title: String,
    pub author: Option<String>,
    pub thumbnail_url: Option<String>,
    pub duration_secs: u64,
    #[serde(default)]
    pub extension: String,
    #[serde(default)]
    pub total_bytes: u64,
    pub progressive_streams: Vec<MediaStreamFormat>,
    pub adaptive_video_streams: Vec<MediaStreamFormat>,
    pub adaptive_audio_streams: Vec<MediaStreamFormat>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UrlProbeResult {
    pub ok: bool,
    pub is_media_page: bool,
    pub title: String,
    pub filename: String,
    pub base_name: String,
    pub extension: String,
    pub mime_type: String,
    pub total_bytes: u64,
    pub supports_range: bool,
    pub resolved_url: String,
    #[serde(default)]
    pub formats: Vec<MediaStreamFormat>,
    #[serde(default)]
    pub error: Option<String>,
}

/// Cached direct HTTP/HTTPS/`.onion` probe metadata (5-minute TTL) shared between
/// `probe_download_url` and `SegmentEngine` so clicking Download skips duplicate HEAD/206 probes.
#[derive(Debug, Clone)]
pub struct ProbedDownloadInfo {
    pub original_url: String,
    pub resolved_url: String,
    pub filename: String,
    pub extension: String,
    pub mime_type: String,
    pub total_bytes: u64,
    pub supports_range: bool,
    pub etag: Option<String>,
    pub last_modified: Option<String>,
    pub probed_at: Instant,
}

/// Cached parsed `yt-dlp` YouTube metadata (10-minute TTL) keyed by BOTH `video_id` and `source_url`.
#[derive(Debug, Clone)]
pub struct CachedProbe {
    pub result: MediaFetchResult,
    pub cached_at: Instant,
}

#[derive(Debug, Clone)]
pub struct CachedInnerTube {
    pub result: MediaFetchResult,
    pub expires_at_epoch_secs: u64,
    pub client_name: String,
}

/// Lookup context associating a direct stream URL with its YouTube `webpage_url` and `format_id`
/// so `SegmentEngine` can seamlessly fall back to `yt-dlp` if direct HTTP encounters HTTP 403/410.
#[derive(Debug, Clone)]
pub struct YtDlpStreamContext {
    pub video_id: String,
    pub webpage_url: String,
    pub format_id: String,
    pub is_audio: bool,
    pub is_hls_or_dash: bool,
    pub protocol: String,
    pub total_bytes: u64,
    pub headers: HashMap<String, String>,
    pub cached_at: Instant,
}

type YtInflightRx = watch::Receiver<Option<Result<MediaFetchResult, String>>>;
type YtInflightTx = watch::Sender<Option<Result<MediaFetchResult, String>>>;

/// RAII single-flight cleanup guard ensuring `inflight_yt_fetches` never leaks a stale entry
/// and any coalesced waiters are always notified even on panic or async cancellation.
struct InflightYtGuard<'a> {
    map: &'a DashMap<String, YtInflightRx>,
    key: String,
    tx: Option<YtInflightTx>,
}

impl<'a> InflightYtGuard<'a> {
    fn finish(mut self, outcome: Result<MediaFetchResult, String>) {
        self.map.remove(&self.key);
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(Some(outcome));
        }
    }
}

impl Drop for InflightYtGuard<'_> {
    fn drop(&mut self) {
        self.map.remove(&self.key);
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(Some(Err(
                "In-flight YouTube metadata extraction was interrupted".to_string(),
            )));
        }
    }
}

type UniversalProbeInflightRx = watch::Receiver<Option<UrlProbeResult>>;
type UniversalProbeInflightTx = watch::Sender<Option<UrlProbeResult>>;

/// RAII single-flight cleanup guard ensuring `inflight_universal_probes` never leaks a stale entry
/// and duplicate callers waiting on the same cold Tor `.onion` or clearnet URL are always woken.
struct InflightUniversalProbeGuard<'a> {
    map: &'a DashMap<String, UniversalProbeInflightRx>,
    key: String,
    tx: Option<UniversalProbeInflightTx>,
}

impl<'a> InflightUniversalProbeGuard<'a> {
    fn finish(mut self, outcome: UrlProbeResult) {
        self.map.remove(&self.key);
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(Some(outcome));
        }
    }
}

impl Drop for InflightUniversalProbeGuard<'_> {
    fn drop(&mut self) {
        self.map.remove(&self.key);
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(None);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProbeRequestMode {
    RangeGet { end_inclusive: u64 },
    PlainGet,
    Head,
}

#[inline]
fn is_onion_probe_host(url_str: &str) -> bool {
    Url::parse(url_str.trim())
        .ok()
        .is_some_and(|u| {
            u.host_str().is_some_and(|h| {
                let norm = h.trim_end_matches('.').to_ascii_lowercase();
                norm.ends_with(".onion") && norm.len() > ".onion".len()
            })
        })
}

/// Truncates verbose URLs (such as 1,000-character base64 `?load=...` tokens) to `<= 120` chars.
pub fn truncate_url_for_log(url: &str) -> String {
    const MAX_LOG_URL_CHARS: usize = 120;
    let trimmed = url.trim();
    if trimmed.chars().count() <= MAX_LOG_URL_CHARS {
        return trimmed.to_string();
    }
    if let Some((base, query)) = trimmed.split_once('?') {
        let base_len = base.chars().count();
        if base_len + 4 <= MAX_LOG_URL_CHARS {
            let remaining = MAX_LOG_URL_CHARS.saturating_sub(base_len + 4);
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

/// RAII guard tracking the active embedded `yt-dlp` subprocess ID for a video so fast
/// PO-token InnerTube resolution can cancel a slow background `yt-dlp` invocation cleanly.
struct InflightYtDlpProcGuard<'a> {
    map: &'a DashMap<String, String>,
    key: String,
    proc_id: String,
}

impl Drop for InflightYtDlpProcGuard<'_> {
    fn drop(&mut self) {
        let should_remove = self
            .map
            .get(&self.key)
            .is_some_and(|v| v.as_str() == self.proc_id.as_str());
        if should_remove {
            self.map.remove(&self.key);
        }
    }
}

pub fn is_ytdlp_cancelled_error(msg: &str) -> bool {
    let lower = msg.trim().to_ascii_lowercase();
    lower == "__ytdlp_cancelled__"
        || lower.contains("__ytdlp_cancelled__")
        || lower.contains("cancelled")
        || lower.contains("canceledexception")
        || lower.contains("interruptedioexception")
}

fn has_direct_usable_youtube_streams(res: &MediaFetchResult) -> bool {
    if !res.adaptive_video_streams.is_empty() {
        let has_direct_adaptive_video = res.adaptive_video_streams.iter().any(|f| {
            !f.needs_ytdlp_url_resolve
                && !is_ytdlp_resolve_uri(&f.url)
                && is_googlevideo_url(&f.url)
        });
        let has_direct_audio = res.adaptive_audio_streams.iter().any(|f| {
            !f.needs_ytdlp_url_resolve
                && !is_ytdlp_resolve_uri(&f.url)
                && is_googlevideo_url(&f.url)
        });
        return has_direct_adaptive_video && has_direct_audio;
    }
    res.progressive_streams.iter().any(|f| {
        !f.needs_ytdlp_url_resolve
            && !is_ytdlp_resolve_uri(&f.url)
            && is_googlevideo_url(&f.url)
            && f.has_audio
    })
}

/// Validates that cached direct `googlevideo.com` URLs still have `expire > now + 120s`.
/// Returns `true` when no `expire=` parameter is present (e.g. non-direct preview entries).
fn has_fresh_youtube_stream_expiry(res: &MediaFetchResult, now_secs: u64) -> bool {
    let min_allowed = now_secs.saturating_add(YOUTUBE_CACHE_EXPIRE_MARGIN_SECS);
    for fmt in res
        .adaptive_video_streams
        .iter()
        .chain(res.progressive_streams.iter())
        .chain(res.adaptive_audio_streams.iter())
    {
        if !is_googlevideo_url(&fmt.url) {
            continue;
        }
        if let Some(exp) = youtube_innertube::extract_url_expire_epoch(&fmt.url) {
            if exp <= min_allowed {
                return false;
            }
        }
    }
    true
}

/// Ref-counted RAII guard keeping an active download's YouTube video ID pinned so rapid browser
/// tab switches never cancel or preempt signed-URL resolution needed by an active DownloadTask.
/// Synchronizes `0 -> 1` (and coalesced in-flight promotion) and `1 -> 0` transitions across JNI
/// into `YtDlpEngineBridge` and wakes any pending speculative 500ms debounce immediately.
struct YtDlpPinGuard<'a> {
    map: &'a Mutex<HashMap<String, usize>>,
    key: String,
    raw_vid: Option<String>,
}

impl<'a> YtDlpPinGuard<'a> {
    fn pin(
        map: &'a Mutex<HashMap<String, usize>>,
        notifies: &'a DashMap<String, Arc<Notify>>,
        vid: Option<&str>,
        fallback_url: &str,
    ) -> Self {
        let raw_vid = vid
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        let key = raw_vid
            .as_deref()
            .map(|v| format!("yt:{v}"))
            .unwrap_or_else(|| normalize_cache_key(fallback_url));
        let count = if !key.is_empty() {
            let mut guard = map.lock();
            let entry = guard.entry(key.clone()).or_insert(0);
            *entry += 1;
            *entry
        } else {
            0
        };
        // Wake any pending 500ms speculative debounce immediately without holding locks.
        if !key.is_empty() {
            if let Some(notify) = notifies.get(&key) {
                notify.notify_waiters();
            }
        }
        // Transition 0 -> 1 only: avoids duplicate nested JNI pin calls & log spam.
        if count == 1 {
            if let Some(ref v) = raw_vid {
                crate::set_ytdlp_video_pinned_from_native(v, true);
                info!("Pinned YouTube video '{}' for active download (refs=1)", v);
            }
        }
        Self { map, key, raw_vid }
    }
}

impl Drop for YtDlpPinGuard<'_> {
    fn drop(&mut self) {
        let transitioned_to_unpinned = if !self.key.is_empty() {
            let mut guard = self.map.lock();
            match guard.get_mut(&self.key) {
                Some(entry) if *entry <= 1 => {
                    guard.remove(&self.key);
                    true
                }
                Some(entry) => {
                    *entry -= 1;
                    false
                }
                None => false,
            }
        } else {
            false
        };
        if transitioned_to_unpinned {
            if let Some(ref v) = self.raw_vid {
                crate::set_ytdlp_video_pinned_from_native(v, false);
                info!(
                    "Unpinned YouTube video '{}' after active download resolution completed",
                    v
                );
            }
        }
    }
}

pub struct MediaFetcher {
    network: Arc<NetworkManager>,
    tools_dir: PathBuf,
    /// 10-minute TTL `yt-dlp` parsed YouTube metadata cache keyed by `video_id` AND `source_url`.
    probed_metadata_cache: DashMap<String, CachedProbe>,
    /// Sub-millisecond instant preview cache populated from live Chromium `ytInitialPlayerResponse`
    /// while background `yt-dlp` resolves signed high-speed stream URLs.
    browser_preview_cache: DashMap<String, CachedProbe>,
    /// Single-flight coalescing table keyed by canonical `yt:<video_id>` (or normalized URL) so
    /// concurrent browser/FAB/paste probes share ONE embedded `yt-dlp` invocation instead of
    /// spawning overlapping processes that kill each other mid-flight.
    inflight_yt_fetches: DashMap<String, YtInflightRx>,
    /// Per-video pure-Rust InnerTube cache keyed by `yt:<video_id>` with expiry derived from the
    /// earliest stream `expire=` query parameter minus a 120s safety margin.
    innertube_cache: DashMap<String, CachedInnerTube>,
    /// Single-flight coalescing table for pure-Rust InnerTube requests keyed by `yt:<video_id>`.
    inflight_innertube: DashMap<String, YtInflightRx>,
    /// Short cooldown map for videos whose InnerTube stream returned HTTP 403/410 so recovery
    /// routes directly to pinned `yt-dlp` (Strategy 0) without repeating the failing InnerTube URL.
    innertube_blocked_vids: DashMap<String, Instant>,
    /// Active embedded `yt-dlp` subprocess IDs keyed by `yt:<video_id>` for clean cancellation
    /// when a newly captured WebView `poToken` allows fast InnerTube to win the race.
    inflight_ytdlp_procs: DashMap<String, String>,
    /// Per-video wake-up signals so download pinning, user sheet taps, or video supersession
    /// wake a 500ms debounced speculative fetch immediately with 0ms remaining delay.
    yt_wakeup_notifies: DashMap<String, Arc<Notify>>,
    /// Keys explicitly requested by the user (quality sheet / retry) so a debounced speculative
    /// fetch for the same video wakes immediately even before a download pins it.
    yt_urgent_keys: DashMap<String, ()>,
    /// 10-minute TTL reverse index from direct stream URL -> `(video_id, webpage_url, format_id, is_audio)`.
    stream_context_cache: DashMap<String, YtDlpStreamContext>,
    /// 10-minute TTL direct HTTP/HTTPS/`.onion` probe cache keyed by original & resolved URL.
    direct_probe_cache: DashMap<String, ProbedDownloadInfo>,
    /// Single-flight coalescing table for universal HTTP/HTTPS/`.onion` probes keyed by normalized
    /// URL so concurrent UI/WebView triggers share one Tor circuit instead of opening competing ones.
    inflight_universal_probes: DashMap<String, UniversalProbeInflightRx>,
    /// Current foreground browser YouTube video ID (protected by `active_fetch_gen` against stale escalation).
    active_yt_vid: RwLock<Option<String>>,
    /// Ref-counted map of YouTube video keys pinned by active DownloadTasks / coalesced waiters.
    pinned_download_vids: Mutex<HashMap<String, usize>>,
    /// Generation token incremented on `cancel_active_youtube_fetch` / video navigation so superseded fetches abort cleanly.
    active_fetch_gen: AtomicU64,
}

impl MediaFetcher {
    pub fn new(network: Arc<NetworkManager>, tools_dir: &Path) -> Arc<Self> {
        youtube_innertube::register_tools_dir(tools_dir);
        Arc::new(Self {
            network,
            tools_dir: tools_dir.to_path_buf(),
            probed_metadata_cache: DashMap::new(),
            browser_preview_cache: DashMap::new(),
            inflight_yt_fetches: DashMap::new(),
            innertube_cache: DashMap::new(),
            inflight_innertube: DashMap::new(),
            innertube_blocked_vids: DashMap::new(),
            inflight_ytdlp_procs: DashMap::new(),
            yt_wakeup_notifies: DashMap::new(),
            yt_urgent_keys: DashMap::new(),
            stream_context_cache: DashMap::new(),
            direct_probe_cache: DashMap::new(),
            inflight_universal_probes: DashMap::new(),
            active_yt_vid: RwLock::new(None),
            pinned_download_vids: Mutex::new(HashMap::new()),
            active_fetch_gen: AtomicU64::new(1),
        })
    }

    pub fn has_ffmpeg_binary(&self) -> bool {
        let p = self.tools_dir.join("ffmpeg");
        p.exists() && p.is_file()
    }

    fn wakeup_notify_for(&self, key: &str) -> Arc<Notify> {
        if self.yt_wakeup_notifies.len() >= MAX_YTDLP_CACHE_ENTRIES {
            let pinned_snapshot: HashSet<String> =
                self.pinned_download_vids.lock().keys().cloned().collect();
            self.yt_wakeup_notifies
                .retain(|k, _| self.inflight_yt_fetches.contains_key(k) || pinned_snapshot.contains(k));
        }
        self.yt_wakeup_notifies
            .entry(key.to_string())
            .or_insert_with(|| Arc::new(Notify::new()))
            .clone()
    }

    fn notify_video_wakeup(&self, vid: Option<&str>, fallback_url: &str, mark_urgent: bool) {
        let key = vid
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|v| format!("yt:{v}"))
            .unwrap_or_else(|| normalize_cache_key(fallback_url));
        if key.is_empty() {
            return;
        }
        if mark_urgent {
            if self.yt_urgent_keys.len() >= MAX_YTDLP_CACHE_ENTRIES {
                self.yt_urgent_keys.retain(|k, _| self.inflight_yt_fetches.contains_key(k));
            }
            self.yt_urgent_keys.insert(key.clone(), ());
        }
        if let Some(notify) = self.yt_wakeup_notifies.get(&key) {
            notify.notify_waiters();
        }
    }

    fn notify_all_wakeups(&self) {
        for entry in self.yt_wakeup_notifies.iter() {
            entry.value().notify_waiters();
        }
    }

    pub fn is_video_pinned(&self, vid: Option<&str>, fallback_url: &str) -> bool {
        let guard = self.pinned_download_vids.lock();
        if let Some(v) = vid.map(str::trim).filter(|s| !s.is_empty()) {
            if guard.contains_key(&format!("yt:{v}")) {
                return true;
            }
        }
        let norm = normalize_cache_key(fallback_url);
        !norm.is_empty() && guard.contains_key(&norm)
    }

    pub fn note_active_browser_video(&self, vid: Option<&str>) -> u64 {
        let next = vid
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        let changed_gen = {
            let mut guard = self.active_yt_vid.write();
            if *guard != next {
                *guard = next;
                Some(self.active_fetch_gen.fetch_add(1, Ordering::AcqRel) + 1)
            } else {
                None
            }
        };
        if let Some(next_gen) = changed_gen {
            self.notify_all_wakeups();
            return next_gen;
        }
        self.active_fetch_gen.load(Ordering::Acquire)
    }

    fn is_active_browser_video(&self, vid: &str) -> bool {
        let clean = vid.trim();
        if clean.is_empty() {
            return false;
        }
        self.active_yt_vid.read().as_deref() == Some(clean)
    }

    fn should_continue_yt_fetch(
        &self,
        vid: Option<&str>,
        fallback_url: &str,
        expected_gen: u64,
    ) -> bool {
        self.is_video_pinned(vid, fallback_url)
            || self.active_fetch_gen.load(Ordering::Acquire) == expected_gen
    }

    /// Cancels any superseded YouTube extraction generation (invoked on tab navigation/close).
    pub fn cancel_active_youtube_fetch(&self) {
        *self.active_yt_vid.write() = None;
        let next_gen = self.active_fetch_gen.fetch_add(1, Ordering::AcqRel) + 1;
        self.notify_all_wakeups();
        info!("Marked previous YouTube metadata fetch generation superseded (gen={next_gen})");
    }

    /// Looks up a 5-minute TTL cached direct HTTP/Tor probe result by either original or resolved URL.
    pub fn lookup_probed_metadata(&self, url: &str) -> Option<ProbedDownloadInfo> {
        let key = url.trim();
        if key.is_empty() {
            return None;
        }
        if let Some(entry) = self.direct_probe_cache.get(key) {
            if entry.probed_at.elapsed() <= DIRECT_PROBE_TTL {
                return Some(entry.clone());
            }
        }
        None
    }

    /// Stores a direct HTTP/Tor probe entry under both `original_url` and `resolved_url`.
    /// Never caches empty/failed probes (`total_bytes == 0 && extension.is_empty()`).
    pub fn store_probed_metadata(&self, info: ProbedDownloadInfo) {
        if info.total_bytes == 0 && info.extension.trim().is_empty() {
            return;
        }
        if self.direct_probe_cache.len() >= MAX_DIRECT_PROBE_ENTRIES {
            let now = Instant::now();
            self.direct_probe_cache
                .retain(|_, v| now.duration_since(v.probed_at) <= DIRECT_PROBE_TTL);
            if self.direct_probe_cache.len() >= MAX_DIRECT_PROBE_ENTRIES {
                self.direct_probe_cache.clear();
            }
        }
        let orig = info.original_url.trim().to_string();
        let resolved = info.resolved_url.trim().to_string();
        if !orig.is_empty() {
            self.direct_probe_cache.insert(orig, info.clone());
        }
        if !resolved.is_empty() {
            self.direct_probe_cache.insert(resolved, info);
        }
    }

    /// Removes any stale cached YouTube probe entry so a user Retry always runs fresh.
    pub fn evict_cached_ytdlp(&self, page_url: &str, canonical_url: &str, video_id: Option<&str>) {
        let p_key = normalize_cache_key(page_url);
        if !p_key.is_empty() {
            self.probed_metadata_cache.remove(&p_key);
        }
        let c_key = normalize_cache_key(canonical_url);
        if !c_key.is_empty() {
            self.probed_metadata_cache.remove(&c_key);
        }
        if let Some(vid) = video_id.filter(|v| !v.trim().is_empty()) {
            self.probed_metadata_cache.remove(&format!("yt:{vid}"));
        }
    }

    fn is_innertube_blocked(&self, video_id: &str) -> bool {
        let key = format!("yt:{}", video_id.trim());
        if let Some(blocked_at) = self.innertube_blocked_vids.get(&key) {
            if blocked_at.elapsed() < INNERTUBE_403_COOLDOWN {
                return true;
            }
            drop(blocked_at);
            self.innertube_blocked_vids.remove(&key);
        }
        false
    }

    /// Looks up a fresh (unexpired, non-blocked) pure-Rust InnerTube entry by `video_id` or URL.
    pub fn lookup_cached_innertube(&self, key: &str) -> Option<MediaFetchResult> {
        let vid = if is_valid_youtube_id(key.trim()) {
            key.trim().to_string()
        } else {
            extract_youtube_video_id(key)?
        };
        if self.is_innertube_blocked(&vid) {
            return None;
        }
        let cache_key = format!("yt:{vid}");
        let now = now_epoch_secs();
        if let Some(entry) = self.innertube_cache.get(&cache_key) {
            if now < entry.expires_at_epoch_secs
                && has_fresh_youtube_stream_expiry(&entry.result, now)
            {
                return Some(entry.result.clone());
            }
            drop(entry);
            self.innertube_cache.remove(&cache_key);
        }
        None
    }

    /// Evicts any InnerTube cache entry for a video (and strips `youtube-innertube` rows from
    /// `probed_metadata_cache`), placing the video on a short cooldown so subsequent recovery
    /// falls back directly to pinned `yt-dlp` (Strategy 0).
    pub fn evict_innertube_cache(&self, video_id: Option<&str>, fallback_url: &str) {
        let vid_opt = video_id
            .map(str::trim)
            .filter(|v| is_valid_youtube_id(v))
            .map(str::to_string)
            .or_else(|| extract_youtube_video_id(fallback_url));
        if let Some(ref vid) = vid_opt {
            let vk = format!("yt:{vid}");
            self.innertube_cache.remove(&vk);
            if self.innertube_blocked_vids.len() >= MAX_YTDLP_CACHE_ENTRIES {
                self.innertube_blocked_vids
                    .retain(|_, ts| ts.elapsed() < INNERTUBE_403_COOLDOWN);
            }
            self.innertube_blocked_vids
                .insert(vk.clone(), Instant::now());
            let canonical = format!("https://www.youtube.com/watch?v={vid}");
            for k in [vk, normalize_cache_key(&canonical), normalize_cache_key(fallback_url)] {
                if k.is_empty() {
                    continue;
                }
                let is_it = self
                    .probed_metadata_cache
                    .get(&k)
                    .is_some_and(|e| {
                        e.result.extractor == INNERTUBE_EXTRACTOR_NAME
                            || e.result.extractor == WEBVIEW_DIRECT_EXTRACTOR_NAME
                    });
                if is_it {
                    self.probed_metadata_cache.remove(&k);
                }
            }
        }
    }

    /// Returns `true` when `url` matches a stream currently cached from pure-Rust InnerTube.
    pub fn is_innertube_stream_url(&self, video_id: Option<&str>, url: &str) -> bool {
        let clean = strip_gvs_transient_params(url);
        let vid_opt = video_id
            .map(str::trim)
            .filter(|v| is_valid_youtube_id(v))
            .map(str::to_string)
            .or_else(|| self.lookup_video_id_for_url(url));
        let Some(vid) = vid_opt else {
            return false;
        };
        let vk = format!("yt:{vid}");
        if let Some(entry) = self.innertube_cache.get(&vk) {
            let r = &entry.result;
            let matched = r
                .adaptive_video_streams
                .iter()
                .chain(r.progressive_streams.iter())
                .chain(r.adaptive_audio_streams.iter())
                .any(|f| {
                    strip_gvs_transient_params(&f.url) == clean
                        || f.audio_url
                            .as_deref()
                            .is_some_and(|u| strip_gvs_transient_params(u) == clean)
                        || f.paired_audio_url
                            .as_deref()
                            .is_some_and(|u| strip_gvs_transient_params(u) == clean)
                });
            if matched {
                return true;
            }
        }
        false
    }

    /// Cancels any active embedded `yt-dlp` metadata subprocess for `video_id` and wakes waiters.
    pub fn cancel_inflight_ytdlp_for_video(&self, video_id: &str) {
        let clean_vid = video_id.trim();
        if !is_valid_youtube_id(clean_vid) {
            return;
        }
        let key = format!("yt:{clean_vid}");
        let canonical = format!("https://www.youtube.com/watch?v={clean_vid}");
        if let Some((_, proc_id)) = self.inflight_ytdlp_procs.remove(&key) {
            info!(
                "Cancelling slow in-flight yt-dlp subprocess '{}' for '{}' (PO-token InnerTube won)",
                proc_id, clean_vid
            );
            let _ = crate::cancel_ytdlp_download_from_native(&proc_id);
        }
        self.notify_video_wakeup(Some(clean_vid), &canonical, false);
    }

    /// Ingests a live `googlevideo.com/videoplayback` URL directly from Chromium playback.
    /// When a new non-empty `poToken` arrives for a video whose InnerTube previously failed
    /// without a PO token, immediately clears cooldown and re-runs fast InnerTube + 1 MiB
    /// preflight; on success, cancels any slow in-flight `yt-dlp` subprocess for that video.
    /// Returns `1` if a new `poToken` was captured, or `0` otherwise.
    pub fn on_live_youtube_stream_ingested(
        self: &Arc<Self>,
        video_id: &str,
        stream_url: &str,
        user_agent: &str,
        rt_handle: Option<&tokio::runtime::Handle>,
    ) -> i32 {
        let outcome = youtube_innertube::ingest_live_youtube_stream(video_id, stream_url, user_agent);
        if !outcome.captured_new_pot {
            return 0;
        }
        let clean_vid = video_id.trim();
        if !is_valid_youtube_id(clean_vid) {
            return 1;
        }
        let vk = format!("yt:{clean_vid}");
        let canonical = format!("https://www.youtube.com/watch?v={clean_vid}");
        let was_blocked = self.innertube_blocked_vids.remove(&vk).is_some();
        let has_cached_it = self.lookup_cached_innertube(clean_vid).is_some();
        let ytdlp_inflight = self.inflight_ytdlp_procs.contains_key(&vk)
            || self.inflight_yt_fetches.contains_key(&vk);
        self.notify_video_wakeup(Some(clean_vid), &canonical, false);
        let should_retrigger = !has_cached_it && (was_blocked || ytdlp_inflight);
        if should_retrigger {
            if let Some(handle) = rt_handle {
                let fetcher = Arc::clone(self);
                let vid_owned = clean_vid.to_string();
                info!(
                    "New WebView poToken arrived for '{}' (was_blocked={}, ytdlp_inflight={}); re-running fast InnerTube + 1 MiB preflight",
                    vid_owned, was_blocked, ytdlp_inflight
                );
                handle.spawn(async move {
                    if fetcher
                        .resolve_via_innertube_coalesced(&vid_owned, &canonical)
                        .await
                        .is_ok()
                    {
                        info!(
                            "Fast PO-token InnerTube succeeded for '{}'; cancelling in-flight yt-dlp subprocess",
                            vid_owned
                        );
                        fetcher.cancel_inflight_ytdlp_for_video(&vid_owned);
                    }
                });
            }
        }
        1
    }

    fn build_live_stream_format(
        entry: &youtube_innertube::LiveYoutubeStreamEntry,
        canonical_url: &str,
        is_audio: bool,
        session: &youtube_innertube::YoutubeSessionTokens,
    ) -> MediaStreamFormat {
        let mime_lower = entry.mime_type.to_ascii_lowercase();
        let is_webm = mime_lower.contains("webm")
            || matches!(entry.itag, 242..=248 | 249..=251 | 271 | 278 | 302 | 303 | 308 | 313 | 315 | 330..=337);
        let ext_no_dot = if is_audio {
            if is_webm { "webm" } else { "m4a" }
        } else if is_webm {
            "webm"
        } else {
            "mp4"
        };
        let ext_with_dot = format!(".{ext_no_dot}");
        let mime = if !entry.mime_type.trim().is_empty() {
            entry.mime_type.clone()
        } else if is_audio {
            if is_webm {
                "audio/webm".to_string()
            } else {
                "audio/mp4".to_string()
            }
        } else if is_webm {
            "video/webm".to_string()
        } else {
            "video/mp4".to_string()
        };

        let mut headers = HashMap::with_capacity(4);
        headers.insert("User-Agent".to_string(), entry.user_agent.clone());
        headers.insert("Accept".to_string(), "*/*".to_string());
        headers.insert("Accept-Encoding".to_string(), "identity".to_string());
        if let Some(ref cookie) = session.cookies {
            headers.insert("Cookie".to_string(), cookie.clone());
        }
        let headers_json = serde_json::to_string(&headers).unwrap_or_else(|_| "{}".to_string());
        let fid = entry.itag.to_string();
        let bytes = entry.content_length_bytes.max(extract_gvs_clen(&entry.clean_url).unwrap_or(0));
        let size_mb = if bytes > 0 {
            (bytes as f64) / (1024.0 * 1024.0)
        } else {
            0.0
        };

        MediaStreamFormat {
            itag: Some(entry.itag),
            video_format_id: (!is_audio).then(|| fid.clone()),
            audio_format_id: is_audio.then(|| fid.clone()),
            url: entry.clean_url.clone(),
            video_url: (!is_audio).then(|| entry.clean_url.clone()),
            audio_url: is_audio.then(|| entry.clean_url.clone()),
            paired_audio_url: None,
            paired_audio_mime: None,
            paired_audio_bytes: 0,
            mime_type: mime,
            container: ext_no_dot.to_string(),
            container_ext: ext_no_dot.to_string(),
            extension: ext_with_dot,
            quality_label: if is_audio {
                format!("Live Audio ({})", entry.itag)
            } else {
                format!("Live Video ({})", entry.itag)
            },
            width: None,
            height: None,
            fps: None,
            bitrate_bps: 0,
            content_length_bytes: bytes,
            total_bytes: bytes,
            size_mb,
            is_progressive: false,
            has_video: !is_audio,
            has_audio: is_audio,
            needs_ffmpeg_mux: false,
            is_hls: false,
            protocol: "https".to_string(),
            codec: None,
            required_headers: headers,
            http_headers_json: headers_json,
            webpage_url: Some(canonical_url.to_string()),
            is_capped_fallback: false,
            needs_ytdlp_url_resolve: false,
        }
    }

    /// Spawns a lightweight pure-Rust InnerTube background pre-warm (zero Python) when a new
    /// YouTube video is detected and neither cache nor an in-flight request exists.
    /// Shares the single-flight `inflight_yt_fetches` entry with `fetch_media_formats` so
    /// overlapping WebView prewarm + Watch hook calls NEVER run InnerTube or the 600ms
    /// `yt-dlp` debounce twice in parallel.
    pub fn prewarm_innertube_bg(
        self: &Arc<Self>,
        video_id: &str,
        webpage_url: &str,
        expected_gen: u64,
        rt_handle: &tokio::runtime::Handle,
    ) {
        let clean_vid = video_id.trim();
        if !is_valid_youtube_id(clean_vid) {
            return;
        }
        if self.lookup_cached_innertube(clean_vid).is_some()
            || self.lookup_cached_ytdlp_with_mode(clean_vid, true).is_some()
        {
            return;
        }
        let flight_key = format!("yt:{clean_vid}");
        if self.inflight_yt_fetches.contains_key(&flight_key)
            || self.inflight_innertube.contains_key(&flight_key)
        {
            return;
        }
        let fetcher = Arc::clone(self);
        let vid_owned = clean_vid.to_string();
        let wp_owned = webpage_url.trim().to_string();
        rt_handle.spawn(async move {
            let _ = fetcher
                .fetch_youtube_media_coalesced(&wp_owned, Some(vid_owned), expected_gen, true)
                .await;
        });
    }

    fn store_innertube_resolved(
        &self,
        clean_vid: &str,
        canonical_url: &str,
        alt_url: &str,
        resolved: youtube_innertube::InnerTubeResolved,
    ) -> MediaFetchResult {
        let flight_key = format!("yt:{clean_vid}");
        let now_secs = now_epoch_secs();
        if self.innertube_cache.len() >= MAX_YTDLP_CACHE_ENTRIES {
            self.innertube_cache
                .retain(|_, v| now_secs < v.expires_at_epoch_secs);
            if self.innertube_cache.len() >= MAX_YTDLP_CACHE_ENTRIES {
                self.innertube_cache.clear();
            }
        }
        let final_res = resolved.result;
        self.innertube_cache.insert(
            flight_key,
            CachedInnerTube {
                result: final_res.clone(),
                expires_at_epoch_secs: resolved.expires_at_epoch_secs,
                client_name: resolved.client_name.to_string(),
            },
        );
        // Populate general metadata cache + reverse URL context index so enqueue hits 0ms
        // and `ytdlp://resolve/...` placeholders are immediately replaced with verified URLs.
        self.cache_ytdlp_result(canonical_url, &final_res);
        if !alt_url.is_empty()
            && normalize_cache_key(alt_url) != normalize_cache_key(canonical_url)
        {
            self.cache_ytdlp_result(alt_url, &final_res);
        }
        self.notify_video_wakeup(Some(clean_vid), canonical_url, false);
        final_res
    }

    /// Single-flight coalesced pure-Rust InnerTube resolver (zero Python, ~250–450ms).
    /// Reuses the app's persistent clearnet HTTP/2 + TLS `reqwest::Client`.
    pub async fn resolve_via_innertube_coalesced(
        &self,
        video_id: &str,
        webpage_url: &str,
    ) -> Result<MediaFetchResult, String> {
        let clean_vid = video_id.trim();
        if !is_valid_youtube_id(clean_vid) {
            return Err(format!("Invalid YouTube video ID: '{clean_vid}'"));
        }
        if self.is_innertube_blocked(clean_vid) {
            return Err(format!(
                "InnerTube temporarily bypassed after 403 for '{clean_vid}'"
            ));
        }
        if let Some(cached) = self.lookup_cached_innertube(clean_vid) {
            return Ok(cached);
        }

        let canonical_url = format!("https://www.youtube.com/watch?v={clean_vid}");
        let flight_key = format!("yt:{clean_vid}");

        enum Role {
            Leader(YtInflightTx),
            Waiter(YtInflightRx),
        }

        let role = match self.inflight_innertube.entry(flight_key.clone()) {
            DashEntry::Occupied(occ) => Role::Waiter(occ.get().clone()),
            DashEntry::Vacant(vac) => {
                let (tx, rx) = watch::channel(None);
                vac.insert(rx);
                Role::Leader(tx)
            }
        };

        let tx = match role {
            Role::Waiter(mut rx) => loop {
                if let Some(outcome) = rx.borrow().clone() {
                    return outcome;
                }
                if rx.changed().await.is_err() {
                    return self
                        .lookup_cached_innertube(clean_vid)
                        .ok_or_else(|| "In-flight InnerTube resolution closed".to_string());
                }
            },
            Role::Leader(tx) => tx,
        };

        let guard = InflightYtGuard {
            map: &self.inflight_innertube,
            key: flight_key.clone(),
            tx: Some(tx),
        };

        // Double-check cache inside leader
        if let Some(cached) = self.lookup_cached_innertube(clean_vid) {
            guard.finish(Ok(cached.clone()));
            return Ok(cached);
        }

        let client = self.network.clearnet_client();
        match youtube_innertube::resolve_youtube_formats(&client, clean_vid, webpage_url).await {
            Ok(resolved) => {
                let final_res =
                    self.store_innertube_resolved(clean_vid, &canonical_url, webpage_url, resolved);
                guard.finish(Ok(final_res.clone()));
                Ok(final_res)
            }
            Err(err) => {
                let msg = err.to_string();
                let vk = format!("yt:{clean_vid}");
                if self.innertube_blocked_vids.len() >= MAX_YTDLP_CACHE_ENTRIES {
                    self.innertube_blocked_vids
                        .retain(|_, ts| ts.elapsed() < INNERTUBE_403_COOLDOWN);
                }
                self.innertube_blocked_vids.insert(vk, Instant::now());
                guard.finish(Err(msg.clone()));
                Err(msg)
            }
        }
    }

    /// Looks up cached `yt-dlp` or instant browser YouTube result by `video_id` or `source_url` (<1ms hit).
    pub fn lookup_cached_ytdlp(&self, key: &str) -> Option<MediaFetchResult> {
        self.lookup_cached_ytdlp_with_mode(key, false)
    }

    /// Looks up cached YouTube metadata; when `require_signed_ytdlp` is `true`, ignores browser
    /// `"youtube-instant"` entries so 403/410 recovery or `ytdlp://resolve` always gets `yt-dlp`
    /// signed stream URLs.
    fn lookup_cached_ytdlp_with_mode(
        &self,
        key: &str,
        require_signed_ytdlp: bool,
    ) -> Option<MediaFetchResult> {
        let normalized = normalize_cache_key(key);
        if normalized.is_empty() {
            return None;
        }
        let now_secs = now_epoch_secs();
        let is_signed_extractor = |ext: &str| {
            ext == "yt-dlp"
                || ext == INNERTUBE_EXTRACTOR_NAME
                || ext == WEBVIEW_DIRECT_EXTRACTOR_NAME
        };
        if let Some(entry) = self.probed_metadata_cache.get(&normalized) {
            if entry.cached_at.elapsed() <= YTDLP_CACHE_TTL
                && (!require_signed_ytdlp || is_signed_extractor(&entry.result.extractor))
                && has_fresh_youtube_stream_expiry(&entry.result, now_secs)
            {
                return Some(entry.result.clone());
            }
        }
        let vid_opt = extract_youtube_video_id(key).or_else(|| {
            let trimmed = key.trim();
            is_valid_youtube_id(trimmed).then(|| trimmed.to_string())
        });
        if let Some(vid) = vid_opt {
            let vid_key = format!("yt:{vid}");
            if let Some(entry) = self.probed_metadata_cache.get(&vid_key) {
                if entry.cached_at.elapsed() <= YTDLP_CACHE_TTL
                    && (!require_signed_ytdlp || is_signed_extractor(&entry.result.extractor))
                    && has_fresh_youtube_stream_expiry(&entry.result, now_secs)
                {
                    return Some(entry.result.clone());
                }
            }
        }
        None
    }

    /// Looks up the YouTube `video_id` associated with a direct stream URL or YouTube page URL.
    pub fn lookup_video_id_for_url(&self, url: &str) -> Option<String> {
        if let Some(vid) = extract_youtube_video_id(url) {
            return Some(vid);
        }
        let clean = strip_gvs_transient_params(url);
        if let Some(ctx) = self.stream_context_cache.get(&clean) {
            if ctx.cached_at.elapsed() <= YTDLP_CACHE_TTL {
                return Some(ctx.video_id.clone());
            }
        }
        if let Some(ctx) = self.stream_context_cache.get(url.trim()) {
            if ctx.cached_at.elapsed() <= YTDLP_CACHE_TTL {
                return Some(ctx.video_id.clone());
            }
        }
        None
    }

    /// Looks up full `yt-dlp` stream context (`webpage_url`, `format_id`, `is_audio`, `total_bytes`)
    /// for a direct stream URL so `SegmentEngine` skips redundant probes and can seamlessly fall back
    /// to `yt-dlp` on HTTP 403/410.
    pub fn lookup_ytdlp_stream_context(&self, url: &str) -> Option<YtDlpStreamContext> {
        let clean = strip_gvs_transient_params(url);
        if let Some(ctx) = self.stream_context_cache.get(&clean) {
            if ctx.cached_at.elapsed() <= YTDLP_CACHE_TTL {
                return Some(ctx.clone());
            }
        }
        if let Some(ctx) = self.stream_context_cache.get(url.trim()) {
            if ctx.cached_at.elapsed() <= YTDLP_CACHE_TTL {
                return Some(ctx.clone());
            }
        }
        None
    }

    /// Parses raw `yt-dlp --dump-single-json` output, stores it in the 10-minute TTL
    /// `probed_metadata_cache` keyed by BOTH `video_id` and `source_url` when full formats were
    /// extracted, indexes all stream URLs for zero-probe enqueue & `yt-dlp` fallback, and returns
    /// the structured `MediaFetchResult`.
    pub fn parse_and_cache_ytdlp_json(
        &self,
        source_url: &str,
        raw_json: &str,
    ) -> Result<MediaFetchResult, String> {
        let result = parse_ytdlp_info_json_with_strategy(source_url, raw_json, -1)?;
        self.cache_ytdlp_result(source_url, &result);
        Ok(result)
    }

    fn cache_ytdlp_result(&self, source_url: &str, result: &MediaFetchResult) {
        let total_formats = youtube_total_format_count(result);
        if total_formats == 0 {
            return;
        }
        let now = Instant::now();
        // Only insert into `probed_metadata_cache` when full formats (at least 1 adaptive video
        // stream or >= 2 distinct formats) were extracted so a partial 360p-only fallback never
        // blocks a retry from recovering full HD/4K qualities.
        if !result.adaptive_video_streams.is_empty() || total_formats >= 2 {
            if self.probed_metadata_cache.len() >= MAX_YTDLP_CACHE_ENTRIES {
                self.probed_metadata_cache
                    .retain(|_, v| now.duration_since(v.cached_at) <= YTDLP_CACHE_TTL);
                if self.probed_metadata_cache.len() >= MAX_YTDLP_CACHE_ENTRIES {
                    self.probed_metadata_cache.clear();
                }
            }

            let cached = CachedProbe {
                result: result.clone(),
                cached_at: now,
            };

            let src_key = normalize_cache_key(source_url);
            if !src_key.is_empty() {
                self.probed_metadata_cache.insert(src_key, cached.clone());
            }
            let res_src_key = normalize_cache_key(&result.source_url);
            if !res_src_key.is_empty() {
                self.probed_metadata_cache
                    .insert(res_src_key, cached.clone());
            }
            if let Some(ref vid) = result.video_id {
                let vid_key = format!("yt:{vid}");
                self.probed_metadata_cache.insert(vid_key, cached);
            }
        }

        self.index_ytdlp_stream_contexts(source_url, result, now);
    }

    fn index_ytdlp_stream_contexts(
        &self,
        source_url: &str,
        result: &MediaFetchResult,
        now: Instant,
    ) {
        if self.stream_context_cache.len() >= MAX_YTDLP_CACHE_ENTRIES * 16 {
            self.stream_context_cache
                .retain(|_, v| now.duration_since(v.cached_at) <= YTDLP_CACHE_TTL);
        }

        let vid = result
            .video_id
            .clone()
            .or_else(|| extract_youtube_video_id(source_url))
            .unwrap_or_default();
        let canonical_webpage = if !vid.is_empty() {
            format!("https://www.youtube.com/watch?v={vid}")
        } else {
            source_url.trim().to_string()
        };

        let audio_headers_by_url: HashMap<String, &HashMap<String, String>> = result
            .adaptive_audio_streams
            .iter()
            .filter(|a| !a.url.trim().is_empty() && !a.required_headers.is_empty())
            .map(|a| (strip_gvs_transient_params(&a.url), &a.required_headers))
            .collect();
        let audio_headers_by_fid: HashMap<&str, &HashMap<String, String>> = result
            .adaptive_audio_streams
            .iter()
            .filter_map(|a| {
                a.audio_format_id
                    .as_deref()
                    .filter(|fid| !fid.trim().is_empty() && !a.required_headers.is_empty())
                    .map(|fid| (fid, &a.required_headers))
            })
            .collect();

        let all_formats = result
            .adaptive_video_streams
            .iter()
            .chain(result.progressive_streams.iter())
            .chain(result.adaptive_audio_streams.iter());

        for fmt in all_formats {
            let webpage = fmt
                .webpage_url
                .clone()
                .filter(|s| !s.trim().is_empty())
                .unwrap_or_else(|| canonical_webpage.clone());

            // Index primary stream URL (video or audio-only), including `ytdlp://resolve/...` preview URIs
            if !fmt.url.trim().is_empty() {
                let is_resolve_placeholder =
                    fmt.needs_ytdlp_url_resolve || is_ytdlp_resolve_uri(&fmt.url);
                let is_audio_only = fmt.has_audio && !fmt.has_video;
                let format_id = if is_audio_only {
                    fmt.audio_format_id
                        .clone()
                        .or_else(|| fmt.video_format_id.clone())
                        .or_else(|| fmt.itag.map(|i| i.to_string()))
                        .unwrap_or_default()
                } else {
                    fmt.video_format_id
                        .clone()
                        .or_else(|| fmt.itag.map(|i| i.to_string()))
                        .unwrap_or_default()
                };
                let ctx = YtDlpStreamContext {
                    video_id: vid.clone(),
                    webpage_url: webpage.clone(),
                    format_id,
                    is_audio: is_audio_only,
                    is_hls_or_dash: fmt.is_hls || is_hls_or_dash_protocol(&fmt.protocol),
                    protocol: fmt.protocol.clone(),
                    total_bytes: fmt.content_length_bytes,
                    headers: fmt.required_headers.clone(),
                    cached_at: now,
                };
                let clean_u = strip_gvs_transient_params(&fmt.url);
                self.stream_context_cache.insert(clean_u, ctx.clone());
                self.stream_context_cache
                    .insert(fmt.url.trim().to_string(), ctx);

                if !is_resolve_placeholder
                    && fmt.content_length_bytes > 0
                    && !fmt.is_hls
                    && !is_hls_or_dash_protocol(&fmt.protocol)
                {
                    let track_ext = if !fmt.extension.is_empty() {
                        fmt.extension.clone()
                    } else {
                        let norm = normalize_extension(&fmt.container_ext);
                        if norm.is_empty() {
                            resolve_display_extension_with_size(
                                None,
                                &fmt.url,
                                Some(&fmt.mime_type),
                                fmt.content_length_bytes,
                            )
                        } else {
                            norm
                        }
                    };
                    let track_name = enforce_preserved_extension(
                        &sanitize_title_for_filename(&result.title),
                        &track_ext,
                    );
                    self.store_probed_metadata(ProbedDownloadInfo {
                        original_url: fmt.url.clone(),
                        resolved_url: fmt.url.clone(),
                        filename: track_name,
                        extension: track_ext,
                        mime_type: fmt.mime_type.clone(),
                        total_bytes: fmt.content_length_bytes,
                        supports_range: true,
                        etag: None,
                        last_modified: None,
                        probed_at: now,
                    });
                }
            }

            // Index paired audio stream URL if present
            if let Some(ref audio_u) = fmt.paired_audio_url.as_ref().or(fmt.audio_url.as_ref()) {
                let trimmed_audio = audio_u.trim();
                if !trimmed_audio.is_empty() {
                    let audio_fid = fmt
                        .audio_format_id
                        .clone()
                        .or_else(|| extract_gvs_itag(trimmed_audio).map(|i| i.to_string()))
                        .unwrap_or_else(|| "bestaudio".to_string());
                    let audio_is_hls = is_sabr_or_youtube_hls_url(trimmed_audio, DownloadProtocol::YouTube);
                    let clean_au = strip_gvs_transient_params(trimmed_audio);
                    let audio_headers = audio_headers_by_url
                        .get(&clean_au)
                        .or_else(|| audio_headers_by_fid.get(audio_fid.as_str()))
                        .map(|h| (*h).clone())
                        .unwrap_or_else(|| fmt.required_headers.clone());
                    let audio_ctx = YtDlpStreamContext {
                        video_id: vid.clone(),
                        webpage_url: webpage.clone(),
                        format_id: audio_fid,
                        is_audio: true,
                        is_hls_or_dash: audio_is_hls,
                        protocol: if audio_is_hls {
                            "m3u8_native".to_string()
                        } else {
                            "https".to_string()
                        },
                        total_bytes: fmt.paired_audio_bytes,
                        headers: audio_headers,
                        cached_at: now,
                    };
                    self.stream_context_cache.insert(clean_au, audio_ctx.clone());
                    self.stream_context_cache
                        .insert(trimmed_audio.to_string(), audio_ctx);

                    if !is_ytdlp_resolve_uri(trimmed_audio) && fmt.paired_audio_bytes > 0 {
                        let audio_mime = fmt
                            .paired_audio_mime
                            .clone()
                            .unwrap_or_else(|| "audio/mp4".to_string());
                        let audio_ext_resolved = resolve_display_extension_with_size(
                            None,
                            trimmed_audio,
                            Some(&audio_mime),
                            fmt.paired_audio_bytes,
                        );
                        let audio_ext = if audio_ext_resolved.is_empty() {
                            ".m4a".to_string()
                        } else {
                            audio_ext_resolved
                        };
                        let audio_name = enforce_preserved_extension(
                            &sanitize_title_for_filename(&result.title),
                            &audio_ext,
                        );
                        self.store_probed_metadata(ProbedDownloadInfo {
                            original_url: trimmed_audio.to_string(),
                            resolved_url: trimmed_audio.to_string(),
                            filename: audio_name,
                            extension: audio_ext,
                            mime_type: audio_mime,
                            total_bytes: fmt.paired_audio_bytes,
                            supports_range: true,
                            etag: None,
                            last_modified: None,
                            probed_at: now,
                        });
                    }
                }
            }
        }
    }

    /// Instantly parses Chromium WebView's live `ytInitialPlayerResponse` JSON (< 5ms in Rust),
    /// caches it in `browser_preview_cache` (and in `probed_metadata_cache` directly when
    /// unciphered GVS stream URLs are already present, avoiding unnecessary `yt-dlp` spawns),
    /// indexes all stream contexts, and ONLY spawns background `yt-dlp` resolution when
    /// streams require `ytdlp://resolve/<vid>/<format_id>` signature decryption.
    pub fn ingest_browser_player_json(
        self: &Arc<Self>,
        video_id: &str,
        webpage_url: &str,
        raw_json: &str,
        rt_handle: &tokio::runtime::Handle,
    ) -> Result<MediaFetchResult, String> {
        let clean_vid = video_id.trim();
        let canonical_url = if is_valid_youtube_id(clean_vid) {
            format!("https://www.youtube.com/watch?v={clean_vid}")
        } else {
            webpage_url.trim().to_string()
        };

        // If full signed yt-dlp metadata is already cached for this video, mark it active
        // (superseding any previous tab's background probe) and return it directly!
        if let Some(cached_ytdlp) = self
            .lookup_cached_ytdlp_with_mode(&canonical_url, true)
            .or_else(|| self.lookup_cached_ytdlp_with_mode(webpage_url, true))
        {
            let active_vid = cached_ytdlp
                .video_id
                .clone()
                .or_else(|| is_valid_youtube_id(clean_vid).then(|| clean_vid.to_string()))
                .or_else(|| extract_youtube_video_id(webpage_url));
            self.note_active_browser_video(active_vid.as_deref());
            return Ok(cached_ytdlp);
        }

        let preview = parse_browser_player_response_json(clean_vid, webpage_url, raw_json)?;
        let expected_gen = self.note_active_browser_video(preview.video_id.as_deref());
        let target_vid_for_wv = preview
            .video_id
            .as_deref()
            .filter(|v| is_valid_youtube_id(v))
            .or_else(|| is_valid_youtube_id(clean_vid).then_some(clean_vid));
        let got_rich_wv_hints = target_vid_for_wv
            .is_some_and(|vid| youtube_innertube::store_webview_player_payload(vid, &canonical_url, raw_json));
        let now = Instant::now();
        if self.browser_preview_cache.len() >= MAX_YTDLP_CACHE_ENTRIES {
            self.browser_preview_cache
                .retain(|_, v| now.duration_since(v.cached_at) <= YTDLP_CACHE_TTL);
            if self.browser_preview_cache.len() >= MAX_YTDLP_CACHE_ENTRIES {
                self.browser_preview_cache.clear();
            }
        }
        let cached = CachedProbe {
            result: preview.clone(),
            cached_at: now,
        };
        if let Some(ref vid) = preview.video_id {
            self.browser_preview_cache
                .insert(format!("yt:{vid}"), cached.clone());
        }
        let key = normalize_cache_key(&canonical_url);
        if !key.is_empty() {
            self.browser_preview_cache.insert(key, cached);
        }

        if has_direct_usable_youtube_streams(&preview) {
            // Unciphered direct GVS URLs from WebView `playerResponse` are immediately downloadable
            // via 16-connection HTTP/1.1 without spawning CPython+QuickJS `yt-dlp`.
            self.cache_ytdlp_result(&canonical_url, &preview);
            if normalize_cache_key(webpage_url) != normalize_cache_key(&canonical_url) {
                self.cache_ytdlp_result(webpage_url, &preview);
            }
            // Wake any debounced speculative `fetch_media_formats` so it returns cached formats in 0ms.
            self.notify_video_wakeup(preview.video_id.as_deref(), &canonical_url, false);
            return Ok(preview);
        }

        self.index_ytdlp_stream_contexts(&canonical_url, &preview, now);

        // Streams lacked direct unciphered URLs -> immediately run Phase 0 WebView-Direct
        // `libqjs.so` decipher (`strategy=-12`, ~120ms) before InnerTube race instead of waiting 25–36s on yt-dlp.
        if let Some(ref vid) = preview.video_id {
            if got_rich_wv_hints || youtube_innertube::has_webview_player_payload(vid) {
                let vk = format!("yt:{vid}");
                self.innertube_blocked_vids.remove(&vk);
            }
            self.prewarm_innertube_bg(vid, &canonical_url, expected_gen, rt_handle);
        }

        Ok(preview)
    }

    /// 3-tier YouTube stream resolver:
    /// - Tier 0 (0ms): Return fresh cached pure-Rust InnerTube or `yt-dlp` direct format.
    /// - Tier 1 (~300ms): Run/await pure-Rust InnerTube (`ANDROID_VR` -> `IOS` -> `ANDROID`).
    /// - Tier 2 (Fallback): Pin `video_id` and run embedded `yt-dlp` (Strategy 0) ONLY if
    ///   InnerTube fails, lacks the requested format, or after a GVS URL returned HTTP 403/410.
    pub async fn await_resolved_youtube_format(
        &self,
        video_id: Option<&str>,
        webpage_url: Option<&str>,
        format_id: Option<&str>,
        is_audio: bool,
        hint_url: &str,
    ) -> Result<MediaStreamFormat, String> {
        let parsed_resolve = parse_ytdlp_resolve_uri(hint_url);
        let resolved_vid = video_id
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .or_else(|| parsed_resolve.as_ref().map(|(v, _)| v.clone()))
            .or_else(|| webpage_url.and_then(extract_youtube_video_id))
            .or_else(|| extract_youtube_video_id(hint_url));
        let target_format_id = format_id
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .or_else(|| parsed_resolve.as_ref().map(|(_, f)| f.clone()))
            .or_else(|| extract_gvs_itag(hint_url).map(|i| i.to_string()));
        let canonical_url = webpage_url
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .or_else(|| {
                resolved_vid
                    .as_deref()
                    .map(|vid| format!("https://www.youtube.com/watch?v={vid}"))
            })
            .ok_or_else(|| "Missing YouTube video URL for deferred resolution".to_string())?;

        let preview_hint = self.lookup_browser_preview(resolved_vid.as_deref(), &canonical_url);
        let hint_is_gvs = !is_ytdlp_resolve_uri(hint_url) && is_googlevideo_url(hint_url);
        let clean_hint_gvs = hint_is_gvs.then(|| strip_gvs_transient_params(hint_url));
        let hint_came_from_innertube =
            hint_is_gvs && self.is_innertube_stream_url(resolved_vid.as_deref(), hint_url);

        if hint_came_from_innertube {
            // An InnerTube-resolved GVS URL just hit HTTP 403/410 -> evict it and fall straight
            // through to Tier 2 pinned `yt-dlp` (Strategy 0).
            warn!(
                "InnerTube GVS URL hit HTTP 403/410 for vid={:?}; evicting InnerTube cache and escalating to yt-dlp",
                resolved_vid
            );
            self.evict_innertube_cache(resolved_vid.as_deref(), &canonical_url);
        }

        // Helper: accept a format only when it carries a direct non-placeholder URL that does NOT
        // repeat the exact `hint_url` that just returned HTTP 403/410.
        let pick_usable_direct = |res: &MediaFetchResult| -> Option<MediaStreamFormat> {
            let fmt = select_resolved_format(
                res,
                target_format_id.as_deref(),
                is_audio,
                preview_hint.as_ref(),
            )?;
            let selected_url = if is_audio {
                fmt.audio_url
                    .as_deref()
                    .or(fmt.paired_audio_url.as_deref())
                    .unwrap_or(&fmt.url)
            } else {
                &fmt.url
            };
            if fmt.needs_ytdlp_url_resolve || is_ytdlp_resolve_uri(selected_url) {
                return None;
            }
            if hint_is_gvs
                && clean_hint_gvs.as_deref() == Some(strip_gvs_transient_params(selected_url).as_str())
            {
                return None;
            }
            Some(fmt)
        };

        // --- Tier 0 (0ms): Live WebView Verified GVS Stream Cache (already signed + pot!) ---
        if let Some(ref vid) = resolved_vid {
            let target_itag = target_format_id
                .as_deref()
                .and_then(|s| s.split('-').next()?.parse::<u32>().ok());
            if let Some(live) =
                youtube_innertube::lookup_live_youtube_stream(vid, target_itag, is_audio)
            {
                let live_clean = strip_gvs_transient_params(&live.clean_url);
                let is_failed_hint =
                    hint_is_gvs && clean_hint_gvs.as_deref() == Some(live_clean.as_str());
                if is_failed_hint {
                    warn!(
                        "Live WebView GVS URL hit HTTP 403/410 for vid={} itag={}; evicting stale live entry",
                        vid, live.itag
                    );
                    youtube_innertube::clear_expired_live_stream(vid, Some(live.itag), &live_clean);
                } else {
                    let session = youtube_innertube::get_youtube_session(vid);
                    let fmt = Self::build_live_stream_format(&live, &canonical_url, is_audio, &session);
                    info!(
                        "Tier 0 Live WebView GVS cache hit for vid={} itag={} (audio={}, clen={})",
                        vid, live.itag, is_audio, fmt.content_length_bytes
                    );
                    return Ok(fmt);
                }
            }
        }

        // --- Tier 0 (0ms): fresh InnerTube cache or yt-dlp cache ---
        if !hint_came_from_innertube {
            if let Some(ref vid) = resolved_vid {
                if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                    if let Some(fmt) = pick_usable_direct(&cached_it) {
                        info!(
                            "Tier 0 InnerTube cache hit for vid={} fid={:?} (audio={})",
                            vid, target_format_id, is_audio
                        );
                        return Ok(fmt);
                    }
                }
            }
        }
        if !hint_is_gvs {
            if let Some(cached_ytdlp) = self
                .lookup_cached_ytdlp_with_mode(&canonical_url, true)
                .or_else(|| {
                    resolved_vid
                        .as_deref()
                        .and_then(|v| self.lookup_cached_ytdlp_with_mode(v, true))
                })
            {
                if let Some(fmt) = pick_usable_direct(&cached_ytdlp) {
                    return Ok(fmt);
                }
            }
        }

        // --- Tier 1 (~300ms): pure-Rust InnerTube (ANDROID_VR runs immediately with 0ms pot wait for pinned downloads) ---
        if !hint_came_from_innertube {
            if let Some(ref vid) = resolved_vid {
                if is_valid_youtube_id(vid) && !self.is_innertube_blocked(vid) {
                    let target_itag = target_format_id
                        .as_deref()
                        .and_then(|s| s.split('-').next()?.parse::<u32>().ok());
                    if let Some(live) =
                        youtube_innertube::lookup_live_youtube_stream(vid, target_itag, is_audio)
                    {
                        let live_clean = strip_gvs_transient_params(&live.clean_url);
                        let is_failed_hint = hint_is_gvs
                            && clean_hint_gvs.as_deref() == Some(live_clean.as_str());
                        if !is_failed_hint {
                            let session = youtube_innertube::get_youtube_session(vid);
                            return Ok(Self::build_live_stream_format(
                                &live,
                                &canonical_url,
                                is_audio,
                                &session,
                            ));
                        }
                    }
                    if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                        if let Some(fmt) = pick_usable_direct(&cached_it) {
                            return Ok(fmt);
                        }
                    }
                    match self.resolve_via_innertube_coalesced(vid, &canonical_url).await {
                        Ok(it_res) => {
                            if let Some(fmt) = pick_usable_direct(&it_res) {
                                info!(
                                    "Tier 1 Rust InnerTube resolved vid={} fid={:?} (audio={}) with zero Python",
                                    vid, target_format_id, is_audio
                                );
                                return Ok(fmt);
                            }
                            warn!(
                                "Rust InnerTube succeeded for {} but lacked usable direct format fid={:?} (audio={}); falling back to yt-dlp",
                                vid, target_format_id, is_audio
                            );
                        }
                        Err(err) => {
                            warn!(
                                "Rust InnerTube failed for {} ({}); falling back to pinned yt-dlp",
                                vid, err
                            );
                        }
                    }
                }
            }
        }

        // --- Tier 2 (Fallback): pinned embedded `yt-dlp` (Strategy 0) ---
        let _pin_guard = YtDlpPinGuard::pin(
            &self.pinned_download_vids,
            &self.yt_wakeup_notifies,
            resolved_vid.as_deref(),
            &canonical_url,
        );

        for attempt in 0..2u8 {
            if attempt == 0 && hint_is_gvs {
                // If an existing `"yt-dlp"` cache entry resolves to the exact URL that just 403/410'd,
                // evict it so we fetch a genuinely fresh signed stream URL instead of looping on 403.
                if let Some(cached_ytdlp) = self
                    .lookup_cached_ytdlp_with_mode(&canonical_url, true)
                    .or_else(|| {
                        resolved_vid
                            .as_deref()
                            .and_then(|v| self.lookup_cached_ytdlp_with_mode(v, true))
                    })
                {
                    if let Some(existing_fmt) = select_resolved_format(
                        &cached_ytdlp,
                        target_format_id.as_deref(),
                        is_audio,
                        preview_hint.as_ref(),
                    ) {
                        let existing_url = if is_audio {
                            existing_fmt
                                .audio_url
                                .as_deref()
                                .or(existing_fmt.paired_audio_url.as_deref())
                                .unwrap_or(&existing_fmt.url)
                        } else {
                            &existing_fmt.url
                        };
                        let existing_clean = strip_gvs_transient_params(existing_url);
                        if clean_hint_gvs.as_deref() == Some(existing_clean.as_str()) {
                            self.evict_cached_ytdlp(
                                &canonical_url,
                                &canonical_url,
                                resolved_vid.as_deref(),
                            );
                        }
                    }
                }
            }

            let expected_gen = self.active_fetch_gen.load(Ordering::Acquire);
            let fetched = self
                .fetch_youtube_via_ytdlp(&canonical_url, expected_gen, true, true, true)
                .await;

            if let Some(ref err_msg) = fetched.error {
                if youtube_total_format_count(&fetched) == 0 {
                    if is_ytdlp_cancelled_error(err_msg) {
                        // If PO-token InnerTube won the race and cancelled slow yt-dlp, return it immediately!
                        if let Some(ref vid) = resolved_vid {
                            if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                                if let Some(fmt) = pick_usable_direct(&cached_it) {
                                    info!(
                                        "Returning fresh PO-token InnerTube format after cancelling yt-dlp for vid={} fid={:?} (audio={})",
                                        vid, target_format_id, is_audio
                                    );
                                    return Ok(fmt);
                                }
                            }
                            let target_itag = target_format_id
                                .as_deref()
                                .and_then(|s| s.split('-').next()?.parse::<u32>().ok());
                            if let Some(live) =
                                youtube_innertube::lookup_live_youtube_stream(vid, target_itag, is_audio)
                            {
                                let session = youtube_innertube::get_youtube_session(vid);
                                return Ok(Self::build_live_stream_format(
                                    &live,
                                    &canonical_url,
                                    is_audio,
                                    &session,
                                ));
                            }
                        }
                        if attempt == 0 {
                            continue;
                        }
                    }
                    return Err(err_msg.clone());
                }
            }

            let matched_opt = select_resolved_format(
                &fetched,
                target_format_id.as_deref(),
                is_audio,
                preview_hint.as_ref(),
            );
            return matched_opt.ok_or_else(|| {
                format!(
                    "No resolved {} format matched id={:?} for '{}'",
                    if is_audio { "audio" } else { "video" },
                    target_format_id,
                    canonical_url
                )
            });
        }

        Err(format!(
            "Timed out waiting for pinned YouTube resolution of '{canonical_url}'"
        ))
    }

    pub fn lookup_resolved_youtube_format(
        &self,
        video_id: Option<&str>,
        webpage_url: Option<&str>,
        format_id: Option<&str>,
        is_audio: bool,
        hint_url: &str,
    ) -> Option<MediaStreamFormat> {
        let parsed_resolve = parse_ytdlp_resolve_uri(hint_url);
        let vid = video_id
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .or_else(|| parsed_resolve.as_ref().map(|(v, _)| v.clone()))
            .or_else(|| webpage_url.and_then(extract_youtube_video_id))
            .or_else(|| extract_youtube_video_id(hint_url));
        let target_fid = format_id
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .or_else(|| parsed_resolve.as_ref().map(|(_, f)| f.clone()))
            .or_else(|| extract_gvs_itag(hint_url).map(|i| i.to_string()));
        let canonical_url = webpage_url
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .or_else(|| {
                vid.as_deref()
                    .map(|v| format!("https://www.youtube.com/watch?v={v}"))
            })?;

        let cached = vid
            .as_deref()
            .and_then(|v| self.lookup_cached_innertube(v))
            .or_else(|| self.lookup_cached_ytdlp(&canonical_url))
            .or_else(|| vid.as_deref().and_then(|v| self.lookup_cached_ytdlp(v)))?;
        let preview_hint = self.lookup_browser_preview(vid.as_deref(), &canonical_url);
        select_resolved_format(
            &cached,
            target_fid.as_deref(),
            is_audio,
            preview_hint.as_ref(),
        )
    }

    fn lookup_browser_preview(
        &self,
        video_id: Option<&str>,
        canonical_url: &str,
    ) -> Option<MediaFetchResult> {
        if let Some(vid) = video_id.filter(|v| !v.is_empty()) {
            let vk = format!("yt:{vid}");
            if let Some(e) = self.browser_preview_cache.get(&vk) {
                if e.cached_at.elapsed() <= YTDLP_CACHE_TTL {
                    return Some(e.result.clone());
                }
            }
        }
        let ck = normalize_cache_key(canonical_url);
        if !ck.is_empty() {
            if let Some(e) = self.browser_preview_cache.get(&ck) {
                if e.cached_at.elapsed() <= YTDLP_CACHE_TTL {
                    return Some(e.result.clone());
                }
            }
        }
        None
    }

    /// Fetches all playable media formats for a page URL (YouTube via pure-Rust InnerTube first,
    /// falling back to embedded `yt-dlp` + QuickJS only when needed; non-YouTube pages via sniffed
    /// HLS/direct stream probing).
    pub async fn fetch_media_formats(
        &self,
        page_url: &str,
        sniffed: &[SniffedMediaInput],
        settings: &AppSettings,
    ) -> MediaFetchResult {
        let trimmed = page_url.trim();

        let target_yt_url = if is_youtube_url(trimmed) {
            Some((trimmed.to_string(), extract_youtube_video_id(trimmed)))
        } else {
            sniffed
                .iter()
                .find_map(|s| s.video_id.as_deref().filter(|v| is_valid_youtube_id(v)))
                .map(|vid| (format!("https://www.youtube.com/watch?v={vid}"), Some(vid.to_string())))
        };

        if let Some((yt_url, vid_opt)) = target_yt_url {
            let my_gen = self.note_active_browser_video(vid_opt.as_deref());
            return self
                .fetch_youtube_media_coalesced(&yt_url, vid_opt, my_gen, false)
                .await;
        }

        self.probe_generic_media_page(trimmed, sniffed, settings)
            .await
    }

    /// Single-flight coalesced YouTube resolver executed at the very entry of `fetch_media_formats`
    /// and `prewarm_innertube_bg`. Coalesces overlapping requests on `yt:<video_id>` BEFORE the
    /// `300ms` (or `0ms` pinned) `pot`/session wait, BEFORE InnerTube (`ANDROID_VR`/`MWEB`/`IOS`/`ANDROID`),
    /// and BEFORE the `600ms` speculative `yt-dlp` debounce.
    async fn fetch_youtube_media_coalesced(
        &self,
        yt_url: &str,
        vid_opt: Option<String>,
        expected_gen: u64,
        is_prewarm: bool,
    ) -> MediaFetchResult {
        let canonical_url = match vid_opt.as_deref().filter(|v| is_valid_youtube_id(v)) {
            Some(vid) => format!("https://www.youtube.com/watch?v={vid}"),
            None => yt_url.trim().to_string(),
        };
        let make_cancelled_result = |msg: String| MediaFetchResult {
            source_url: canonical_url.clone(),
            extractor: INNERTUBE_EXTRACTOR_NAME.to_string(),
            video_id: vid_opt.clone(),
            title: String::new(),
            author: None,
            thumbnail_url: None,
            duration_secs: 0,
            extension: String::new(),
            total_bytes: 0,
            progressive_streams: Vec::new(),
            adaptive_video_streams: Vec::new(),
            adaptive_audio_streams: Vec::new(),
            error: Some(msg),
        };

        // Tier 0: instant cache hit from pure-Rust InnerTube or previous signed yt-dlp probe
        if let Some(ref vid) = vid_opt {
            if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                return cached_it;
            }
        }
        if let Some(cached) = self
            .lookup_cached_ytdlp_with_mode(&canonical_url, true)
            .or_else(|| self.lookup_cached_ytdlp_with_mode(yt_url, true))
        {
            return cached;
        }

        // Single-flight coalescing keyed by canonical `yt:<video_id>` (or normalized URL)
        let flight_key = vid_opt
            .as_deref()
            .filter(|v| !v.trim().is_empty())
            .map(|vid| format!("yt:{}", vid.trim()))
            .unwrap_or_else(|| normalize_cache_key(&canonical_url));

        enum FetchRole {
            Leader(YtInflightTx),
            Waiter(YtInflightRx),
        }

        let role = match self.inflight_yt_fetches.entry(flight_key.clone()) {
            DashEntry::Occupied(occ) => FetchRole::Waiter(occ.get().clone()),
            DashEntry::Vacant(vac) => {
                let (tx, rx) = watch::channel(None);
                vac.insert(rx);
                FetchRole::Leader(tx)
            }
        };

        let tx = match role {
            FetchRole::Waiter(mut rx) => {
                info!(
                    "Coalescing concurrent YouTube metadata request for '{}' (key={}, prewarm={}) onto in-flight fetch",
                    canonical_url, flight_key, is_prewarm
                );
                loop {
                    if let Some(outcome) = rx.borrow().clone() {
                        return match outcome {
                            Ok(mut parsed) => {
                                if normalize_cache_key(yt_url)
                                    != normalize_cache_key(&canonical_url)
                                {
                                    self.cache_ytdlp_result(yt_url, &parsed);
                                }
                                if parsed.source_url.is_empty() {
                                    parsed.source_url = canonical_url;
                                }
                                parsed
                            }
                            Err(err_msg) => make_cancelled_result(err_msg),
                        };
                    }
                    if rx.changed().await.is_err() {
                        if let Some(ref vid) = vid_opt {
                            if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                                return cached_it;
                            }
                        }
                        if let Some(cached) = self
                            .lookup_cached_ytdlp_with_mode(&canonical_url, true)
                            .or_else(|| self.lookup_cached_ytdlp_with_mode(yt_url, true))
                        {
                            return cached;
                        }
                        return make_cancelled_result(
                            "In-flight YouTube metadata extraction closed unexpectedly".to_string(),
                        );
                    }
                }
            }
            FetchRole::Leader(tx) => tx,
        };

        let guard = InflightYtGuard {
            map: &self.inflight_yt_fetches,
            key: flight_key.clone(),
            tx: Some(tx),
        };

        // Re-check caches once inside leader to close the race between lookup and DashMap::entry insert
        if let Some(ref vid) = vid_opt {
            if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                self.yt_urgent_keys.remove(&flight_key);
                guard.finish(Ok(cached_it.clone()));
                return cached_it;
            }
        }
        if let Some(cached) = self
            .lookup_cached_ytdlp_with_mode(&canonical_url, true)
            .or_else(|| self.lookup_cached_ytdlp_with_mode(yt_url, true))
        {
            self.yt_urgent_keys.remove(&flight_key);
            guard.finish(Ok(cached.clone()));
            return cached;
        }

        // Phase 0: WebView-Direct (`strategy=-12`) — immediately decipher WebView's stored
        // `adaptiveFormats` + `playerJsUrl` via batched `libqjs.so` without waiting for `poToken`.
        let fetch_started = tokio::time::Instant::now();
        let mut tried_webview_seq: Option<u64> = None;
        let mut tried_webview_with_pot = false;
        if let Some(ref vid) = vid_opt {
            if is_valid_youtube_id(vid) {
                if let Some(seq) = youtube_innertube::webview_player_payload_seq(vid) {
                    let pot_now = youtube_innertube::has_fresh_po_token(vid);
                    tried_webview_seq = Some(seq);
                    tried_webview_with_pot = pot_now;
                    let wv_client = self.network.clearnet_client();
                    match youtube_innertube::try_resolve_webview_direct(&wv_client, vid).await {
                        Ok(resolved) if youtube_total_format_count(&resolved.result) > 0 => {
                            let final_res = self.store_innertube_resolved(
                                vid,
                                &canonical_url,
                                yt_url,
                                resolved,
                            );
                            self.yt_urgent_keys.remove(&flight_key);
                            guard.finish(Ok(final_res.clone()));
                            return final_res;
                        }
                        Ok(_) => {}
                        Err(err) => {
                            warn!(
                                "Rust WebView-Direct Phase 0 skipped for {} (prewarm={}, pot={}): {}",
                                vid, is_prewarm, pot_now, err
                            );
                        }
                    }
                }
            }
        }

        // Phase 1: brief pot/WebView-player wait (150ms unpinned, 0ms pinned) + immediate parallel
        // InnerTube race.
        let mut got_pot = false;
        if let Some(ref vid) = vid_opt {
            if is_valid_youtube_id(vid) {
                let is_pinned = self.is_video_pinned(Some(vid), &canonical_url);
                let pot_wait = if is_pinned {
                    Duration::ZERO
                } else {
                    Duration::from_millis(150)
                };
                let (pot_now, wv_seq_now) =
                    youtube_innertube::wait_for_pot_or_webview_player(
                        vid,
                        tried_webview_seq,
                        pot_wait,
                    )
                    .await;
                got_pot = pot_now;
                if !is_pinned
                    && !self.is_video_pinned(Some(vid), &canonical_url)
                    && !self.should_continue_yt_fetch(Some(vid), &canonical_url, expected_gen)
                {
                    info!(
                        "Aborting YouTube format fetch for '{}' (superseded during {}ms pot/player wait, prewarm={})",
                        vid,
                        pot_wait.as_millis(),
                        is_prewarm
                    );
                    let cancelled = "__YTDLP_CANCELLED__".to_string();
                    self.yt_urgent_keys.remove(&flight_key);
                    guard.finish(Err(cancelled.clone()));
                    return make_cancelled_result(cancelled);
                }
                if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                    self.yt_urgent_keys.remove(&flight_key);
                    guard.finish(Ok(cached_it.clone()));
                    return cached_it;
                }
                if let Some(cached) = self
                    .lookup_cached_ytdlp_with_mode(&canonical_url, true)
                    .or_else(|| self.lookup_cached_ytdlp_with_mode(yt_url, true))
                {
                    self.yt_urgent_keys.remove(&flight_key);
                    guard.finish(Ok(cached.clone()));
                    return cached;
                }
                if let Some(seq) =
                    wv_seq_now.or_else(|| youtube_innertube::webview_player_payload_seq(vid))
                {
                    if Some(seq) != tried_webview_seq {
                        tried_webview_seq = Some(seq);
                        tried_webview_with_pot = got_pot;
                        info!(
                            "WebView playerResponse arrived during Phase 1 wait for '{}' after {}ms (seq={}, pot={}); running WebView-Direct (libqjs)",
                            vid,
                            fetch_started.elapsed().as_millis(),
                            seq,
                            got_pot
                        );
                        let wv_client = self.network.clearnet_client();
                        match youtube_innertube::try_resolve_webview_direct(&wv_client, vid).await {
                            Ok(resolved) if youtube_total_format_count(&resolved.result) > 0 => {
                                let final_res = self.store_innertube_resolved(
                                    vid,
                                    &canonical_url,
                                    yt_url,
                                    resolved,
                                );
                                self.yt_urgent_keys.remove(&flight_key);
                                guard.finish(Ok(final_res.clone()));
                                return final_res;
                            }
                            Ok(_) => {}
                            Err(err) => {
                                warn!(
                                    "Rust WebView-Direct Phase 1 skipped for {} (prewarm={}, pot={}): {}",
                                    vid, is_prewarm, got_pot, err
                                );
                            }
                        }
                    }
                }
            }
        }

        // Phase 1b: pure-Rust InnerTube race (MWEB + ANDROID_VR + TVHTML5 + IOS with pot; cookieless trio without pot)
        if let Some(ref vid) = vid_opt {
            if is_valid_youtube_id(vid) && !self.is_innertube_blocked(vid) {
                match self.resolve_via_innertube_coalesced(vid, &canonical_url).await {
                    Ok(it_res) if youtube_total_format_count(&it_res) > 0 => {
                        if normalize_cache_key(yt_url) != normalize_cache_key(&canonical_url) {
                            self.cache_ytdlp_result(yt_url, &it_res);
                        }
                        self.yt_urgent_keys.remove(&flight_key);
                        guard.finish(Ok(it_res.clone()));
                        return it_res;
                    }
                    Ok(_) => {}
                    Err(err) => {
                        warn!(
                            "Rust InnerTube Phase 1 failed for {} (got_pot={}, prewarm={}): {}",
                            vid, got_pot, is_prewarm, err
                        );
                    }
                }
            }
        }

        // Immediately re-check the WebView player slot after Phase 1 finishes (catches payloads
        // delivered during InnerTube network flight even if `poToken` already existed).
        if let Some(ref vid) = vid_opt {
            if is_valid_youtube_id(vid) {
                if let Some(seq) = youtube_innertube::webview_player_payload_seq(vid) {
                    let pot_now = youtube_innertube::has_fresh_po_token(vid);
                    if Some(seq) != tried_webview_seq || (pot_now && !tried_webview_with_pot) {
                        tried_webview_seq = Some(seq);
                        tried_webview_with_pot = pot_now;
                        info!(
                            "WebView playerResponse ready after Phase 1 for '{}' ({}ms, seq={}, pot={}); running WebView-Direct (libqjs)",
                            vid,
                            fetch_started.elapsed().as_millis(),
                            seq,
                            pot_now
                        );
                        let wv_client = self.network.clearnet_client();
                        match youtube_innertube::try_resolve_webview_direct(&wv_client, vid).await {
                            Ok(resolved) if youtube_total_format_count(&resolved.result) > 0 => {
                                let final_res = self.store_innertube_resolved(
                                    vid,
                                    &canonical_url,
                                    yt_url,
                                    resolved,
                                );
                                self.yt_urgent_keys.remove(&flight_key);
                                guard.finish(Ok(final_res.clone()));
                                return final_res;
                            }
                            Ok(_) => {}
                            Err(err) => {
                                warn!(
                                    "Rust WebView-Direct post-Phase-1 failed for {} (pot={}): {}",
                                    vid, pot_now, err
                                );
                            }
                        }
                    }
                }
            }
        }

        // Phase 2: if Phase 1 failed without a poToken, wait for EITHER a newly arrived WebView
        // `playerResponse` OR a PlayCore/WebView `poToken` (up to 1600ms unpinned; up to 900ms
        // pinned ONLY if WebView is actively loading the same video; 0ms if poToken already exists
        // or arrived during Phase 1). Poll in <=150ms slices and wake immediately on notification.
        if let Some(ref vid) = vid_opt {
            if is_valid_youtube_id(vid) && !got_pot {
                let mut late_pot_ready = youtube_innertube::has_fresh_po_token(vid);
                if !late_pot_ready {
                    let is_pinned_phase2 = self.is_video_pinned(Some(vid), &canonical_url);
                    let late_wait = if is_pinned_phase2 {
                        if self.is_active_browser_video(vid) {
                            Duration::from_millis(POT_LATE_WAIT_PINNED_MS)
                        } else {
                            Duration::ZERO
                        }
                    } else {
                        Duration::from_millis(POT_LATE_WAIT_UNPINNED_MS)
                    };
                    if !late_wait.is_zero() {
                        info!(
                            "Waiting up to {}ms for late WebView playerResponse/poToken for '{}' (pinned={})",
                            late_wait.as_millis(),
                            vid,
                            is_pinned_phase2
                        );
                        let wakeup = self.wakeup_notify_for(&flight_key);
                        let deadline = tokio::time::Instant::now() + late_wait;
                        loop {
                            let notified = wakeup.notified();
                            tokio::pin!(notified);
                            notified.as_mut().enable();
                            if youtube_innertube::has_fresh_po_token(vid) {
                                late_pot_ready = true;
                                break;
                            }
                            if let Some(seq) = youtube_innertube::webview_player_payload_seq(vid) {
                                if Some(seq) != tried_webview_seq {
                                    let pot_now = youtube_innertube::has_fresh_po_token(vid);
                                    tried_webview_seq = Some(seq);
                                    tried_webview_with_pot = pot_now;
                                    info!(
                                        "Late WebView playerResponse arrived during Phase 2 for '{}' after {}ms (seq={}, pot={}); running WebView-Direct (libqjs)",
                                        vid,
                                        fetch_started.elapsed().as_millis(),
                                        seq,
                                        pot_now
                                    );
                                    let wv_client = self.network.clearnet_client();
                                    match youtube_innertube::try_resolve_webview_direct(
                                        &wv_client, vid,
                                    )
                                    .await
                                    {
                                        Ok(resolved)
                                            if youtube_total_format_count(&resolved.result) > 0 =>
                                        {
                                            let final_res = self.store_innertube_resolved(
                                                vid,
                                                &canonical_url,
                                                yt_url,
                                                resolved,
                                            );
                                            self.yt_urgent_keys.remove(&flight_key);
                                            guard.finish(Ok(final_res.clone()));
                                            return final_res;
                                        }
                                        Ok(_) => {}
                                        Err(err) => {
                                            warn!(
                                                "Rust WebView-Direct Phase 2 failed for {} (pot={}): {}",
                                                vid, pot_now, err
                                            );
                                        }
                                    }
                                    if youtube_innertube::has_fresh_po_token(vid) {
                                        late_pot_ready = true;
                                        break;
                                    }
                                }
                            }
                            if !is_pinned_phase2
                                && !self.is_video_pinned(Some(vid), &canonical_url)
                                && !self.should_continue_yt_fetch(
                                    Some(vid),
                                    &canonical_url,
                                    expected_gen,
                                )
                            {
                                info!(
                                    "Aborting YouTube format fetch for '{}' (superseded during Phase 2 poToken/player wait)",
                                    vid
                                );
                                let cancelled = "__YTDLP_CANCELLED__".to_string();
                                self.yt_urgent_keys.remove(&flight_key);
                                guard.finish(Err(cancelled.clone()));
                                return make_cancelled_result(cancelled);
                            }
                            if self.lookup_cached_innertube(vid).is_some()
                                || self
                                    .lookup_cached_ytdlp_with_mode(&canonical_url, true)
                                    .or_else(|| self.lookup_cached_ytdlp_with_mode(yt_url, true))
                                    .is_some()
                            {
                                break;
                            }
                            let now_inst = tokio::time::Instant::now();
                            if now_inst >= deadline {
                                break;
                            }
                            let remaining = deadline
                                .saturating_duration_since(now_inst)
                                .min(Duration::from_millis(150));
                            tokio::select! {
                                (pot_arrived, seq_arrived) = youtube_innertube::wait_for_pot_or_webview_player(
                                    vid,
                                    tried_webview_seq,
                                    remaining,
                                ) => {
                                    if pot_arrived {
                                        late_pot_ready = true;
                                        break;
                                    }
                                    if seq_arrived.is_some() && seq_arrived != tried_webview_seq {
                                        continue;
                                    }
                                }
                                _ = &mut notified => {
                                    if youtube_innertube::has_fresh_po_token(vid) {
                                        late_pot_ready = true;
                                        break;
                                    }
                                    if !is_pinned_phase2
                                        && self.is_video_pinned(Some(vid), &canonical_url)
                                        && (!self.is_active_browser_video(vid)
                                            || fetch_started.elapsed()
                                                >= Duration::from_millis(POT_LATE_WAIT_PINNED_MS))
                                    {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }

                if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                    self.yt_urgent_keys.remove(&flight_key);
                    guard.finish(Ok(cached_it.clone()));
                    return cached_it;
                }
                if let Some(cached) = self
                    .lookup_cached_ytdlp_with_mode(&canonical_url, true)
                    .or_else(|| self.lookup_cached_ytdlp_with_mode(yt_url, true))
                {
                    self.yt_urgent_keys.remove(&flight_key);
                    guard.finish(Ok(cached.clone()));
                    return cached;
                }

                if late_pot_ready {
                    let vk = format!("yt:{vid}");
                    self.innertube_blocked_vids.remove(&vk);
                    info!(
                        "Late poToken arrived for '{}' after {}ms; retrying WebView-Direct + authenticated Rust InnerTube",
                        vid,
                        fetch_started.elapsed().as_millis()
                    );
                    if let Some(seq) = youtube_innertube::webview_player_payload_seq(vid) {
                        if Some(seq) != tried_webview_seq || !tried_webview_with_pot {
                            let wv_client = self.network.clearnet_client();
                            match youtube_innertube::try_resolve_webview_direct(&wv_client, vid)
                                .await
                            {
                                Ok(resolved)
                                    if youtube_total_format_count(&resolved.result) > 0 =>
                                {
                                    let final_res = self.store_innertube_resolved(
                                        vid,
                                        &canonical_url,
                                        yt_url,
                                        resolved,
                                    );
                                    self.yt_urgent_keys.remove(&flight_key);
                                    guard.finish(Ok(final_res.clone()));
                                    return final_res;
                                }
                                Ok(_) => {}
                                Err(err) => {
                                    warn!(
                                        "Rust WebView-Direct Phase 2 (pot=true) failed for {}: {}",
                                        vid, err
                                    );
                                }
                            }
                        }
                    }
                    match self.resolve_via_innertube_coalesced(vid, &canonical_url).await {
                        Ok(it_res) if youtube_total_format_count(&it_res) > 0 => {
                            if normalize_cache_key(yt_url) != normalize_cache_key(&canonical_url) {
                                self.cache_ytdlp_result(yt_url, &it_res);
                            }
                            self.yt_urgent_keys.remove(&flight_key);
                            guard.finish(Ok(it_res.clone()));
                            return it_res;
                        }
                        Ok(_) => {}
                        Err(err) => {
                            warn!(
                                "Rust InnerTube Phase 2 (pot=true) failed for {}: {}; falling back to yt-dlp",
                                vid, err
                            );
                        }
                    }
                }
            }
        }

        // Phase 3: fallback to yt-dlp ladder reusing the SAME single-flight guard
        // (total 2500ms cancelable dwell from `fetch_started` if unpinned/speculative, 0ms if pinned)
        let is_pinned_now = self.is_video_pinned(vid_opt.as_deref(), &canonical_url);
        self.execute_ytdlp_ladder_locked(
            yt_url,
            &canonical_url,
            vid_opt,
            flight_key,
            expected_gen,
            is_pinned_now,
            true,
            fetch_started,
            guard,
        )
        .await
    }

    async fn invoke_ytdlp_strategy(
        &self,
        canonical_url: &str,
        vid_log: &str,
        strategy: i32,
        pinned: bool,
    ) -> Result<String, String> {
        let url_for_jni = canonical_url.to_string();
        let prefix = if pinned { "yt_dl" } else { "yt_fetch" };
        let proc_id = format!("{prefix}_{vid_log}_s{strategy}");
        let track_key = format!("yt:{vid_log}");
        let _proc_guard = if is_valid_youtube_id(vid_log) {
            self.inflight_ytdlp_procs
                .insert(track_key.clone(), proc_id.clone());
            Some(InflightYtDlpProcGuard {
                map: &self.inflight_ytdlp_procs,
                key: track_key,
                proc_id: proc_id.clone(),
            })
        } else {
            None
        };
        match tokio::task::spawn_blocking(move || {
            crate::fetch_ytdlp_info_json_from_native(&url_for_jni, &proc_id, strategy)
        })
        .await
        {
            Ok(res) => res,
            Err(join_err) => Err(format!("yt-dlp worker task aborted: {join_err}")),
        }
    }

    async fn fetch_youtube_via_ytdlp(
        &self,
        page_url: &str,
        expected_gen: u64,
        is_pinned_download: bool,
        require_signed_ytdlp: bool,
        caller_holds_pin: bool,
    ) -> MediaFetchResult {
        let video_id = extract_youtube_video_id(page_url);
        let canonical_url = match video_id.as_deref() {
            Some(vid) => format!("https://www.youtube.com/watch?v={vid}"),
            None => page_url.trim().to_string(),
        };

        let make_err_result = |msg: String| MediaFetchResult {
            source_url: canonical_url.clone(),
            extractor: "yt-dlp".to_string(),
            video_id: video_id.clone(),
            title: String::new(),
            author: None,
            thumbnail_url: None,
            duration_secs: 0,
            extension: String::new(),
            total_bytes: 0,
            progressive_streams: Vec::new(),
            adaptive_video_streams: Vec::new(),
            adaptive_audio_streams: Vec::new(),
            error: Some(msg),
        };

        // 1. Sub-millisecond 10-minute TTL cache hit
        if let Some(cached) = self
            .lookup_cached_ytdlp_with_mode(&canonical_url, require_signed_ytdlp)
            .or_else(|| self.lookup_cached_ytdlp_with_mode(page_url, require_signed_ytdlp))
        {
            info!(
                "YouTube cache hit for '{}' (extractor={}, vid={:?}, adaptive_video={}, progressive={}, audio={})",
                canonical_url,
                cached.extractor,
                cached.video_id,
                cached.adaptive_video_streams.len(),
                cached.progressive_streams.len(),
                cached.adaptive_audio_streams.len()
            );
            return cached;
        }

        // 2. Single-flight in-flight coalescing keyed by canonical video_id (or normalized URL).
        //    Atomically checks & inserts via DashMap::entry so concurrent callers NEVER spawn
        //    overlapping `yt-dlp` subprocesses for the same video.
        let flight_key = video_id
            .as_deref()
            .map(|vid| format!("yt:{vid}"))
            .unwrap_or_else(|| normalize_cache_key(&canonical_url));

        enum InflightRole {
            Leader(YtInflightTx),
            Waiter(YtInflightRx),
        }

        let role = match self.inflight_yt_fetches.entry(flight_key.clone()) {
            DashEntry::Occupied(occ) => InflightRole::Waiter(occ.get().clone()),
            DashEntry::Vacant(vac) => {
                let (tx, rx) = watch::channel(None);
                vac.insert(rx);
                InflightRole::Leader(tx)
            }
        };

        let tx = match role {
            InflightRole::Waiter(mut rx) => {
                // Promote any in-flight speculative (`pinned=false`) fetch immediately when a
                // download waiter coalesces onto it (unless caller already holds the pin).
                let _waiter_pin = if is_pinned_download && !caller_holds_pin {
                    Some(YtDlpPinGuard::pin(
                        &self.pinned_download_vids,
                        &self.yt_wakeup_notifies,
                        video_id.as_deref(),
                        &canonical_url,
                    ))
                } else {
                    None
                };
                info!(
                    "Coalescing concurrent yt-dlp metadata request for '{}' (key={}, pinned={}) onto in-flight fetch",
                    canonical_url, flight_key, is_pinned_download
                );
                loop {
                    if let Some(outcome) = rx.borrow().clone() {
                        return match outcome {
                            Ok(mut parsed) => {
                                if normalize_cache_key(page_url)
                                    != normalize_cache_key(&canonical_url)
                                {
                                    self.cache_ytdlp_result(page_url, &parsed);
                                }
                                if parsed.source_url.is_empty() {
                                    parsed.source_url = canonical_url;
                                }
                                parsed
                            }
                            Err(err_msg) => make_err_result(err_msg),
                        };
                    }
                    if rx.changed().await.is_err() {
                        if let Some(cached) = self
                            .lookup_cached_ytdlp_with_mode(&canonical_url, require_signed_ytdlp)
                            .or_else(|| {
                                self.lookup_cached_ytdlp_with_mode(page_url, require_signed_ytdlp)
                            })
                        {
                            return cached;
                        }
                        return make_err_result(
                            "In-flight YouTube metadata extraction closed unexpectedly".to_string(),
                        );
                    }
                }
            }
            InflightRole::Leader(tx) => tx,
        };

        let guard = InflightYtGuard {
            map: &self.inflight_yt_fetches,
            key: flight_key.clone(),
            tx: Some(tx),
        };

        // Re-check cache once inside leader to close the tiny window between lookup and entry insert
        if let Some(cached) = self
            .lookup_cached_ytdlp_with_mode(&canonical_url, require_signed_ytdlp)
            .or_else(|| self.lookup_cached_ytdlp_with_mode(page_url, require_signed_ytdlp))
        {
            self.yt_urgent_keys.remove(&flight_key);
            guard.finish(Ok(cached.clone()));
            return cached;
        }

        self.execute_ytdlp_ladder_locked(
            page_url,
            &canonical_url,
            video_id,
            flight_key,
            expected_gen,
            is_pinned_download,
            require_signed_ytdlp,
            tokio::time::Instant::now(),
            guard,
        )
        .await
    }

    #[allow(clippy::too_many_arguments)]
    async fn execute_ytdlp_ladder_locked(
        &self,
        page_url: &str,
        canonical_url: &str,
        video_id: Option<String>,
        flight_key_for_wake: String,
        expected_gen: u64,
        is_pinned_download: bool,
        require_signed_ytdlp: bool,
        debounce_started: tokio::time::Instant,
        guard: InflightYtGuard<'_>,
    ) -> MediaFetchResult {
        let canonical_url = canonical_url.to_string();
        let make_err_result = |msg: String| MediaFetchResult {
            source_url: canonical_url.clone(),
            extractor: "yt-dlp".to_string(),
            video_id: video_id.clone(),
            title: String::new(),
            author: None,
            thumbnail_url: None,
            duration_secs: 0,
            extension: String::new(),
            total_bytes: 0,
            progressive_streams: Vec::new(),
            adaptive_video_streams: Vec::new(),
            adaptive_audio_streams: Vec::new(),
            error: Some(msg),
        };

        // 3. Rust-Orchestrated 3-Strategy YouTube Fetch Ladder (0 -> 1 -> 2) with strict
        //    cancellation + active-video generation checks so abandoned tabs NEVER escalate
        //    to Strategy 1 or wipe `ytdlp_cache` via Strategy 2.
        let vid_log = video_id.as_deref().unwrap_or("unknown");
        let is_still_relevant = || -> bool {
            is_pinned_download
                || self.should_continue_yt_fetch(
                    video_id.as_deref(),
                    &canonical_url,
                    expected_gen,
                )
        };

        // Mandatory 2500ms total dwell debounce for ALL speculative (`pinned=false`) Python yt-dlp requests:
        // completely eliminates wasted CPython spawns & cancellations when quickly skipping videos,
        // and gives late WebView poToken/InnerTube time to win first.
        // Any download pin or urgent wake breaks out of this wait immediately (0ms remaining).
        if !is_pinned_download
            && !self.is_video_pinned(video_id.as_deref(), &canonical_url)
            && !self.yt_urgent_keys.contains_key(&flight_key_for_wake)
        {
            let wakeup = self.wakeup_notify_for(&flight_key_for_wake);
            let deadline = debounce_started + Duration::from_millis(SPECULATIVE_YTDLP_DEBOUNCE_MS);
            loop {
                let notified = wakeup.notified();
                tokio::pin!(notified);
                notified.as_mut().enable();
                if !is_still_relevant() {
                    info!(
                        "Aborting debounced yt-dlp fetch before spawn for '{vid_log}' (superseded during {}ms window)",
                        SPECULATIVE_YTDLP_DEBOUNCE_MS
                    );
                    let cancelled = "__YTDLP_CANCELLED__".to_string();
                    self.yt_urgent_keys.remove(&flight_key_for_wake);
                    guard.finish(Err(cancelled.clone()));
                    return make_err_result(cancelled);
                }
                if self.is_video_pinned(video_id.as_deref(), &canonical_url)
                    || self.yt_urgent_keys.contains_key(&flight_key_for_wake)
                {
                    info!(
                        "Waking debounced yt-dlp fetch immediately for '{vid_log}' (pinned or user-requested)"
                    );
                    break;
                }
                if video_id
                    .as_deref()
                    .and_then(|v| self.lookup_cached_innertube(v))
                    .is_some()
                    || self
                        .lookup_cached_ytdlp_with_mode(&canonical_url, require_signed_ytdlp)
                        .or_else(|| {
                            self.lookup_cached_ytdlp_with_mode(page_url, require_signed_ytdlp)
                        })
                        .is_some()
                {
                    info!(
                        "Cancelling speculative yt-dlp fetch for '{vid_log}': InnerTube/cache resolved during {}ms window",
                        SPECULATIVE_YTDLP_DEBOUNCE_MS
                    );
                    break;
                }
                let now = tokio::time::Instant::now();
                if now >= deadline {
                    break;
                }
                let remaining = deadline.saturating_duration_since(now);
                tokio::select! {
                    _ = tokio::time::sleep(remaining) => break,
                    _ = &mut notified => {}
                }
            }
        }
        self.yt_urgent_keys.remove(&flight_key_for_wake);

        // Re-check caches after debounce: if a late poToken InnerTube or `youtube-instant` arrived
        // during the 2500ms dwell window, return immediately without ever spawning yt-dlp.
        if let Some(cached_it) = video_id
            .as_deref()
            .and_then(|v| self.lookup_cached_innertube(v))
        {
            info!(
                "YouTube InnerTube cache hit after {}ms debounce for '{vid_log}'; skipped yt-dlp spawn",
                SPECULATIVE_YTDLP_DEBOUNCE_MS
            );
            guard.finish(Ok(cached_it.clone()));
            return cached_it;
        }
        if let Some(cached) = self
            .lookup_cached_ytdlp_with_mode(&canonical_url, require_signed_ytdlp)
            .or_else(|| self.lookup_cached_ytdlp_with_mode(page_url, require_signed_ytdlp))
        {
            info!(
                "YouTube cache hit after {}ms debounce for '{}' (extractor={}, vid={:?}); skipped yt-dlp spawn",
                SPECULATIVE_YTDLP_DEBOUNCE_MS, canonical_url, cached.extractor, cached.video_id
            );
            guard.finish(Ok(cached.clone()));
            return cached;
        }

        if !is_still_relevant() {
            info!("Aborting superseded yt-dlp fetch before strategy 0 for '{vid_log}'");
            let cancelled = "__YTDLP_CANCELLED__".to_string();
            guard.finish(Err(cancelled.clone()));
            return make_err_result(cancelled);
        }

        let mut best_result: Option<MediaFetchResult> = None;
        let mut last_error: Option<String>;

        // --- Strategy 0: Fast Primary (skip slow HLS/DASH manifests) ---
        let use_pinned_proc =
            is_pinned_download || self.is_video_pinned(video_id.as_deref(), &canonical_url);
        info!(
            "Invoking embedded yt-dlp metadata extraction for '{canonical_url}' (strategy=0, pinned={use_pinned_proc})"
        );
        match self
            .invoke_ytdlp_strategy(&canonical_url, vid_log, 0, use_pinned_proc)
            .await
        {
            Ok(raw_json) => match parse_ytdlp_info_json_with_strategy(&canonical_url, &raw_json, 0)
            {
                Ok(parsed) => {
                    if !parsed.adaptive_video_streams.is_empty()
                        && !parsed.adaptive_audio_streams.is_empty()
                    {
                        let mut final_res = parsed;
                        self.cache_ytdlp_result(&canonical_url, &final_res);
                        if normalize_cache_key(page_url) != normalize_cache_key(&canonical_url) {
                            self.cache_ytdlp_result(page_url, &final_res);
                        }
                        if self.active_fetch_gen.load(Ordering::Acquire) != expected_gen {
                            info!("yt-dlp fetch for '{canonical_url}' finished after tab switch; cached for instant reuse");
                        }
                        if final_res.source_url.is_empty() {
                            final_res.source_url = canonical_url;
                        }
                        guard.finish(Ok(final_res.clone()));
                        return final_res;
                    }
                    last_error = Some(
                        "Strategy 0 returned incomplete formats (missing adaptive video or audio)"
                            .to_string(),
                    );
                    best_result = Some(parsed);
                }
                Err(parse_err) => {
                    warn!("Strategy 0 JSON parse failed for '{vid_log}': {parse_err}");
                    last_error = Some(parse_err);
                }
            },
            Err(err_msg) if is_ytdlp_cancelled_error(&err_msg) => {
                if let Some(ref vid) = video_id {
                    if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                        info!("Strategy 0 yt-dlp cancelled cleanly after PO-token InnerTube won for '{vid_log}'");
                        guard.finish(Ok(cached_it.clone()));
                        return cached_it;
                    }
                }
                info!("Strategy 0 yt-dlp cancelled cleanly for '{vid_log}' (skipping escalation & cache eviction)");
                let cancelled = "__YTDLP_CANCELLED__".to_string();
                guard.finish(Err(cancelled.clone()));
                return make_err_result(cancelled);
            }
            Err(err_msg) => {
                warn!("Strategy 0 yt-dlp extraction failed for '{vid_log}': {err_msg}");
                last_error = Some(err_msg);
            }
        }

        if !is_still_relevant() {
            info!("Skipping yt-dlp strategy 1 for '{vid_log}': superseded by newer video");
            if let Some(mut partial) = best_result.take() {
                if youtube_total_format_count(&partial) > 0 {
                    if partial.source_url.is_empty() {
                        partial.source_url = canonical_url.clone();
                    }
                    self.cache_ytdlp_result(&canonical_url, &partial);
                    guard.finish(Ok(partial.clone()));
                    return partial;
                }
            }
            let cancelled = "__YTDLP_CANCELLED__".to_string();
            guard.finish(Err(cancelled.clone()));
            return make_err_result(cancelled);
        }

        // --- Strategy 1: Unconditional Fallback to yt-dlp Default Clients ---
        let use_pinned_proc =
            is_pinned_download || self.is_video_pinned(video_id.as_deref(), &canonical_url);
        info!(
            "YouTube fast strategy 0 incomplete/failed for '{}'; escalating to strategy 1 (yt-dlp default clients, pinned={})",
            vid_log, use_pinned_proc
        );
        match self
            .invoke_ytdlp_strategy(&canonical_url, vid_log, 1, use_pinned_proc)
            .await
        {
            Ok(raw_json) => match parse_ytdlp_info_json_with_strategy(&canonical_url, &raw_json, 1)
            {
                Ok(parsed) => {
                    let should_replace = match best_result.as_ref() {
                        None => true,
                        Some(prev) => {
                            (has_rich_youtube_formats(&parsed) && !has_rich_youtube_formats(prev))
                                || youtube_total_format_count(&parsed)
                                    > youtube_total_format_count(prev)
                        }
                    };
                    if should_replace {
                        best_result = Some(parsed);
                    }
                }
                Err(parse_err) => {
                    warn!("Strategy 1 JSON parse failed for '{vid_log}': {parse_err}");
                    last_error = Some(parse_err);
                }
            },
            Err(err_msg) if is_ytdlp_cancelled_error(&err_msg) => {
                if let Some(ref vid) = video_id {
                    if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                        info!("Strategy 1 yt-dlp cancelled cleanly after PO-token InnerTube won for '{vid_log}'");
                        guard.finish(Ok(cached_it.clone()));
                        return cached_it;
                    }
                }
                info!("Strategy 1 yt-dlp cancelled cleanly for '{vid_log}' (skipping strategy 2 cache wipe)");
                let cancelled = "__YTDLP_CANCELLED__".to_string();
                guard.finish(Err(cancelled.clone()));
                return make_err_result(cancelled);
            }
            Err(err_msg) => {
                warn!("Strategy 1 yt-dlp extraction failed for '{vid_log}': {err_msg}");
                last_error = Some(err_msg);
            }
        }

        // --- Strategy 2: Clean-Cache + WebView Cookies Recovery (ONLY if 0 and 1 yielded 0 playable formats
        //     AND the request is still active or pinned) ---
        if best_result
            .as_ref()
            .map(youtube_total_format_count)
            .unwrap_or(0)
            == 0
        {
            if !is_still_relevant() {
                info!("Skipping yt-dlp strategy 2 for '{vid_log}': superseded by newer video");
                let cancelled = "__YTDLP_CANCELLED__".to_string();
                guard.finish(Err(cancelled.clone()));
                return make_err_result(cancelled);
            }
            let use_pinned_proc =
                is_pinned_download || self.is_video_pinned(video_id.as_deref(), &canonical_url);
            warn!(
                "YouTube strategy 1 failed for '{}'; escalating to strategy 2 (cache reset + cookies, pinned={})",
                vid_log, use_pinned_proc
            );
            match self
                .invoke_ytdlp_strategy(&canonical_url, vid_log, 2, use_pinned_proc)
                .await
            {
                Ok(raw_json) => {
                    match parse_ytdlp_info_json_with_strategy(&canonical_url, &raw_json, 2) {
                        Ok(parsed) => {
                            best_result = Some(parsed);
                        }
                        Err(parse_err) => {
                            warn!("Strategy 2 JSON parse failed for '{vid_log}': {parse_err}");
                            last_error = Some(parse_err);
                        }
                    }
                }
                Err(err_msg) if is_ytdlp_cancelled_error(&err_msg) => {
                    if let Some(ref vid) = video_id {
                        if let Some(cached_it) = self.lookup_cached_innertube(vid) {
                            info!("Strategy 2 yt-dlp cancelled cleanly after PO-token InnerTube won for '{vid_log}'");
                            guard.finish(Ok(cached_it.clone()));
                            return cached_it;
                        }
                    }
                    info!("Strategy 2 yt-dlp cancelled cleanly for '{vid_log}'");
                    let cancelled = "__YTDLP_CANCELLED__".to_string();
                    guard.finish(Err(cancelled.clone()));
                    return make_err_result(cancelled);
                }
                Err(err_msg) => {
                    warn!("Strategy 2 yt-dlp extraction failed for '{vid_log}': {err_msg}");
                    last_error = Some(err_msg);
                }
            }
        }

        // --- Finalize Best-Effort Result & Strict Cache Hygiene ---
        if let Some(mut final_res) = best_result {
            let total_formats = youtube_total_format_count(&final_res);
            if total_formats > 0 {
                self.cache_ytdlp_result(&canonical_url, &final_res);
                if normalize_cache_key(page_url) != normalize_cache_key(&canonical_url) {
                    self.cache_ytdlp_result(page_url, &final_res);
                }
                if self.active_fetch_gen.load(Ordering::Acquire) != expected_gen {
                    info!("yt-dlp fetch for '{canonical_url}' finished after tab switch; cached for instant reuse");
                }
                if final_res.source_url.is_empty() {
                    final_res.source_url = canonical_url;
                }
                guard.finish(Ok(final_res.clone()));
                return final_res;
            }
        }

        let err_msg = last_error
            .unwrap_or_else(|| "YouTube extraction failed across all 3 strategies".to_string());
        warn!("All 3 yt-dlp strategies failed for '{canonical_url}': {err_msg}");
        self.evict_cached_ytdlp(page_url, &canonical_url, video_id.as_deref());
        guard.finish(Err(err_msg.clone()));
        make_err_result(err_msg)
    }

    async fn probe_generic_media_page(
        &self,
        page_url: &str,
        sniffed: &[SniffedMediaInput],
        settings: &AppSettings,
    ) -> MediaFetchResult {
        let mut progressive = Vec::new();
        let mut adaptive_audio = Vec::new();
        let mut seen_urls: HashSet<String> = HashSet::new();
        let mut hls_candidates: Vec<(String, HashMap<String, String>)> = Vec::new();
        let mut direct_candidates: Vec<(String, Option<String>, HashMap<String, String>)> =
            Vec::new();

        if is_hls_url(page_url) {
            hls_candidates.push((page_url.to_string(), HashMap::new()));
        }

        for item in sniffed {
            let u = item.url.trim();
            if u.is_empty() || !seen_urls.insert(u.to_string()) {
                continue;
            }
            let mut hdrs = HashMap::new();
            if let Some(ref r) = item.referer {
                if !r.trim().is_empty() {
                    hdrs.insert("Referer".to_string(), r.trim().to_string());
                }
            }
            if let Some(ref o) = item.origin {
                if !o.trim().is_empty() {
                    hdrs.insert("Origin".to_string(), o.trim().to_string());
                }
            }
            if let Some(ref c) = item.cookie {
                if !c.trim().is_empty() {
                    hdrs.insert("Cookie".to_string(), c.trim().to_string());
                }
            }
            if let Some(ref ua) = item.user_agent {
                if !ua.trim().is_empty() {
                    hdrs.insert("User-Agent".to_string(), ua.trim().to_string());
                }
            }

            let mime_lower = item
                .mime_type
                .as_deref()
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase();
            if is_hls_url(u) || is_hls_mime(&mime_lower) {
                hls_candidates.push((u.to_string(), hdrs));
            } else if let Some(ref hls_u) = item.hls_manifest_url {
                if !hls_u.trim().is_empty() {
                    hls_candidates.push((hls_u.trim().to_string(), hdrs.clone()));
                }
            } else if mime_lower.starts_with("video/")
                || mime_lower.starts_with("audio/")
                || looks_like_direct_media_url(u)
            {
                direct_candidates.push((u.to_string(), item.mime_type.clone(), hdrs));
            }
        }

        // Probe up to 4 HLS playlists concurrently
        let hls_futs = hls_candidates
            .into_iter()
            .take(4)
            .map(|(url, hdrs)| async move {
                let res = probe_hls_playlist(&self.network, &url, &hdrs, settings).await;
                (url, hdrs, res)
            });
        let hls_results = join_all(hls_futs).await;

        let mut duration_secs: u64 = 0;
        for (_manifest_url, hdrs, res) in hls_results {
            if let Ok(hls_probe) = res {
                if hls_probe.total_duration_secs > 0.0 {
                    duration_secs = duration_secs.max(hls_probe.total_duration_secs.round() as u64);
                }
                let headers_json =
                    serde_json::to_string(&hdrs).unwrap_or_else(|_| "{}".to_string());
                for v in hls_probe.variants {
                    let ext = if v.is_fmp4 { "mp4" } else { "ts" };
                    let bytes = v.estimated_bytes;
                    let label = if !v.label.trim().is_empty() {
                        v.label.clone()
                    } else if let Some(h) = v.height {
                        format!("{h}p · HLS")
                    } else {
                        "HLS Stream".to_string()
                    };
                    progressive.push(MediaStreamFormat {
                        itag: None,
                        video_format_id: None,
                        audio_format_id: None,
                        url: v.url.clone(),
                        video_url: Some(v.url),
                        audio_url: v.audio_url.clone(),
                        paired_audio_url: v.audio_url,
                        paired_audio_mime: None,
                        paired_audio_bytes: 0,
                        mime_type: if v.is_fmp4 {
                            "video/mp4".to_string()
                        } else {
                            "video/mp2t".to_string()
                        },
                        container: ext.to_string(),
                        container_ext: ext.to_string(),
                        extension: format!(".{ext}"),
                        quality_label: label,
                        width: v.width,
                        height: v.height,
                        fps: v.fps,
                        bitrate_bps: v.bandwidth_bps,
                        content_length_bytes: bytes,
                        total_bytes: bytes,
                        size_mb: bytes_to_mb(bytes),
                        is_progressive: true,
                        has_video: true,
                        has_audio: true,
                        needs_ffmpeg_mux: false,
                        is_hls: true,
                        protocol: "hls".to_string(),
                        codec: v.codecs,
                        required_headers: hdrs.clone(),
                        http_headers_json: headers_json.clone(),
                        webpage_url: Some(page_url.to_string()),
                        is_capped_fallback: false,
                        needs_ytdlp_url_resolve: false,
                    });
                }
            }
        }

        // Add direct sniffed video/audio streams
        for (url, mime_opt, hdrs) in direct_candidates.into_iter().take(12) {
            let mime = mime_opt
                .unwrap_or_else(|| guess_mime_from_url(&url).to_string())
                .to_ascii_lowercase();
            let is_audio = mime.starts_with("audio/");
            let resolved_dot_ext = resolve_display_extension(None, &url, Some(&mime));
            let dot_ext = if resolved_dot_ext.is_empty() {
                if is_audio {
                    ".m4a".to_string()
                } else {
                    ".mp4".to_string()
                }
            } else {
                resolved_dot_ext
            };
            let ext_final = dot_ext.trim_start_matches('.').to_string();
            let headers_json = serde_json::to_string(&hdrs).unwrap_or_else(|_| "{}".to_string());
            let fmt = MediaStreamFormat {
                itag: None,
                video_format_id: None,
                audio_format_id: None,
                url: url.clone(),
                video_url: if is_audio { None } else { Some(url.clone()) },
                audio_url: if is_audio { Some(url) } else { None },
                paired_audio_url: None,
                paired_audio_mime: None,
                paired_audio_bytes: 0,
                mime_type: mime,
                container: ext_final.clone(),
                container_ext: ext_final.clone(),
                extension: dot_ext,
                quality_label: if is_audio {
                    format!("Audio · {}", ext_final.to_ascii_uppercase())
                } else {
                    format!("Direct · {}", ext_final.to_ascii_uppercase())
                },
                width: None,
                height: None,
                fps: None,
                bitrate_bps: 0,
                content_length_bytes: 0,
                total_bytes: 0,
                size_mb: 0.0,
                is_progressive: !is_audio,
                has_video: !is_audio,
                has_audio: true,
                needs_ffmpeg_mux: false,
                is_hls: false,
                protocol: "http".to_string(),
                codec: None,
                required_headers: hdrs,
                http_headers_json: headers_json,
                webpage_url: Some(page_url.to_string()),
                is_capped_fallback: false,
                needs_ytdlp_url_resolve: false,
            };
            if is_audio {
                adaptive_audio.push(fmt);
            } else {
                progressive.push(fmt);
            }
        }

        let mut default_page_hdrs: HashMap<String, String> = HashMap::new();
        for item in sniffed {
            if let Some(ref r) = item.referer {
                if !r.trim().is_empty() {
                    default_page_hdrs
                        .entry("Referer".to_string())
                        .or_insert_with(|| r.trim().to_string());
                }
            }
            if let Some(ref o) = item.origin {
                if !o.trim().is_empty() {
                    default_page_hdrs
                        .entry("Origin".to_string())
                        .or_insert_with(|| o.trim().to_string());
                }
            }
            if let Some(ref c) = item.cookie {
                if !c.trim().is_empty() {
                    default_page_hdrs
                        .entry("Cookie".to_string())
                        .or_insert_with(|| c.trim().to_string());
                }
            }
            if let Some(ref ua) = item.user_agent {
                if !ua.trim().is_empty() {
                    default_page_hdrs
                        .entry("User-Agent".to_string())
                        .or_insert_with(|| ua.trim().to_string());
                }
            }
        }
        let default_page_hdrs = strip_poisoned_browser_headers(&default_page_hdrs);

        // Handle special schemes cleanly (`magnet:`, `ed2k://`, `ftp://`)
        let page_lower = page_url.trim().to_ascii_lowercase();
        if page_lower.starts_with("magnet:")
            || page_lower.starts_with("ed2k://")
            || page_lower.starts_with("ftp://")
        {
            let probe = self.probe_download_url_core(page_url, None, settings).await;
            let proto = if page_lower.starts_with("magnet:") {
                "magnet"
            } else if page_lower.starts_with("ed2k://") {
                "ed2k"
            } else {
                "ftp"
            };
            let hdrs_json = serde_json::to_string(&default_page_hdrs)
                .unwrap_or_else(|_| "{}".to_string());
            let ext = if probe.extension.is_empty() {
                ".bin".to_string()
            } else {
                probe.extension.clone()
            };
            let fmt = MediaStreamFormat {
                itag: None,
                video_format_id: None,
                audio_format_id: None,
                url: probe.resolved_url.clone(),
                video_url: None,
                audio_url: None,
                paired_audio_url: None,
                paired_audio_mime: None,
                paired_audio_bytes: 0,
                mime_type: probe.mime_type.clone(),
                container: ext.trim_start_matches('.').to_string(),
                container_ext: ext.trim_start_matches('.').to_string(),
                extension: ext.clone(),
                quality_label: format!("Direct · {}", proto.to_ascii_uppercase()),
                width: None,
                height: None,
                fps: None,
                bitrate_bps: 0,
                content_length_bytes: probe.total_bytes,
                total_bytes: probe.total_bytes,
                size_mb: bytes_to_mb(probe.total_bytes),
                is_progressive: true,
                has_video: false,
                has_audio: false,
                needs_ffmpeg_mux: false,
                is_hls: false,
                protocol: proto.to_string(),
                codec: None,
                required_headers: default_page_hdrs,
                http_headers_json: hdrs_json,
                webpage_url: Some(page_url.to_string()),
                is_capped_fallback: false,
                needs_ytdlp_url_resolve: false,
            };
            return MediaFetchResult {
                source_url: page_url.to_string(),
                extractor: proto.to_string(),
                video_id: None,
                title: if probe.title.is_empty() {
                    probe.filename
                } else {
                    probe.title
                },
                author: None,
                thumbnail_url: None,
                duration_secs: 0,
                extension: ext,
                total_bytes: probe.total_bytes,
                progressive_streams: vec![fmt],
                adaptive_video_streams: Vec::new(),
                adaptive_audio_streams: Vec::new(),
                error: None,
            };
        }

        // If sniffed inputs yielded nothing, run the universal zero-failure HTTP/HTTPS/.onion probe
        // directly on `page_url` so the FAB can fetch ANY file, manifest, or HTML page link.
        if progressive.is_empty()
            && adaptive_audio.is_empty()
            && (page_lower.starts_with("http://") || page_lower.starts_with("https://"))
        {
            let outcome = self
                .universal_probe_http_resource(page_url, &default_page_hdrs, settings, true)
                .await;
            return outcome.into_media_fetch_result(page_url);
        }

        progressive.sort_by(|a, b| {
            b.height
                .unwrap_or(0)
                .cmp(&a.height.unwrap_or(0))
                .then_with(|| b.fps.unwrap_or(0).cmp(&a.fps.unwrap_or(0)))
                .then_with(|| b.bitrate_bps.cmp(&a.bitrate_bps))
        });

        let title = extract_url_path_basename(page_url).unwrap_or_else(|| "media".to_string());
        let top_stream = progressive.first().or_else(|| adaptive_audio.first());
        let default_extension = top_stream
            .map(|s| s.extension.clone())
            .filter(|e| !e.is_empty())
            .unwrap_or_else(|| resolve_display_extension(Some(&title), page_url, None));
        let default_total_bytes = top_stream
            .map(|s| {
                if s.total_bytes > 0 {
                    s.total_bytes
                } else {
                    s.content_length_bytes.saturating_add(s.paired_audio_bytes)
                }
            })
            .unwrap_or(0);
        MediaFetchResult {
            source_url: page_url.to_string(),
            extractor: "sniffer".to_string(),
            video_id: None,
            title,
            author: None,
            thumbnail_url: None,
            duration_secs,
            extension: default_extension,
            total_bytes: default_total_bytes,
            progressive_streams: progressive,
            adaptive_video_streams: Vec::new(),
            adaptive_audio_streams: adaptive_audio,
            error: None,
        }
    }

    /// Probes a pasted download URL (YouTube via cached `yt-dlp`, `magnet:`, `ed2k://`, or
    /// direct HTTP/HTTPS/`.onion` via `HEAD` -> `Range: bytes=0-0` fallback) and caches metadata
    /// so clicking Download starts immediately with ZERO double-fetching.
    pub async fn probe_download_url(
        &self,
        raw_url: &str,
        headers_json: Option<&str>,
        settings: &AppSettings,
    ) -> UrlProbeResult {
        let trimmed = raw_url.trim();
        let make_err = |msg: String| UrlProbeResult {
            ok: false,
            is_media_page: false,
            title: String::new(),
            filename: String::new(),
            base_name: String::new(),
            extension: String::new(),
            mime_type: String::new(),
            total_bytes: 0,
            supports_range: false,
            resolved_url: trimmed.to_string(),
            formats: Vec::new(),
            error: Some(msg),
        };

        if trimmed.is_empty() {
            return make_err("URL cannot be empty".to_string());
        }

        let lower = trimmed.to_ascii_lowercase();
        let is_http_like = lower.starts_with("http://") || lower.starts_with("https://");

        // YouTube URLs -> 10-minute TTL cached 3-strategy yt-dlp extraction (ALL qualities 2160p..144p + codecs + Audio)
        if is_http_like && Url::parse(trimmed).is_ok() && is_youtube_url(trimmed) {
            let media = self.fetch_media_formats(trimmed, &[], settings).await;
            let mut formats: Vec<MediaStreamFormat> = Vec::new();
            let mut seen_buckets: HashSet<(u32, bool, VideoCodecFamily)> = HashSet::new();

            let mut combined_video: Vec<MediaStreamFormat> = Vec::new();
            combined_video.extend(media.adaptive_video_streams.iter().cloned());
            combined_video.extend(media.progressive_streams.iter().cloned());
            combined_video.sort_by(|a, b| {
                let a_fam = VideoCodecFamily::from_raw(
                    a.codec.as_deref().unwrap_or(""),
                    &a.container_ext,
                );
                let b_fam = VideoCodecFamily::from_raw(
                    b.codec.as_deref().unwrap_or(""),
                    &b.container_ext,
                );
                b.height
                    .unwrap_or(0)
                    .cmp(&a.height.unwrap_or(0))
                    .then_with(|| b.fps.unwrap_or(0).cmp(&a.fps.unwrap_or(0)))
                    .then_with(|| b_fam.rank().cmp(&a_fam.rank()))
                    .then_with(|| u8::from(!b.is_hls).cmp(&u8::from(!a.is_hls)))
                    .then_with(|| b.bitrate_bps.cmp(&a.bitrate_bps))
            });

            for v in combined_video {
                let h = v.height.unwrap_or(0);
                let high_fps = v.fps.unwrap_or(30) >= 48;
                let fam = VideoCodecFamily::from_raw(
                    v.codec.as_deref().unwrap_or(""),
                    &v.container_ext,
                );
                if h == 0 || seen_buckets.insert((h, high_fps, fam)) {
                    formats.push(v);
                }
            }
            formats.extend(media.adaptive_audio_streams.iter().cloned());

            if formats.is_empty() {
                return make_err(
                    media
                        .error
                        .unwrap_or_else(|| "No playable YouTube streams found".to_string()),
                );
            }

            // Default top-level extension & total_bytes match recommended 1080p if available,
            // else highest available format (formats list itself stays sorted highest -> lowest -> Audio).
            let default_fmt = formats
                .iter()
                .find(|f| f.has_video && f.height == Some(1080))
                .or_else(|| formats.first());
            let top_bytes = if media.total_bytes > 0 {
                media.total_bytes
            } else {
                default_fmt
                    .map(|f| {
                        if f.total_bytes > 0 {
                            f.total_bytes
                        } else {
                            f.content_length_bytes.saturating_add(f.paired_audio_bytes)
                        }
                    })
                    .unwrap_or(0)
            };
            let title = media.title.trim().to_string();
            let ext = if !media.extension.trim().is_empty() {
                normalize_extension(&media.extension)
            } else {
                default_fmt
                    .map(|f| {
                        if !f.extension.trim().is_empty() {
                            normalize_extension(&f.extension)
                        } else {
                            normalize_extension(&f.container_ext)
                        }
                    })
                    .filter(|e| !e.is_empty())
                    .unwrap_or_else(|| ".mp4".to_string())
            };
            let top_mime = default_fmt
                .map(|f| f.mime_type.trim().to_string())
                .filter(|m| !m.is_empty())
                .unwrap_or_else(|| upgrade_generic_mime("", &ext));
            let filename = enforce_preserved_extension(
                if title.is_empty() {
                    "youtube_video"
                } else {
                    &title
                },
                &ext,
            );
            let base_name = strip_extension_suffix(&filename, &ext);

            return UrlProbeResult {
                ok: true,
                is_media_page: true,
                title: if title.is_empty() {
                    base_name.clone()
                } else {
                    title
                },
                filename,
                base_name,
                extension: ext,
                mime_type: top_mime,
                total_bytes: top_bytes,
                supports_range: true,
                resolved_url: trimmed.to_string(),
                formats,
                error: None,
            };
        }

        self.probe_download_url_core(trimmed, headers_json, settings)
            .await
    }

    /// Non-re-entrant core probe for `magnet:`, `ed2k://`, `ftp://`, and HTTP/HTTPS/`.onion` URLs.
    /// NEVER calls `fetch_media_formats`, keeping the async call graph strictly acyclic (`E0733`-free).
    async fn probe_download_url_core(
        &self,
        raw_url: &str,
        headers_json: Option<&str>,
        settings: &AppSettings,
    ) -> UrlProbeResult {
        let trimmed = raw_url.trim();
        let make_err = |msg: String| UrlProbeResult {
            ok: false,
            is_media_page: false,
            title: String::new(),
            filename: String::new(),
            base_name: String::new(),
            extension: String::new(),
            mime_type: String::new(),
            total_bytes: 0,
            supports_range: false,
            resolved_url: trimmed.to_string(),
            formats: Vec::new(),
            error: Some(msg),
        };

        if trimmed.is_empty() {
            return make_err("URL cannot be empty".to_string());
        }

        let lower = trimmed.to_ascii_lowercase();
        if lower.starts_with("magnet:") {
            let dn = extract_magnet_display_name(trimmed)
                .unwrap_or_else(|| "torrent_download".to_string());
            let name_ext = resolve_display_extension(Some(&dn), "", None);
            let filename = enforce_preserved_extension(&dn, &name_ext);
            let base_name = strip_extension_suffix(&filename, &name_ext);
            let display_ext = if !name_ext.is_empty() {
                name_ext
            } else {
                ".torrent".to_string()
            };
            return UrlProbeResult {
                ok: true,
                is_media_page: false,
                title: dn,
                filename,
                base_name,
                extension: display_ext,
                mime_type: "application/x-bittorrent".to_string(),
                total_bytes: 0,
                supports_range: true,
                resolved_url: trimmed.to_string(),
                formats: Vec::new(),
                error: None,
            };
        }

        if lower.starts_with("ed2k://") {
            match parse_ed2k_uri(trimmed) {
                Ok(uri) => {
                    let ext = resolve_display_extension_with_size(
                        Some(&uri.file_name),
                        "",
                        Some("application/octet-stream"),
                        uri.file_size,
                    );
                    let filename = enforce_preserved_extension(&uri.file_name, &ext);
                    let base_name = strip_extension_suffix(&filename, &ext);
                    let ed2k_mime = upgrade_generic_mime("application/octet-stream", &ext);
                    return UrlProbeResult {
                        ok: true,
                        is_media_page: false,
                        title: uri.file_name.clone(),
                        filename,
                        base_name,
                        extension: ext,
                        mime_type: ed2k_mime,
                        total_bytes: uri.file_size,
                        supports_range: !uri.http_mirrors.is_empty(),
                        resolved_url: trimmed.to_string(),
                        formats: Vec::new(),
                        error: None,
                    };
                }
                Err(e) => return make_err(format!("Invalid eD2k link: {e}")),
            }
        }

        if lower.starts_with("ftp://") {
            let raw_name = extract_url_path_basename(trimmed)
                .filter(|s| !is_generic_basename(s))
                .unwrap_or_else(|| "ftp_download".to_string());
            let ext = resolve_display_extension_with_size(Some(&raw_name), trimmed, None, 0);
            let (filename, base_name, dot_ext) = finalize_filename_140(&raw_name, &ext);
            let effective_mime = upgrade_generic_mime("", &dot_ext);
            let hdrs: HashMap<String, String> = HashMap::new();
            let fmt = build_direct_stream_format(
                trimmed,
                trimmed,
                &filename,
                &effective_mime,
                &dot_ext,
                0,
                "ftp",
                "Direct · FTP",
                &hdrs,
            );
            return UrlProbeResult {
                ok: true,
                is_media_page: false,
                title: base_name.clone(),
                filename,
                base_name,
                extension: dot_ext,
                mime_type: effective_mime,
                total_bytes: 0,
                supports_range: false,
                resolved_url: trimmed.to_string(),
                formats: vec![fmt],
                error: None,
            };
        }

        if !(lower.starts_with("http://") || lower.starts_with("https://")) {
            return make_err(
                "Unsupported URL scheme (expected http://, https://, ftp://, magnet:, or ed2k://)"
                    .to_string(),
            );
        }

        if Url::parse(trimmed).is_err() {
            return make_err("Malformed URL".to_string());
        }

        if is_youtube_url(trimmed) {
            return make_err("YouTube URL requires media extraction".to_string());
        }

        // Check 10-minute direct probe cache before hitting the network again
        if let Some(cached) = self.lookup_probed_metadata(trimmed) {
            let ext = if !cached.extension.trim().is_empty() {
                normalize_extension(&cached.extension)
            } else {
                resolve_display_extension_with_size(
                    Some(&cached.filename),
                    &cached.resolved_url,
                    Some(&cached.mime_type),
                    cached.total_bytes,
                )
            };
            let effective_mime = upgrade_generic_mime(&cached.mime_type, &ext);
            let base_name = strip_extension_suffix(&cached.filename, &ext);
            return UrlProbeResult {
                ok: true,
                is_media_page: false,
                title: base_name.clone(),
                filename: cached.filename,
                base_name,
                extension: ext,
                mime_type: effective_mime,
                total_bytes: cached.total_bytes,
                supports_range: cached.supports_range,
                resolved_url: cached.resolved_url,
                formats: Vec::new(),
                error: None,
            };
        }

        // Universal zero-failure HTTP/HTTPS/`.onion` probe:
        // - Coalesces concurrent triggers for the same normalized URL onto one in-flight probe.
        // - Forwards Cookie/Referer/User-Agent/Origin/Authorization on ALL probes and returned formats.
        // - Timeouts: 25s for `.onion` (cold Tor v3 rendezvous), 10s for clearnet; timeouts ALWAYS
        //   yield a working direct-download candidate (`Auto-detect on download`) so Fast Path B succeeds.
        // - `.onion`: single-roundtrip GET `Range: bytes=0-0` (falling back to HEAD only if rejected).
        // - Clearnet: 3-pass cascade `Range: bytes=0-65535` -> plain GET -> Referer/Origin/UA retry.
        // - Magic-byte sniffing (64 KiB) + Content-Disposition + HLS/DASH + HTML extractor (512 KiB).
        let custom_headers: HashMap<String, String> = headers_json
            .and_then(|raw| {
                let t = raw.trim();
                if t.is_empty() {
                    None
                } else {
                    serde_json::from_str::<HashMap<String, String>>(t).ok()
                }
            })
            .unwrap_or_default();
        let custom_headers = strip_poisoned_browser_headers(&custom_headers);

        let flight_key = normalize_cache_key(trimmed);
        enum ProbeFlightRole {
            Leader(UniversalProbeInflightTx),
            Follower(UniversalProbeInflightRx),
        }
        let role = match self.inflight_universal_probes.entry(flight_key.clone()) {
            DashEntry::Occupied(entry) => ProbeFlightRole::Follower(entry.get().clone()),
            DashEntry::Vacant(entry) => {
                let (tx, rx) = watch::channel(None);
                entry.insert(rx);
                ProbeFlightRole::Leader(tx)
            }
        };

        let tx = match role {
            ProbeFlightRole::Follower(mut rx) => {
                info!(
                    "Coalescing duplicate universal probe for '{}'",
                    truncate_url_for_log(trimmed)
                );
                loop {
                    if let Some(shared) = rx.borrow().clone() {
                        return shared;
                    }
                    if rx.changed().await.is_err() {
                        break;
                    }
                }
                if let Some(cached) = self.lookup_probed_metadata(trimmed) {
                    let ext = if !cached.extension.trim().is_empty() {
                        normalize_extension(&cached.extension)
                    } else {
                        resolve_display_extension_with_size(
                            Some(&cached.filename),
                            &cached.resolved_url,
                            Some(&cached.mime_type),
                            cached.total_bytes,
                        )
                    };
                    let effective_mime = upgrade_generic_mime(&cached.mime_type, &ext);
                    let base_name = strip_extension_suffix(&cached.filename, &ext);
                    return UrlProbeResult {
                        ok: true,
                        is_media_page: false,
                        title: base_name.clone(),
                        filename: cached.filename,
                        base_name,
                        extension: ext,
                        mime_type: effective_mime,
                        total_bytes: cached.total_bytes,
                        supports_range: cached.supports_range,
                        resolved_url: cached.resolved_url,
                        formats: Vec::new(),
                        error: None,
                    };
                }
                return build_auto_detect_outcome(
                    trimmed,
                    &custom_headers,
                    "Auto-detect on download",
                )
                .into_url_probe_result();
            }
            ProbeFlightRole::Leader(tx) => tx,
        };

        let guard = InflightUniversalProbeGuard {
            map: &self.inflight_universal_probes,
            key: flight_key,
            tx: Some(tx),
        };

        let outcome = self
            .universal_probe_http_resource(trimmed, &custom_headers, settings, true)
            .await;

        if outcome.cacheable_direct {
            self.store_probed_metadata(ProbedDownloadInfo {
                original_url: trimmed.to_string(),
                resolved_url: outcome.resolved_url.clone(),
                filename: outcome.filename.clone(),
                extension: outcome.extension.clone(),
                mime_type: outcome.mime_type.clone(),
                total_bytes: outcome.total_bytes,
                supports_range: outcome.supports_range,
                etag: outcome.etag.clone(),
                last_modified: outcome.last_modified.clone(),
                probed_at: Instant::now(),
            });
            info!(
                "Cached universal probed metadata (total_bytes={}, ext='{}', supports_range={}, filename='{}', resolved='{}')",
                outcome.total_bytes,
                outcome.extension,
                outcome.supports_range,
                outcome.filename,
                truncate_url_for_log(&outcome.resolved_url)
            );
        }

        let probe_result = outcome.into_url_probe_result();
        guard.finish(probe_result.clone());
        probe_result
    }

    async fn universal_probe_http_resource(
        &self,
        initial_url: &str,
        incoming_headers: &HashMap<String, String>,
        settings: &AppSettings,
        allow_ytdlp_fallback: bool,
    ) -> UniversalProbeOutcome {
        let forwarded_headers = strip_poisoned_browser_headers(incoming_headers);
        let mut current_url = initial_url.trim().to_string();

        for hop in 0..=1 {
            let followed_meta_refresh = hop > 0;
            let is_onion = is_onion_probe_host(&current_url);
            let probe_timeout = if is_onion {
                UNIVERSAL_PROBE_TIMEOUT_ONION
            } else if self.network.is_orbot_enabled() {
                UNIVERSAL_PROBE_TIMEOUT_ONION
            } else {
                UNIVERSAL_PROBE_TIMEOUT_CLEARNET
            };
            let resolved_ua = resolve_user_agent_for_url(&current_url, settings);

            let max_probe_attempts = if is_onion {
                ONION_PROBE_MAX_ATTEMPTS
            } else {
                1
            };
            let has_custom_referer = forwarded_headers
                .keys()
                .any(|k| k.trim().eq_ignore_ascii_case("referer"));

            // Pass 1:
            // - `.onion`: single-roundtrip GET `Range: bytes=0-0` (1 byte body; learns Content-Range,
            //   Content-Disposition, Content-Type, Accept-Ranges without stalling on 64 KiB over Tor).
            // - Clearnet: GET `Range: bytes=0-65535` for full header + magic-byte sniffing.
            let initial_mode = if is_onion {
                ProbeRequestMode::RangeGet { end_inclusive: 0 }
            } else {
                ProbeRequestMode::RangeGet {
                    end_inclusive: 65_535,
                }
            };

            let mut active_mode = initial_mode;
            let mut active_tor_proxy: Option<String> = None;
            let mut effective_hdrs = forwarded_headers.clone();
            let mut probe_resp: Option<reqwest::Response> = None;

            for probe_attempt in 0..max_probe_attempts {
                let probe_client = if is_onion {
                    match self
                        .network
                        .tor_client_for_worker(0, probe_attempt)
                        .await
                    {
                        Ok((client, proxy_url)) => {
                            active_tor_proxy = Some(proxy_url);
                            client
                        }
                        Err(NetworkError::OrbotUnavailable(msg)) => {
                            warn!(
                                "Tor .onion probe attempt {}/{} saw Orbot unavailable ({msg}) for '{}'; returning direct-download fallback candidate",
                                probe_attempt + 1,
                                max_probe_attempts,
                                truncate_url_for_log(&current_url)
                            );
                            return build_auto_detect_outcome(
                                &current_url,
                                &forwarded_headers,
                                "Auto-detect on download",
                            );
                        }
                        Err(err) => {
                            let chain = format_error_chain(&err);
                            warn!(
                                "Tor .onion probe client init failed on attempt {}/{} ({chain}) for '{}'; returning direct-download fallback candidate",
                                probe_attempt + 1,
                                max_probe_attempts,
                                truncate_url_for_log(&current_url)
                            );
                            return build_auto_detect_outcome(
                                &current_url,
                                &forwarded_headers,
                                "Auto-detect on download",
                            );
                        }
                    }
                } else {
                    match self.network.probe_client_for_url(&current_url) {
                        Ok(c) => c,
                        Err(e) => {
                            let chain = format_error_chain(&e);
                            warn!(
                                "Probe client init failed for '{}' ({chain}); returning direct-download fallback candidate",
                                truncate_url_for_log(&current_url)
                            );
                            return build_auto_detect_outcome(
                                &current_url,
                                &forwarded_headers,
                                "Auto-detect on download",
                            );
                        }
                    }
                };

                active_mode = initial_mode;
                let (mut send_res, mut pass_hdrs) = execute_probe_pass(
                    &probe_client,
                    &current_url,
                    &forwarded_headers,
                    &resolved_ua,
                    probe_timeout,
                    initial_mode,
                    false,
                )
                .await;

                // Pass 2:
                // - On `.onion` if `Range: bytes=0-0` is rejected (400/405/416/501), fall back to `HEAD`
                //   (and plain GET only if `HEAD` itself returns 405/501).
                // - On clearnet if `Range: bytes=0-65535` is rejected, retry plain GET without Range.
                if let Ok(Ok(ref resp)) = send_res {
                    let code = resp.status().as_u16();
                    if matches!(code, 400 | 405 | 416 | 501) {
                        if is_onion {
                            info!(
                                "Universal probe Pass 1 (bytes=0-0) hit HTTP {code} for '{}'; falling back to HEAD",
                                truncate_url_for_log(&current_url)
                            );
                            active_mode = ProbeRequestMode::Head;
                            let (r_head, h_head) = execute_probe_pass(
                                &probe_client,
                                &current_url,
                                &forwarded_headers,
                                &resolved_ua,
                                probe_timeout,
                                ProbeRequestMode::Head,
                                false,
                            )
                            .await;
                            send_res = r_head;
                            pass_hdrs = h_head;
                            if let Ok(Ok(ref head_resp)) = send_res {
                                let h_code = head_resp.status().as_u16();
                                if matches!(h_code, 405 | 501) {
                                    info!(
                                        "Universal probe HEAD hit HTTP {h_code} for '{}'; falling back to plain GET",
                                        truncate_url_for_log(&current_url)
                                    );
                                    active_mode = ProbeRequestMode::PlainGet;
                                    let (r2, h2) = execute_probe_pass(
                                        &probe_client,
                                        &current_url,
                                        &forwarded_headers,
                                        &resolved_ua,
                                        probe_timeout,
                                        ProbeRequestMode::PlainGet,
                                        false,
                                    )
                                    .await;
                                    send_res = r2;
                                    pass_hdrs = h2;
                                }
                            }
                        } else {
                            info!(
                                "Universal probe Pass 1 hit HTTP {code} for '{}'; retrying Pass 2 plain GET without Range",
                                truncate_url_for_log(&current_url)
                            );
                            active_mode = ProbeRequestMode::PlainGet;
                            let (r2, h2) = execute_probe_pass(
                                &probe_client,
                                &current_url,
                                &forwarded_headers,
                                &resolved_ua,
                                probe_timeout,
                                ProbeRequestMode::PlainGet,
                                false,
                            )
                            .await;
                            send_res = r2;
                            pass_hdrs = h2;
                        }
                    }
                }

                // Pass 3: On 401/403 when Referer was absent, retry once with Referer/Origin/Chrome Mobile UA
                if !has_custom_referer {
                    if let Ok(Ok(ref resp)) = send_res {
                        let code = resp.status().as_u16();
                        if matches!(code, 401 | 403) {
                            info!(
                                "Universal probe hit HTTP {code} without Referer for '{}'; retrying Pass 3 with Referer/Origin/Chrome Mobile UA",
                                truncate_url_for_log(&current_url)
                            );
                            active_mode = initial_mode;
                            let (r3, h3) = execute_probe_pass(
                                &probe_client,
                                &current_url,
                                &forwarded_headers,
                                &resolved_ua,
                                probe_timeout,
                                initial_mode,
                                true,
                            )
                            .await;
                            send_res = r3;
                            pass_hdrs = h3;
                        }
                    }
                }

                effective_hdrs = pass_hdrs;
                match send_res {
                    Ok(Ok(r)) => {
                        probe_resp = Some(r);
                        break;
                    }
                    Ok(Err(e)) => {
                        let err_chain = format_error_chain(&e);
                        let msg_lower = err_chain.to_ascii_lowercase();
                        if is_onion && is_socks5_auth_rejected_error(&msg_lower) {
                            mark_tor_socks_auth_rejected();
                        }
                        let proxy_note = active_tor_proxy
                            .as_deref()
                            .map(|p| format!(" via {p}"))
                            .unwrap_or_default();
                        if is_onion && probe_attempt + 1 < max_probe_attempts {
                            warn!(
                                "Universal .onion probe attempt {}/{} failed for '{}'{proxy_note} ({err_chain}); rotating Tor circuit_epoch={} and retrying",
                                probe_attempt + 1,
                                max_probe_attempts,
                                truncate_url_for_log(&current_url),
                                probe_attempt + 1
                            );
                            continue;
                        }
                        warn!(
                            "Universal probe request failed for '{}'{proxy_note} ({err_chain}); returning direct-download candidate",
                            truncate_url_for_log(&current_url)
                        );
                        return build_auto_detect_outcome(
                            &current_url,
                            &effective_hdrs,
                            "Auto-detect on download",
                        );
                    }
                    Err(_) => {
                        let proxy_note = active_tor_proxy
                            .as_deref()
                            .map(|p| format!(" via {p}"))
                            .unwrap_or_default();
                        if is_onion && probe_attempt + 1 < max_probe_attempts {
                            info!(
                                "Universal .onion probe attempt {}/{} timed out after {}s for '{}'{proxy_note}; rotating Tor circuit_epoch={} and retrying",
                                probe_attempt + 1,
                                max_probe_attempts,
                                probe_timeout.as_secs(),
                                truncate_url_for_log(&current_url),
                                probe_attempt + 1
                            );
                            continue;
                        }
                        info!(
                            "Universal probe timed out after {}s for '{}'{proxy_note}; returning immediate direct-download candidate",
                            probe_timeout.as_secs(),
                            truncate_url_for_log(&current_url)
                        );
                        return build_auto_detect_outcome(
                            &current_url,
                            &effective_hdrs,
                            "Auto-detect on download",
                        );
                    }
                }
            }

            let Some(mut resp) = probe_resp else {
                return build_auto_detect_outcome(
                    &current_url,
                    &effective_hdrs,
                    "Auto-detect on download",
                );
            };

            let status = resp.status();
            let final_url = resp.url().to_string();
            if !(status.is_success() || status == StatusCode::PARTIAL_CONTENT) {
                warn!(
                    "Universal probe received HTTP {} for '{}'; returning direct-download fallback candidate",
                    status.as_u16(),
                    truncate_url_for_log(&final_url)
                );
                drop(resp);
                return build_auto_detect_outcome(
                    &final_url,
                    &effective_hdrs,
                    "Auto-detect on download",
                );
            }

            let mime_type = resp
                .headers()
                .get(CONTENT_TYPE)
                .and_then(|v| v.to_str().ok())
                .map(|ct| {
                    ct.split(';')
                        .next()
                        .unwrap_or("")
                        .trim()
                        .to_ascii_lowercase()
                })
                .unwrap_or_default();
            let cd_raw = resp
                .headers()
                .get("content-disposition")
                .and_then(|v| v.to_str().ok())
                .map(|s| s.to_string());
            let cd_has_attachment = cd_raw
                .as_deref()
                .map(|s| s.to_ascii_lowercase().contains("attachment"))
                .unwrap_or(false);
            let content_disp_name = cd_raw
                .as_deref()
                .and_then(parse_content_disposition_filename);
            let etag = resp
                .headers()
                .get(ETAG)
                .and_then(|v| v.to_str().ok())
                .map(|s| s.trim())
                .filter(|s| is_strong_etag(s))
                .map(|s| s.to_string());
            let last_modified = resp
                .headers()
                .get(LAST_MODIFIED)
                .and_then(|v| v.to_str().ok())
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
                .map(|s| s.to_string());
            let accept_ranges_bytes = resp
                .headers()
                .get(ACCEPT_RANGES)
                .and_then(|v| v.to_str().ok())
                .map(|s| s.to_ascii_lowercase().contains("bytes"))
                .unwrap_or(false);

            let (total_bytes, supports_range) = if status == StatusCode::PARTIAL_CONTENT {
                if mime_type == "multipart/byteranges" {
                    (0, false)
                } else if let Some(cr) = resp
                    .headers()
                    .get(CONTENT_RANGE)
                    .and_then(|v| v.to_str().ok())
                    .and_then(parse_content_range_total)
                {
                    (cr, true)
                } else {
                    (0, accept_ranges_bytes || is_onion)
                }
            } else {
                let cl = resp
                    .headers()
                    .get(CONTENT_LENGTH)
                    .and_then(|v| v.to_str().ok())
                    .and_then(|s| s.trim().parse::<u64>().ok())
                    .unwrap_or(0);
                (cl, accept_ranges_bytes)
            };

            // Read initial sniff window (up to 64 KiB) BEFORE trusting Content-Type.
            // Skip body reads for HEAD fallbacks, exit immediately on 1-byte `.onion` 206 probes,
            // and skip body drain on `.onion` HTTP 200 responses that already expose attachment/file
            // headers so we finish in 1 Tor roundtrip without risking read-idle stalls.
            let is_head_response = active_mode == ProbeRequestMode::Head;
            let is_single_byte_range = matches!(
                active_mode,
                ProbeRequestMode::RangeGet { end_inclusive: 0 }
            ) && status == StatusCode::PARTIAL_CONTENT;
            let is_onion_direct_http200 = is_onion
                && status == StatusCode::OK
                && (cd_has_attachment
                    || content_disp_name.is_some()
                    || (!mime_type.is_empty()
                        && mime_type != "text/html"
                        && mime_type != "application/xhtml+xml"
                        && mime_type != "text/plain"));
            let mut sniff_buf: Vec<u8> = Vec::with_capacity(
                if is_head_response || is_single_byte_range || is_onion_direct_http200 {
                    16
                } else {
                    16 * 1024
                },
            );
            let body_read_timeout = if is_onion {
                Duration::from_secs(6)
            } else {
                Duration::from_secs(4)
            };
            if !is_head_response && !is_onion_direct_http200 {
                while sniff_buf.len() < UNIVERSAL_SNIFF_BODY_MAX_BYTES {
                    match tokio::time::timeout(body_read_timeout, resp.chunk()).await {
                        Ok(Ok(Some(chunk))) => {
                            let take =
                                (UNIVERSAL_SNIFF_BODY_MAX_BYTES - sniff_buf.len()).min(chunk.len());
                            sniff_buf.extend_from_slice(&chunk[..take]);
                            if is_single_byte_range {
                                break;
                            }
                            // Fast exit once binary magic or manifest signature is clear
                            if sniff_buf.len() >= 1024 {
                                let head_trim = trim_leading_ascii_ws(&sniff_buf);
                                let is_html_ish = head_trim.starts_with(b"<")
                                    || mime_type == "text/html"
                                    || mime_type == "application/xhtml+xml";
                                let is_manifest = is_hls_url(&final_url)
                                    || is_dash_url(&final_url)
                                    || head_trim.starts_with(b"#EXTM3U")
                                    || contains_ascii_ci(&sniff_buf, b"<mpd");
                                if !is_html_ish
                                    && !is_manifest
                                    && !sniff_magic_extension_universal(&sniff_buf).is_empty()
                                {
                                    break;
                                }
                            }
                        }
                        _ => break,
                    }
                }
            }

            let magic_ext = sniff_magic_extension_universal(&sniff_buf);
            let head_trim = trim_leading_ascii_ws(&sniff_buf);
            let looks_hls = is_hls_url(&final_url)
                || is_hls_mime(&mime_type)
                || head_trim.starts_with(b"#EXTM3U");
            let looks_dash = is_dash_url(&final_url)
                || mime_type == "application/dash+xml"
                || (magic_ext.is_empty()
                    && (head_trim.starts_with(b"<MPD")
                        || head_trim.starts_with(b"<mpd")
                        || (head_trim.starts_with(b"<?xml")
                            && contains_ascii_ci(&sniff_buf, b"<mpd"))));

            // 1. HLS manifest (`.m3u8` / `#EXTM3U`)
            if looks_hls {
                read_up_to_limit(&mut resp, &mut sniff_buf, UNIVERSAL_HTML_SCAN_MAX_BYTES, body_read_timeout).await;
                drop(resp);
                let text = String::from_utf8_lossy(&sniff_buf);
                let formats = parse_hls_master_formats(&final_url, &text, &effective_hdrs, &final_url);
                let raw_name = content_disp_name
                    .filter(|s| !s.trim().is_empty())
                    .or_else(|| {
                        extract_url_path_basename(&final_url).filter(|s| !is_generic_basename(s))
                    })
                    .unwrap_or_else(|| "hls_stream".to_string());
                let (filename, base_name, dot_ext) = finalize_filename_140(&raw_name, ".mp4");
                return UniversalProbeOutcome {
                    is_media_page: true,
                    cacheable_direct: false,
                    extractor: "hls".to_string(),
                    title: base_name.clone(),
                    filename,
                    base_name,
                    extension: dot_ext,
                    mime_type: "application/vnd.apple.mpegurl".to_string(),
                    total_bytes: 0,
                    supports_range: false,
                    resolved_url: final_url,
                    etag,
                    last_modified,
                    formats,
                };
            }

            // 2. DASH manifest (`.mpd` / `<MPD`)
            if looks_dash {
                read_up_to_limit(&mut resp, &mut sniff_buf, UNIVERSAL_HTML_SCAN_MAX_BYTES, body_read_timeout).await;
                drop(resp);
                let text = String::from_utf8_lossy(&sniff_buf);
                let formats = parse_dash_mpd_formats(&final_url, &text, &effective_hdrs, &final_url);
                let raw_name = content_disp_name
                    .as_deref()
                    .filter(|s| !s.trim().is_empty())
                    .unwrap_or("dash_stream");
                let (filename, base_name, dot_ext) = finalize_filename_140(raw_name, ".mp4");
                return UniversalProbeOutcome {
                    is_media_page: true,
                    cacheable_direct: false,
                    extractor: "dash".to_string(),
                    title: base_name.clone(),
                    filename,
                    base_name,
                    extension: dot_ext,
                    mime_type: "application/dash+xml".to_string(),
                    total_bytes: 0,
                    supports_range: false,
                    resolved_url: final_url,
                    etag,
                    last_modified,
                    formats,
                };
            }

            let is_mime_html =
                mime_type == "text/html" || mime_type == "application/xhtml+xml";
            let is_non_html_explicit_mime = !mime_type.is_empty()
                && !is_mime_html
                && mime_type != "application/octet-stream"
                && mime_type != "binary/octet-stream"
                && mime_type != "text/plain";
            let is_body_html = magic_ext.is_empty()
                && (is_mime_html
                    || starts_with_ascii_ci(head_trim, b"<!doctype html")
                    || starts_with_ascii_ci(head_trim, b"<html"));

            // 3. Direct File (Content-Disposition attachment/filename, binary magic bytes, or non-HTML MIME)
            if cd_has_attachment
                || content_disp_name.is_some()
                || !magic_ext.is_empty()
                || is_non_html_explicit_mime
                || !is_body_html
            {
                drop(resp);
                let (filename, base_name, dot_ext) = resolve_universal_filename(
                    content_disp_name.as_deref(),
                    &final_url,
                    &mime_type,
                    magic_ext,
                    total_bytes,
                );
                let effective_mime = upgrade_generic_mime(&mime_type, &dot_ext);
                let label = if !dot_ext.is_empty() {
                    format!("Direct · {}", dot_ext.trim_start_matches('.').to_ascii_uppercase())
                } else {
                    "Direct File".to_string()
                };
                let fmt = build_direct_stream_format(
                    &final_url,
                    &final_url,
                    &filename,
                    &effective_mime,
                    &dot_ext,
                    total_bytes,
                    "http",
                    &label,
                    &effective_hdrs,
                );
                return UniversalProbeOutcome {
                    is_media_page: false,
                    cacheable_direct: true,
                    extractor: "direct".to_string(),
                    title: base_name.clone(),
                    filename,
                    base_name,
                    extension: dot_ext,
                    mime_type: effective_mime,
                    total_bytes,
                    supports_range,
                    resolved_url: final_url,
                    etag,
                    last_modified,
                    formats: vec![fmt],
                };
            }

            // 4. HTML page: read up to 512 KiB, follow 1-hop meta-refresh, extract media & file links.
            if !is_head_response && !is_single_byte_range {
                read_up_to_limit(
                    &mut resp,
                    &mut sniff_buf,
                    UNIVERSAL_HTML_SCAN_MAX_BYTES,
                    body_read_timeout,
                )
                .await;
            }
            drop(resp);
            let html = String::from_utf8_lossy(&sniff_buf);

            if !followed_meta_refresh {
                if let Some(refresh_url) = extract_meta_refresh_url(&html, &final_url) {
                    if refresh_url != final_url {
                        info!(
                            "Universal probe following 1-hop meta refresh: '{}' -> '{}'",
                            truncate_url_for_log(&final_url),
                            truncate_url_for_log(&refresh_url)
                        );
                        current_url = refresh_url;
                        continue;
                    }
                }
            }

            let extracted =
                extract_html_media_and_file_links(&html, &final_url, &effective_hdrs);
            if !extracted.is_empty() {
                let first = &extracted[0];
                let raw_name = extract_url_path_basename(&first.url)
                    .filter(|s| !is_generic_basename(s))
                    .unwrap_or_else(|| "media".to_string());
                let ext = if !first.extension.is_empty() {
                    first.extension.clone()
                } else {
                    ".mp4".to_string()
                };
                let (filename, base_name, dot_ext) = finalize_filename_140(&raw_name, &ext);
                return UniversalProbeOutcome {
                    is_media_page: true,
                    cacheable_direct: false,
                    extractor: "html".to_string(),
                    title: base_name.clone(),
                    filename,
                    base_name,
                    extension: dot_ext,
                    mime_type: first.mime_type.clone(),
                    total_bytes: first.total_bytes,
                    supports_range: false,
                    resolved_url: final_url,
                    etag: None,
                    last_modified: None,
                    formats: extracted,
                };
            }

            // Static HTML yielded no links -> try yt-dlp on clearnet URLs if enabled
            if allow_ytdlp_fallback && !is_onion {
                if let Ok(Ok(raw_json)) = tokio::time::timeout(
                    Duration::from_secs(8),
                    self.invoke_ytdlp_strategy(&final_url, "generic", 1, false),
                )
                .await
                {
                    if let Ok(parsed) = parse_ytdlp_info_json(&final_url, &raw_json) {
                        let mut fmts = Vec::new();
                        fmts.extend(parsed.adaptive_video_streams);
                        fmts.extend(parsed.progressive_streams);
                        fmts.extend(parsed.adaptive_audio_streams);
                        if !fmts.is_empty() {
                            let ext = if parsed.extension.is_empty() {
                                ".mp4".to_string()
                            } else {
                                parsed.extension
                            };
                            let title = if parsed.title.is_empty() {
                                "media".to_string()
                            } else {
                                parsed.title
                            };
                            let (filename, base_name, dot_ext) = finalize_filename_140(&title, &ext);
                            return UniversalProbeOutcome {
                                is_media_page: true,
                                cacheable_direct: false,
                                extractor: "yt-dlp".to_string(),
                                title: base_name.clone(),
                                filename,
                                base_name,
                                extension: dot_ext,
                                mime_type: fmts[0].mime_type.clone(),
                                total_bytes: parsed.total_bytes,
                                supports_range: true,
                                resolved_url: final_url,
                                etag: None,
                                last_modified: None,
                                formats: fmts,
                            };
                        }
                    }
                }
            }

            // ZERO DEAD-END GUARANTEE: return fallback "Direct File / Page Download" candidate
            return build_auto_detect_outcome(
                &final_url,
                &effective_hdrs,
                "Direct File / Page Download",
            );
        }

        // Unreachable in normal flow (hop 1 always returns), retained as a non-panicking fallback.
        build_auto_detect_outcome(&current_url, &forwarded_headers, "Direct File / Page Download")
    }

    /// Triggers native `ffmpeg` stream-copy muxing (`-c copy -movflags +faststart`) when bundled.
    pub async fn mux_video_audio_with_ffmpeg(
        &self,
        video_path: &str,
        audio_path: &str,
        output_path: &str,
        settings: &AppSettings,
    ) -> Result<(), ProtocolError> {
        let ffmpeg_bin = self.tools_dir.join("ffmpeg");
        let args = vec![
            "-y".to_string(),
            "-i".to_string(),
            video_path.to_string(),
            "-i".to_string(),
            audio_path.to_string(),
            "-c".to_string(),
            "copy".to_string(),
            "-movflags".to_string(),
            "+faststart".to_string(),
            output_path.to_string(),
        ];

        let (code, log_out) = run_supervised_tool(&ffmpeg_bin, &args, None, settings, 300).await?;
        if code != 0 {
            return Err(ProtocolError::ToolError(format!(
                "ffmpeg mux exited with code {code}: {}",
                log_out.chars().take(240).collect::<String>()
            )));
        }
        info!("ffmpeg lossless mux completed: {output_path}");
        Ok(())
    }
}

/// Executes a single HTTP/HTTPS/`.onion` probe pass with forwarded auth/context headers,
/// `Range: bytes=0-0` (`.onion`) / `Range: bytes=0-65535` (clearnet) / `HEAD` / plain `GET`,
/// and optional anti-hotlink `Origin`/`Referer`/UA overrides.
async fn execute_probe_pass(
    probe_client: &reqwest::Client,
    target: &str,
    forwarded_headers: &HashMap<String, String>,
    resolved_ua: &str,
    probe_timeout: Duration,
    mode: ProbeRequestMode,
    add_origin_referer: bool,
) -> (
    Result<Result<reqwest::Response, reqwest::Error>, tokio::time::error::Elapsed>,
    HashMap<String, String>,
) {
    let mut builder = match mode {
        ProbeRequestMode::Head => probe_client.head(target),
        ProbeRequestMode::PlainGet => probe_client.get(target),
        ProbeRequestMode::RangeGet { end_inclusive } => probe_client
            .get(target)
            .header("Range", format!("bytes=0-{end_inclusive}")),
    };
    let mut eff_headers = forwarded_headers.clone();
    if add_origin_referer {
        if let Ok(parsed) = Url::parse(target) {
            if let Some(host) = parsed.host_str() {
                let origin = format!("{}://{host}", parsed.scheme());
                let referer = format!("{origin}/");
                eff_headers
                    .entry("Origin".to_string())
                    .or_insert_with(|| origin.clone());
                eff_headers
                    .entry("Referer".to_string())
                    .or_insert_with(|| referer.clone());
            }
        }
        eff_headers
            .entry("User-Agent".to_string())
            .or_insert_with(|| CHROME_MOBILE_FALLBACK_UA.to_string());
    }

    let has_ua = eff_headers
        .keys()
        .any(|k| k.trim().eq_ignore_ascii_case("user-agent"));
    let has_ch_ua = eff_headers
        .keys()
        .any(|k| k.trim().eq_ignore_ascii_case("sec-ch-ua"));
    let has_ch_mob = eff_headers
        .keys()
        .any(|k| k.trim().eq_ignore_ascii_case("sec-ch-ua-mobile"));
    let has_ch_plat = eff_headers
        .keys()
        .any(|k| k.trim().eq_ignore_ascii_case("sec-ch-ua-platform"));
    let eff_ua = eff_headers
        .iter()
        .find(|(k, _)| k.trim().eq_ignore_ascii_case("user-agent"))
        .map(|(_, v)| v.trim())
        .filter(|v| !v.is_empty())
        .unwrap_or(resolved_ua);
    let hints = resolve_client_hints_for_ua(eff_ua);
    if !has_ua {
        if let Ok(val) = HeaderValue::from_str(resolved_ua) {
            builder = builder.header(USER_AGENT, val);
        }
    }
    if let Some(h) = hints {
        if !has_ch_ua {
            builder = builder.header("sec-ch-ua", h.sec_ch_ua);
        }
        if !has_ch_mob {
            builder = builder.header("sec-ch-ua-mobile", h.sec_ch_ua_mobile);
        }
        if !has_ch_plat {
            builder = builder.header("sec-ch-ua-platform", h.sec_ch_ua_platform);
        }
    }
    for (k, v) in &eff_headers {
        let lk = k.trim().to_ascii_lowercase();
        if is_poisoned_browser_header_name(&lk) {
            continue;
        }
        if let (Ok(name), Ok(val)) = (
            HeaderName::from_bytes(lk.as_bytes()),
            HeaderValue::from_str(v.trim()),
        ) {
            builder = builder.header(name, val);
        }
    }
    (
        tokio::time::timeout(probe_timeout, builder.send()).await,
        eff_headers,
    )
}

// ============================================================================
// Pure Rust YTDLnis-style `yt-dlp --dump-single-json` Parser
// ============================================================================

#[derive(Debug, Clone)]
pub(crate) struct RawYtDlpFormat {
    pub(crate) format_id: String,
    pub(crate) itag: Option<u32>,
    pub(crate) url: String,
    pub(crate) ext: String,
    pub(crate) vcodec: String,
    pub(crate) acodec: String,
    pub(crate) width: Option<u32>,
    pub(crate) height: Option<u32>,
    pub(crate) fps: Option<f64>,
    pub(crate) tbr_kbps: f64,
    pub(crate) abr_kbps: f64,
    pub(crate) total_bytes: u64,
    pub(crate) protocol: String,
    pub(crate) is_hls: bool,
    pub(crate) has_video: bool,
    pub(crate) has_audio: bool,
    pub(crate) needs_ytdlp_url_resolve: bool,
    pub(crate) http_headers: HashMap<String, String>,
}

pub(crate) struct ParsedYouTubeMeta {
    pub(crate) extractor: String,
    pub(crate) video_id: Option<String>,
    pub(crate) webpage_url: String,
    pub(crate) title: String,
    pub(crate) author: Option<String>,
    pub(crate) thumbnail_url: Option<String>,
    pub(crate) duration_secs: u64,
    pub(crate) strategy: i32,
}

/// Parses raw `yt-dlp --dump-single-json` output into our unified `MediaFetchResult`, returning
/// ALL available YouTube resolutions (`2160p 4K` down to `144p`) grouped by `(tier_p, is_high_fps,
/// codec_family)` (`H.264 MP4`, `VP9 WebM`, `AV1 MP4`) + Audio-Only (`Audio · M4A`, `Audio · Opus`),
/// sorted descending with paired audio tracks and exact `yt-dlp` `http_headers`.
pub fn parse_ytdlp_info_json(source_url: &str, raw_json: &str) -> Result<MediaFetchResult, String> {
    parse_ytdlp_info_json_with_strategy(source_url, raw_json, -1)
}

pub fn parse_ytdlp_info_json_with_strategy(
    source_url: &str,
    raw_json: &str,
    strategy: i32,
) -> Result<MediaFetchResult, String> {
    let root: Value = serde_json::from_str(raw_json)
        .map_err(|e| format!("Invalid yt-dlp JSON payload: {e}"))?;

    let video_id = root
        .get("id")
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .or_else(|| extract_youtube_video_id(source_url));

    let webpage_url = root
        .get("webpage_url")
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .or_else(|| {
            video_id
                .as_deref()
                .map(|vid| format!("https://www.youtube.com/watch?v={vid}"))
        })
        .unwrap_or_else(|| source_url.trim().to_string());

    let title = root
        .get("title")
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "YouTube Video".to_string());

    let author = root
        .get("uploader")
        .or_else(|| root.get("channel"))
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());

    let thumbnail_url = root
        .get("thumbnail")
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .or_else(|| {
            video_id
                .as_deref()
                .map(|vid| format!("https://i.ytimg.com/vi/{vid}/hqdefault.jpg"))
        });

    let duration_f64 = root
        .get("duration")
        .and_then(|v| v.as_f64())
        .unwrap_or(0.0)
        .max(0.0);
    let duration_secs = duration_f64.round() as u64;

    let formats_arr = root
        .get("formats")
        .and_then(|v| v.as_array())
        .ok_or_else(|| "yt-dlp JSON missing 'formats' array".to_string())?;

    let mut base_http_headers: HashMap<String, String> = HashMap::new();
    if let Some(root_hdrs) = root.get("http_headers").and_then(|v| v.as_object()) {
        collect_sanitized_http_headers(&mut base_http_headers, root_hdrs);
    }

    let mut raw_formats: Vec<RawYtDlpFormat> = Vec::with_capacity(formats_arr.len());
    let mut checked_video_ua = false;

    for entry in formats_arr {
        let format_id = entry
            .get("format_id")
            .and_then(|v| v.as_str())
            .map(|s| s.trim().to_string())
            .unwrap_or_default();
        let url = entry
            .get("url")
            .and_then(|v| v.as_str())
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .or_else(|| {
                entry
                    .get("manifest_url")
                    .and_then(|v| v.as_str())
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
            })
            .unwrap_or_default();
        if format_id.is_empty() || url.is_empty() {
            continue;
        }

        let ext = entry
            .get("ext")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        let format_note = entry
            .get("format_note")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        let resolution_str = entry
            .get("resolution")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        let vcodec_val = entry.get("vcodec");
        let acodec_val = entry.get("acodec");
        let vcodec_explicit_none = is_explicit_none_codec(vcodec_val);
        let acodec_explicit_none = is_explicit_none_codec(acodec_val);
        let vcodec = clean_codec_value(vcodec_val);
        let acodec = clean_codec_value(acodec_val);

        // Skip storyboard / image-only / DRM / empty-codec entries
        if ext == "mhtml"
            || ext == "jpg"
            || ext == "jpeg"
            || ext == "webp"
            || ext == "png"
            || format_note.contains("storyboard")
            || (vcodec_explicit_none && acodec_explicit_none)
        {
            continue;
        }
        if entry
            .get("has_drm")
            .and_then(|v| v.as_bool())
            .unwrap_or(false)
        {
            continue;
        }

        let raw_protocol = entry
            .get("protocol")
            .and_then(|v| v.as_str())
            .unwrap_or("https")
            .trim()
            .to_ascii_lowercase();
        let url_lower = url.to_ascii_lowercase();
        let is_hls = raw_protocol.contains("m3u8")
            || raw_protocol.contains("dash")
            || is_hls_url(&url)
            || url_lower.contains(".m3u8")
            || url_lower.contains("manifest.googlevideo.com");
        let protocol = if raw_protocol.contains("m3u8")
            || is_hls_url(&url)
            || url_lower.contains(".m3u8")
            || url_lower.contains("manifest.googlevideo.com")
        {
            "m3u8_native".to_string()
        } else if raw_protocol.contains("dash") {
            "http_dash_segments".to_string()
        } else {
            "https".to_string()
        };

        let width = entry
            .get("width")
            .and_then(|v| v.as_u64())
            .filter(|&w| w > 0)
            .map(|w| w as u32);
        let raw_height = entry
            .get("height")
            .and_then(|v| v.as_u64())
            .filter(|&h| h > 0)
            .map(|h| h as u32);

        // Accept ultrawide videos (`height >= 72 || width >= 128`) and vertical Shorts while
        // discarding tiny non-video storyboard frames (`height < 72 && width < 128`).
        if let Some(rh) = raw_height {
            if rh < 72 && width.unwrap_or(0) < 128 {
                continue;
            }
        }
        let parsed_height = raw_height
            .or_else(|| parse_height_from_text(&resolution_str))
            .or_else(|| parse_height_from_text(&format_note));
        let tier_height = resolve_youtube_standard_tier(width, parsed_height);

        let fps = entry
            .get("fps")
            .and_then(|v| v.as_f64())
            .filter(|&f| f > 0.0)
            .or_else(|| parse_fps_from_note(&format_note));

        let vbr_kbps = entry
            .get("vbr")
            .and_then(|v| v.as_f64())
            .unwrap_or(0.0)
            .max(0.0);
        let abr_kbps = entry
            .get("abr")
            .and_then(|v| v.as_f64())
            .unwrap_or(0.0)
            .max(0.0);
        let tbr_kbps = entry
            .get("tbr")
            .and_then(|v| v.as_f64())
            .unwrap_or(0.0)
            .max(0.0)
            .max(vbr_kbps + abr_kbps);

        let vcodec_present = !vcodec.is_empty();
        let acodec_present = !acodec.is_empty();
        let is_audio_only_hint = resolution_str.contains("audio only")
            || format_note.contains("audio only")
            || (vcodec_explicit_none && acodec_present)
            || (!vcodec_present
                && tier_height.is_none()
                && (acodec_present
                    || matches!(
                        ext.as_str(),
                        "m4a" | "mp3" | "opus" | "ogg" | "aac" | "flac" | "weba"
                    )
                    || abr_kbps > 0.0));

        let has_video = !is_audio_only_hint && !vcodec_explicit_none && tier_height.is_some();
        let has_audio = is_audio_only_hint
            || acodec_present
            || (has_video && is_hls && acodec_val.is_none() && vcodec_present);
        if !has_video && !has_audio {
            continue;
        }

        let filesize = entry
            .get("filesize")
            .and_then(|v| v.as_u64())
            .filter(|&n| n > 0)
            .or_else(|| {
                entry
                    .get("filesize_approx")
                    .and_then(|v| v.as_u64())
                    .filter(|&n| n > 0)
            })
            .or_else(|| extract_gvs_clen(&url).filter(|&n| n > 0))
            .unwrap_or_else(|| {
                let effective_kbps = if tbr_kbps > 0.0 { tbr_kbps } else { abr_kbps };
                if effective_kbps > 0.0 && duration_f64 > 0.0 {
                    ((effective_kbps * 1000.0 / 8.0) * duration_f64) as u64
                } else {
                    0
                }
            });

        let mut http_headers = base_http_headers.clone();
        if let Some(hdr_obj) = entry.get("http_headers").and_then(|v| v.as_object()) {
            collect_sanitized_http_headers(&mut http_headers, hdr_obj);
        }
        if has_video && !checked_video_ua {
            checked_video_ua = true;
            let ua_val = http_headers
                .iter()
                .find(|(k, _)| k.eq_ignore_ascii_case("user-agent"))
                .map(|(_, v)| v.as_str())
                .unwrap_or("");
            if let Some(gvs_client) = extract_gvs_client_name(&url) {
                let ua_lower = ua_val.to_ascii_lowercase();
                let mismatched = if ua_val.is_empty() {
                    true
                } else {
                    match gvs_client.as_str() {
                        "IOS" => !ua_lower.contains("iphone") && !ua_lower.contains("ios") && !ua_lower.contains("cfnetwork"),
                        "ANDROID" | "ANDROID_VR" => !ua_lower.contains("android") && !ua_lower.contains("youtube"),
                        _ => false,
                    }
                };
                if mismatched {
                    warn!(
                        "yt-dlp video format '{}' (c={}) has missing/mismatched User-Agent (present={})",
                        format_id,
                        gvs_client,
                        !ua_val.is_empty()
                    );
                }
            }
        }

        let itag = format_id
            .split('-')
            .next()
            .and_then(|s| s.parse::<u32>().ok())
            .or_else(|| extract_gvs_itag(&url));

        raw_formats.push(RawYtDlpFormat {
            format_id,
            itag,
            url,
            ext,
            vcodec,
            acodec,
            width,
            height: tier_height,
            fps,
            tbr_kbps,
            abr_kbps,
            total_bytes: filesize,
            protocol,
            is_hls,
            has_video,
            has_audio,
            needs_ytdlp_url_resolve: false,
            http_headers,
        });
    }

    if raw_formats.is_empty() {
        return Err("yt-dlp returned zero playable media formats".to_string());
    }

    build_youtube_media_result(
        ParsedYouTubeMeta {
            extractor: "yt-dlp".to_string(),
            video_id,
            webpage_url,
            title,
            author,
            thumbnail_url,
            duration_secs,
            strategy,
        },
        raw_formats,
    )
}

pub(crate) fn parse_json_u64(val: Option<&Value>) -> Option<u64> {
    let v = val?;
    v.as_u64()
        .or_else(|| v.as_f64().filter(|f| *f >= 0.0).map(|f| f as u64))
        .or_else(|| v.as_str().and_then(|s| s.trim().parse::<u64>().ok()))
}

pub(crate) fn parse_json_f64(val: Option<&Value>) -> Option<f64> {
    let v = val?;
    v.as_f64()
        .or_else(|| v.as_u64().map(|n| n as f64))
        .or_else(|| v.as_str().and_then(|s| s.trim().parse::<f64>().ok()))
}

pub(crate) fn split_mime_and_codecs(mime_raw: &str) -> (String, String, String) {
    let mime_base = mime_raw
        .split(';')
        .next()
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let mut vcodec = String::new();
    let mut acodec = String::new();

    let lower = mime_raw.to_ascii_lowercase();
    if let Some(idx) = lower.find("codecs=") {
        let after = &mime_raw[idx + 7..];
        let quoted = after
            .trim_start()
            .trim_start_matches(['"', '\''])
            .split(['"', '\'', ';'])
            .next()
            .unwrap_or("");
        for token in quoted.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            let tl = token.to_ascii_lowercase();
            if tl.starts_with("avc")
                || tl.starts_with("h264")
                || tl.starts_with("vp9")
                || tl.starts_with("vp09")
                || tl.starts_with("vp8")
                || tl.starts_with("av01")
                || tl.starts_with("av1")
                || tl.starts_with("hev")
                || tl.starts_with("hvc")
            {
                if vcodec.is_empty() {
                    vcodec = token.to_string();
                }
            } else if tl.starts_with("mp4a")
                || tl.contains("aac")
                || tl.contains("opus")
                || tl.contains("vorbis")
                || tl.contains("ec-3")
                || tl.contains("ac-3")
                || tl.contains("flac")
                || tl.contains("mp3")
            {
                if acodec.is_empty() {
                    acodec = token.to_string();
                }
            }
        }
    }

    (mime_base, vcodec, acodec)
}

/// Instantly parses Chromium WebView's live `ytInitialPlayerResponse` JSON into the exact same
/// `(tier_p, is_high_fps, codec_family)` quality buckets returned by `yt-dlp`, using
/// `ytdlp://resolve/<vid>/<format_id>` placeholders so taps on Download wait seamlessly on the
/// background `yt-dlp` signed-URL fetch.
pub fn parse_browser_player_response_json(
    video_id_hint: &str,
    webpage_url: &str,
    raw_json: &str,
) -> Result<MediaFetchResult, String> {
    let root: Value = serde_json::from_str(raw_json)
        .map_err(|e| format!("Invalid browser playerResponse JSON: {e}"))?;
    let pr = root.get("playerResponse").unwrap_or(&root);

    let video_details = pr.get("videoDetails");
    let streaming_data = pr
        .get("streamingData")
        .ok_or_else(|| "Browser playerResponse missing streamingData".to_string())?;

    let hint_trimmed = video_id_hint.trim();
    let json_vid = video_details
        .and_then(|v| v.get("videoId"))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string);

    if is_valid_youtube_id(hint_trimmed) {
        if let Some(ref jv) = json_vid {
            if jv != hint_trimmed {
                return Err(format!(
                    "Stale browser playerResponse videoId mismatch ({jv} != {hint_trimmed})"
                ));
            }
        }
    }

    let video_id = json_vid
        .or_else(|| is_valid_youtube_id(hint_trimmed).then(|| hint_trimmed.to_string()))
        .or_else(|| extract_youtube_video_id(webpage_url));
    let vid_str = video_id
        .clone()
        .ok_or_else(|| "Browser playerResponse missing videoId".to_string())?;

    let canonical_webpage = if is_valid_youtube_id(&vid_str) {
        format!("https://www.youtube.com/watch?v={vid_str}")
    } else {
        webpage_url.trim().to_string()
    };

    let title = video_details
        .and_then(|v| v.get("title"))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .unwrap_or_else(|| "YouTube Video".to_string());

    let author = video_details
        .and_then(|v| v.get("author"))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string);

    let thumbnail_url = video_details
        .and_then(|v| v.get("thumbnail"))
        .and_then(|v| v.get("thumbnails"))
        .and_then(|v| v.as_array())
        .and_then(|arr| arr.last())
        .and_then(|t| t.get("url"))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .or_else(|| Some(format!("https://i.ytimg.com/vi/{vid_str}/hqdefault.jpg")));

    let duration_f64 = parse_json_f64(video_details.and_then(|v| v.get("lengthSeconds")))
        .unwrap_or(0.0)
        .max(0.0);
    let duration_secs = duration_f64.round() as u64;

    let adaptive_arr = streaming_data
        .get("adaptiveFormats")
        .and_then(|v| v.as_array())
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let progressive_arr = streaming_data
        .get("formats")
        .and_then(|v| v.as_array())
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let page_origin = Url::parse(webpage_url)
        .ok()
        .and_then(|u| u.host_str().map(|h| h.to_ascii_lowercase()))
        .map(|h| {
            if h.starts_with("m.") {
                "https://m.youtube.com"
            } else {
                "https://www.youtube.com"
            }
        })
        .unwrap_or("https://m.youtube.com");

    let mut raw_formats: Vec<RawYtDlpFormat> =
        Vec::with_capacity(adaptive_arr.len() + progressive_arr.len());

    let mut push_entry = |entry: &Value, is_progressive_bucket: bool| {
        let Some(itag_u64) = entry.get("itag").and_then(|v| v.as_u64()) else {
            return;
        };
        let itag_u32 = itag_u64 as u32;
        if entry
            .get("drmFamilies")
            .and_then(|v| v.as_array())
            .map(|a| !a.is_empty())
            .unwrap_or(false)
        {
            return;
        }
        let mime_raw = entry
            .get("mimeType")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        let (mime_base, mut vcodec, mut acodec) = split_mime_and_codecs(mime_raw);
        if mime_base.is_empty() || mime_base.starts_with("image/") {
            return;
        }

        let is_video_mime = mime_base.starts_with("video/");
        let is_audio_mime = mime_base.starts_with("audio/");
        if !is_video_mime && !is_audio_mime {
            return;
        }

        if is_video_mime && vcodec.is_empty() {
            vcodec = if mime_base.contains("webm") {
                "vp9".to_string()
            } else {
                "avc1".to_string()
            };
        }
        if (is_audio_mime || is_progressive_bucket) && acodec.is_empty() {
            acodec = if mime_base.contains("webm") {
                "opus".to_string()
            } else {
                "mp4a.40.2".to_string()
            };
        }

        let ext = if is_audio_mime {
            if mime_base.contains("webm") {
                "webm".to_string()
            } else {
                "m4a".to_string()
            }
        } else if mime_base.contains("webm") {
            "webm".to_string()
        } else {
            "mp4".to_string()
        };

        let width = entry
            .get("width")
            .and_then(|v| v.as_u64())
            .filter(|&w| w > 0)
            .map(|w| w as u32);
        let raw_height = entry
            .get("height")
            .and_then(|v| v.as_u64())
            .filter(|&h| h > 0)
            .map(|h| h as u32);
        if is_video_mime {
            if let Some(rh) = raw_height {
                if rh < 72 && width.unwrap_or(0) < 128 {
                    return;
                }
            }
        }
        let quality_label_hint = entry
            .get("qualityLabel")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        let parsed_height = raw_height.or_else(|| parse_height_from_text(quality_label_hint));
        let tier_height = if is_video_mime {
            resolve_youtube_standard_tier(width, parsed_height)
        } else {
            None
        };

        let has_video = is_video_mime && tier_height.is_some();
        let has_audio = is_audio_mime || is_progressive_bucket || !acodec.is_empty();
        if !has_video && !has_audio {
            return;
        }

        let fps = entry
            .get("fps")
            .and_then(|v| v.as_f64())
            .filter(|&f| f > 0.0)
            .or_else(|| parse_fps_from_note(quality_label_hint));

        let bitrate_bps = parse_json_u64(entry.get("averageBitrate"))
            .or_else(|| parse_json_u64(entry.get("bitrate")))
            .unwrap_or(0);
        let kbps = (bitrate_bps as f64) / 1000.0;
        let total_bytes = parse_json_u64(entry.get("contentLength"))
            .filter(|&n| n > 0)
            .unwrap_or_else(|| {
                if bitrate_bps > 0 && duration_f64 > 0.0 {
                    (((bitrate_bps as f64) / 8.0) * duration_f64) as u64
                } else {
                    0
                }
            });

        let has_cipher = entry
            .get("signatureCipher")
            .or_else(|| entry.get("cipher"))
            .and_then(|v| v.as_str())
            .is_some_and(|s| !s.trim().is_empty());
        let direct_url = if !has_cipher {
            entry
                .get("url")
                .and_then(|v| v.as_str())
                .map(str::trim)
                .filter(|s| {
                    (s.starts_with("https://") || s.starts_with("http://"))
                        && !is_sabr_or_youtube_hls_url(s, DownloadProtocol::YouTube)
                })
                .map(strip_gvs_transient_params)
        } else {
            None
        };

        let format_id = itag_u32.to_string();
        let (stream_url, needs_resolve, headers) = if let Some(resolved_direct) = direct_url {
            let mut hdrs = HashMap::new();
            hdrs.insert("Origin".to_string(), page_origin.to_string());
            hdrs.insert("Referer".to_string(), format!("{page_origin}/"));
            hdrs.insert("Accept".to_string(), "*/*".to_string());
            hdrs.insert("Accept-Encoding".to_string(), "identity".to_string());
            (resolved_direct, false, hdrs)
        } else {
            (
                format!("ytdlp://resolve/{vid_str}/{format_id}"),
                true,
                HashMap::new(),
            )
        };

        raw_formats.push(RawYtDlpFormat {
            url: stream_url,
            format_id,
            itag: Some(itag_u32),
            ext,
            vcodec,
            acodec,
            width,
            height: tier_height,
            fps,
            tbr_kbps: kbps,
            abr_kbps: if has_audio && !has_video { kbps } else { 0.0 },
            total_bytes,
            protocol: "https".to_string(),
            is_hls: false,
            has_video,
            has_audio,
            needs_ytdlp_url_resolve: needs_resolve,
            http_headers: headers,
        });
    };

    for entry in adaptive_arr {
        push_entry(entry, false);
    }
    for entry in progressive_arr {
        push_entry(entry, true);
    }

    if raw_formats.is_empty() {
        return Err("Browser playerResponse contained zero playable formats".to_string());
    }

    build_youtube_media_result(
        ParsedYouTubeMeta {
            extractor: "youtube-instant".to_string(),
            video_id,
            webpage_url: canonical_webpage,
            title,
            author,
            thumbnail_url,
            duration_secs,
            strategy: -2,
        },
        raw_formats,
    )
}

pub(crate) fn build_youtube_media_result(
    meta: ParsedYouTubeMeta,
    raw_formats: Vec<RawYtDlpFormat>,
) -> Result<MediaFetchResult, String> {
    let ParsedYouTubeMeta {
        extractor,
        video_id,
        webpage_url,
        title,
        author,
        thumbnail_url,
        duration_secs,
        strategy,
    } = meta;

    // Pick best `m4a`/`aac` audio and best `webm`/`opus` audio (prefer direct `https` over `m3u8_native`, highest `abr`/`tbr`)
    let audio_only: Vec<&RawYtDlpFormat> = raw_formats
        .iter()
        .filter(|f| f.has_audio && !f.has_video)
        .collect();

    // `c=ANDROID` URLs are refused by GVS, so anything else (HLS included) ranks above them.
    let cmp_audio = |a: &&RawYtDlpFormat, b: &&RawYtDlpFormat| {
        (!is_android_gvs_url(&a.url))
            .cmp(&(!is_android_gvs_url(&b.url)))
            .then_with(|| (!a.is_hls).cmp(&(!b.is_hls)))
            .then_with(|| {
                a.abr_kbps
                    .max(a.tbr_kbps)
                    .total_cmp(&b.abr_kbps.max(b.tbr_kbps))
            })
            .then_with(|| a.total_bytes.cmp(&b.total_bytes))
    };

    let best_m4a_audio = audio_only
        .iter()
        .copied()
        .filter(|f| {
            let ac = f.acodec.to_ascii_lowercase();
            f.ext == "m4a"
                || f.ext == "mp4"
                || f.ext == "aac"
                || ac.starts_with("mp4a")
                || ac.contains("aac")
        })
        .max_by(|a, b| cmp_audio(a, b));

    let best_webm_audio = audio_only
        .iter()
        .copied()
        .filter(|f| {
            let ac = f.acodec.to_ascii_lowercase();
            f.ext == "webm"
                || f.ext == "opus"
                || f.ext == "ogg"
                || f.ext == "weba"
                || ac.contains("opus")
                || ac.contains("vorbis")
        })
        .max_by(|a, b| cmp_audio(a, b));

    let usable = |f: &&RawYtDlpFormat| !is_android_gvs_url(&f.url);
    let best_any_audio = best_m4a_audio
        .filter(usable)
        .or_else(|| best_webm_audio.filter(usable))
        .or(best_m4a_audio)
        .or(best_webm_audio)
        .or_else(|| audio_only.iter().copied().max_by(|a, b| cmp_audio(a, b)));

    // Group video candidates by `(tier_p, is_high_fps, codec_family)` (`H.264 MP4`, `VP9 WebM`,
    // `AV1 MP4`) where `is_high_fps = fps >= 48.0`, preferring direct `https` over `m3u8_native`
    // inside each bucket.
    let mut video_buckets: HashMap<(u32, bool, VideoCodecFamily), Vec<&RawYtDlpFormat>> =
        HashMap::new();
    for f in &raw_formats {
        if !f.has_video {
            continue;
        }
        let Some(tier_p) = f.height else {
            continue;
        };
        let is_high_fps = f.fps.unwrap_or(30.0) >= 48.0;
        let codec_family = VideoCodecFamily::from_raw(&f.vcodec, &f.ext);
        video_buckets
            .entry((tier_p, is_high_fps, codec_family))
            .or_default()
            .push(f);
    }

    let mut adaptive_video_streams: Vec<MediaStreamFormat> = Vec::new();
    let mut progressive_streams: Vec<MediaStreamFormat> = Vec::new();

    for ((tier_p, is_high_fps, codec_family), candidates) in video_buckets {
        let preferred_audio = match codec_family {
            VideoCodecFamily::Vp9 => best_webm_audio.filter(usable).or(best_any_audio),
            VideoCodecFamily::H264 | VideoCodecFamily::Av1 => {
                best_m4a_audio.filter(usable).or(best_any_audio)
            }
        };

        let best_of = |android: bool, want: fn(&RawYtDlpFormat) -> bool| {
            candidates
                .iter()
                .copied()
                .filter(|c| is_android_gvs_url(&c.url) == android && want(c))
                .max_by(|a, b| compare_video_bucket_candidates(a, b))
        };
        let pick = |android: bool| {
            let adaptive = best_of(android, |c| !c.is_hls && !c.has_audio);
            let progressive = best_of(android, |c| !c.is_hls && c.has_audio);
            let hls = best_of(android, |c| c.is_hls);
            if let (Some(adapt), Some(audio)) = (adaptive, preferred_audio) {
                Some((adapt, Some(audio)))
            } else if let Some(prog) = progressive {
                Some((prog, None))
            } else if let Some(adapt) = adaptive {
                Some((adapt, best_any_audio))
            } else {
                hls.map(|h| (h, if h.has_audio { None } else { preferred_audio }))
            }
        };
        let Some((chosen, paired_audio)) = pick(false).or_else(|| pick(true)) else {
            continue;
        };

        let container_ext = match codec_family {
            VideoCodecFamily::Vp9 if chosen.ext != "mp4" => "webm",
            VideoCodecFamily::Vp9 => "mp4",
            VideoCodecFamily::H264 | VideoCodecFamily::Av1 => "mp4",
        };
        let fps_u32 = chosen.fps.map(|f| f.round() as u32);
        let mut quality_label = build_youtube_quality_label(tier_p, is_high_fps, codec_family);
        if chosen.is_hls {
            quality_label.push_str(" HLS");
        }
        let paired_audio_bytes = paired_audio.map(|a| a.total_bytes).unwrap_or(0);
        let combined_bytes = chosen.total_bytes.saturating_add(paired_audio_bytes);
        let needs_mux = !chosen.has_audio && paired_audio.is_some();
        let is_prog = chosen.has_audio || !needs_mux;
        let headers_json =
            serde_json::to_string(&chosen.http_headers).unwrap_or_else(|_| "{}".to_string());
        let mime_type = if container_ext == "webm" {
            "video/webm".to_string()
        } else {
            "video/mp4".to_string()
        };
        let paired_audio_mime = paired_audio.map(|a| {
            if a.ext == "webm" || a.acodec.to_ascii_lowercase().contains("opus") {
                "audio/webm".to_string()
            } else {
                "audio/mp4".to_string()
            }
        });

        let fmt = MediaStreamFormat {
            itag: chosen.itag,
            video_format_id: Some(chosen.format_id.clone()),
            audio_format_id: paired_audio.map(|a| a.format_id.clone()),
            url: chosen.url.clone(),
            video_url: Some(chosen.url.clone()),
            audio_url: paired_audio.map(|a| a.url.clone()),
            paired_audio_url: paired_audio.map(|a| a.url.clone()),
            paired_audio_mime,
            paired_audio_bytes,
            mime_type,
            container: container_ext.to_string(),
            container_ext: container_ext.to_string(),
            extension: {
                let norm = normalize_extension(container_ext);
                if norm.is_empty() {
                    ".mp4".to_string()
                } else {
                    norm
                }
            },
            quality_label,
            width: chosen.width,
            height: Some(tier_p),
            fps: fps_u32,
            bitrate_bps: (chosen.tbr_kbps * 1000.0) as u64,
            content_length_bytes: chosen.total_bytes,
            total_bytes: combined_bytes,
            size_mb: bytes_to_mb(combined_bytes),
            is_progressive: is_prog,
            has_video: true,
            has_audio: chosen.has_audio || paired_audio.is_some(),
            needs_ffmpeg_mux: needs_mux,
            is_hls: chosen.is_hls,
            protocol: chosen.protocol.clone(),
            codec: (!chosen.vcodec.is_empty()).then(|| chosen.vcodec.clone()),
            required_headers: chosen.http_headers.clone(),
            http_headers_json: headers_json,
            webpage_url: Some(webpage_url.clone()),
            is_capped_fallback: false,
            needs_ytdlp_url_resolve: chosen.needs_ytdlp_url_resolve,
        };

        if needs_mux {
            adaptive_video_streams.push(fmt);
        } else {
            progressive_streams.push(fmt);
        }
    }

    let sort_video_streams = |streams: &mut Vec<MediaStreamFormat>| {
        streams.sort_by(|a, b| {
            let a_fam = VideoCodecFamily::from_raw(
                a.codec.as_deref().unwrap_or(""),
                &a.container_ext,
            );
            let b_fam = VideoCodecFamily::from_raw(
                b.codec.as_deref().unwrap_or(""),
                &b.container_ext,
            );
            b.height
                .unwrap_or(0)
                .cmp(&a.height.unwrap_or(0))
                .then_with(|| b.fps.unwrap_or(0).cmp(&a.fps.unwrap_or(0)))
                .then_with(|| b_fam.rank().cmp(&a_fam.rank()))
                .then_with(|| u8::from(!b.is_hls).cmp(&u8::from(!a.is_hls)))
                .then_with(|| b.bitrate_bps.cmp(&a.bitrate_bps))
        });
    };
    sort_video_streams(&mut adaptive_video_streams);
    sort_video_streams(&mut progressive_streams);

    // Audio-Only formats (`Audio · M4A`, `Audio · Opus`) appended at the end
    let mut adaptive_audio_streams: Vec<MediaStreamFormat> = Vec::new();
    if let Some(m4a) = best_m4a_audio {
        adaptive_audio_streams.push(build_audio_only_format(m4a, "m4a", "Audio · M4A", &webpage_url));
    }
    if let Some(opus) = best_webm_audio {
        adaptive_audio_streams.push(build_audio_only_format(
            opus,
            "webm",
            "Audio · Opus",
            &webpage_url,
        ));
    }
    if adaptive_audio_streams.is_empty() {
        if let Some(fallback_audio) = best_any_audio {
            let ext = if fallback_audio.ext.is_empty() {
                "m4a"
            } else {
                fallback_audio.ext.as_str()
            };
            adaptive_audio_streams.push(build_audio_only_format(
                fallback_audio,
                ext,
                "Audio · M4A",
                &webpage_url,
            ));
        }
    }
    adaptive_audio_streams.sort_by(|a, b| b.bitrate_bps.cmp(&a.bitrate_bps));

    let has_any = !adaptive_video_streams.is_empty()
        || !progressive_streams.is_empty()
        || !adaptive_audio_streams.is_empty();
    if !has_any {
        return Err("No downloadable formats returned by yt-dlp".to_string());
    }

    // Top-level default badge extension & total_bytes: prefer recommended 1080p H.264 MP4 if
    // available, else highest available video format, else audio fallback.
    let preferred_1080p = adaptive_video_streams
        .iter()
        .chain(progressive_streams.iter())
        .filter(|f| f.height == Some(1080))
        .max_by(|a, b| {
            let a_fam = VideoCodecFamily::from_raw(
                a.codec.as_deref().unwrap_or(""),
                &a.container_ext,
            );
            let b_fam = VideoCodecFamily::from_raw(
                b.codec.as_deref().unwrap_or(""),
                &b.container_ext,
            );
            u8::from(!a.is_hls)
                .cmp(&u8::from(!b.is_hls))
                .then_with(|| a_fam.rank().cmp(&b_fam.rank()))
                .then_with(|| a.fps.unwrap_or(0).cmp(&b.fps.unwrap_or(0)))
                .then_with(|| a.bitrate_bps.cmp(&b.bitrate_bps))
        });
    let top_format = preferred_1080p
        .or_else(|| {
            adaptive_video_streams
                .iter()
                .chain(progressive_streams.iter())
                .max_by(|a, b| {
                    let a_fam = VideoCodecFamily::from_raw(
                        a.codec.as_deref().unwrap_or(""),
                        &a.container_ext,
                    );
                    let b_fam = VideoCodecFamily::from_raw(
                        b.codec.as_deref().unwrap_or(""),
                        &b.container_ext,
                    );
                    a.height
                        .unwrap_or(0)
                        .cmp(&b.height.unwrap_or(0))
                        .then_with(|| a.fps.unwrap_or(0).cmp(&b.fps.unwrap_or(0)))
                        .then_with(|| a_fam.rank().cmp(&b_fam.rank()))
                        .then_with(|| u8::from(!a.is_hls).cmp(&u8::from(!b.is_hls)))
                        .then_with(|| a.bitrate_bps.cmp(&b.bitrate_bps))
                })
        })
        .or_else(|| adaptive_audio_streams.first());
    let default_extension = top_format
        .map(|f| f.extension.clone())
        .filter(|e| !e.is_empty())
        .unwrap_or_default();
    let default_total_bytes = top_format
        .map(|f| {
            if f.total_bytes > 0 {
                f.total_bytes
            } else {
                f.content_length_bytes.saturating_add(f.paired_audio_bytes)
            }
        })
        .unwrap_or(0);

    let mut summary_video: Vec<&MediaStreamFormat> = adaptive_video_streams
        .iter()
        .chain(progressive_streams.iter())
        .collect();
    summary_video.sort_by(|a, b| {
        let a_fam = VideoCodecFamily::from_raw(
            a.codec.as_deref().unwrap_or(""),
            &a.container_ext,
        );
        let b_fam = VideoCodecFamily::from_raw(
            b.codec.as_deref().unwrap_or(""),
            &b.container_ext,
        );
        b.height
            .unwrap_or(0)
            .cmp(&a.height.unwrap_or(0))
            .then_with(|| b.fps.unwrap_or(0).cmp(&a.fps.unwrap_or(0)))
            .then_with(|| b_fam.rank().cmp(&a_fam.rank()))
            .then_with(|| b.bitrate_bps.cmp(&a.bitrate_bps))
    });
    let mut summary_labels: Vec<&str> = Vec::with_capacity(
        summary_video.len() + adaptive_audio_streams.len(),
    );
    for f in &summary_video {
        summary_labels.push(f.quality_label.as_str());
    }
    for f in &adaptive_audio_streams {
        summary_labels.push(f.quality_label.as_str());
    }
    info!(
        "Parsed {} YouTube formats (vid={}, strategy={}, raw={}, ui_count={}, labels=[{}])",
        extractor,
        video_id.as_deref().unwrap_or("unknown"),
        strategy,
        raw_formats.len(),
        summary_labels.len(),
        summary_labels.join(", ")
    );

    Ok(MediaFetchResult {
        source_url: webpage_url,
        extractor,
        video_id,
        title,
        author,
        thumbnail_url,
        duration_secs,
        extension: default_extension,
        total_bytes: default_total_bytes,
        progressive_streams,
        adaptive_video_streams,
        adaptive_audio_streams,
        error: None,
    })
}

fn select_resolved_format(
    fetched: &MediaFetchResult,
    target_format_id: Option<&str>,
    is_audio: bool,
    preview_hint: Option<&MediaFetchResult>,
) -> Option<MediaStreamFormat> {
    let target_fid = target_format_id.map(str::trim).filter(|s| !s.is_empty());
    let target_itag = target_fid.and_then(|s| s.split('-').next()?.parse::<u32>().ok());

    if is_audio {
        if let Some(fid) = target_fid {
            if let Some(exact) = fetched.adaptive_audio_streams.iter().find(|f| {
                f.audio_format_id.as_deref() == Some(fid)
                    || f.video_format_id.as_deref() == Some(fid)
                    || (target_itag.is_some() && f.itag == target_itag)
            }) {
                return Some(exact.clone());
            }
            if let Some(hint) = preview_hint {
                if let Some(hint_fmt) = hint.adaptive_audio_streams.iter().find(|f| {
                    f.audio_format_id.as_deref() == Some(fid)
                        || (target_itag.is_some() && f.itag == target_itag)
                }) {
                    let want_webm = hint_fmt.container_ext.eq_ignore_ascii_case("webm")
                        || hint_fmt.extension.eq_ignore_ascii_case(".webm");
                    if let Some(by_ext) = fetched.adaptive_audio_streams.iter().find(|f| {
                        let is_webm = f.container_ext.eq_ignore_ascii_case("webm")
                            || f.extension.eq_ignore_ascii_case(".webm");
                        is_webm == want_webm
                    }) {
                        return Some(by_ext.clone());
                    }
                }
            }
        }
        return fetched
            .adaptive_audio_streams
            .first()
            .or_else(|| fetched.progressive_streams.first())
            .cloned();
    }

    let video_candidates: Vec<&MediaStreamFormat> = fetched
        .adaptive_video_streams
        .iter()
        .chain(fetched.progressive_streams.iter())
        .collect();

    if let Some(fid) = target_fid {
        if let Some(exact) = video_candidates
            .iter()
            .copied()
            .filter(|f| {
                f.video_format_id.as_deref() == Some(fid)
                    || (target_itag.is_some() && f.itag == target_itag)
            })
            .max_by_key(|f| u8::from(!f.is_hls))
        {
            return Some(exact.clone());
        }

        if let Some(hint) = preview_hint {
            if let Some(hint_fmt) = hint
                .adaptive_video_streams
                .iter()
                .chain(hint.progressive_streams.iter())
                .find(|f| {
                    f.video_format_id.as_deref() == Some(fid)
                        || (target_itag.is_some() && f.itag == target_itag)
                })
            {
                let target_h = hint_fmt.height;
                let target_high_fps = hint_fmt.fps.unwrap_or(30) >= 48;
                let target_fam = VideoCodecFamily::from_raw(
                    hint_fmt.codec.as_deref().unwrap_or(""),
                    &hint_fmt.container_ext,
                );

                // 1) Exact (tier, high_fps, codec_family)
                if let Some(m) = video_candidates
                    .iter()
                    .copied()
                    .filter(|f| {
                        f.height == target_h
                            && (f.fps.unwrap_or(30) >= 48) == target_high_fps
                            && VideoCodecFamily::from_raw(
                                f.codec.as_deref().unwrap_or(""),
                                &f.container_ext,
                            ) == target_fam
                    })
                    .max_by_key(|f| (u8::from(!f.is_hls), f.bitrate_bps))
                {
                    return Some(m.clone());
                }

                // 2) Same (tier, codec_family)
                if let Some(m) = video_candidates
                    .iter()
                    .copied()
                    .filter(|f| {
                        f.height == target_h
                            && VideoCodecFamily::from_raw(
                                f.codec.as_deref().unwrap_or(""),
                                &f.container_ext,
                            ) == target_fam
                    })
                    .max_by_key(|f| (u8::from(!f.is_hls), f.bitrate_bps))
                {
                    return Some(m.clone());
                }

                // 3) Same tier height (prefer direct HTTPS & H.264)
                if let Some(m) = video_candidates
                    .iter()
                    .copied()
                    .filter(|f| f.height == target_h)
                    .max_by_key(|f| {
                        let fam = VideoCodecFamily::from_raw(
                            f.codec.as_deref().unwrap_or(""),
                            &f.container_ext,
                        );
                        (u8::from(!f.is_hls), fam.rank(), f.bitrate_bps)
                    })
                {
                    return Some(m.clone());
                }
            }
        }
    }

    video_candidates
        .into_iter()
        .max_by_key(|f| {
            let fam = VideoCodecFamily::from_raw(
                f.codec.as_deref().unwrap_or(""),
                &f.container_ext,
            );
            (
                u8::from(!f.is_hls),
                f.height.unwrap_or(0),
                fam.rank(),
                f.bitrate_bps,
            )
        })
        .cloned()
}

/// Upgrades empty or generic `application/octet-stream` MIME strings to a clean canonical MIME
/// type whenever a concrete file extension (e.g. `.mkv`, `.mp4`, `.jpg`, `.zip`) was resolved.
fn upgrade_generic_mime(raw_mime: &str, resolved_ext: &str) -> String {
    let base = raw_mime
        .split(';')
        .next()
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let is_generic = base.is_empty() || base == "application/octet-stream";
    if is_generic {
        let canonical = extension_to_canonical_mime(resolved_ext);
        if !canonical.is_empty() {
            return canonical.to_string();
        }
    }
    if base.is_empty() {
        "application/octet-stream".to_string()
    } else {
        base
    }
}

/// Returns `true` when `yt-dlp` explicitly set a codec field to `"none"`.
fn is_explicit_none_codec(val: Option<&Value>) -> bool {
    val.and_then(|v| v.as_str())
        .map(|s| s.trim().eq_ignore_ascii_case("none"))
        .unwrap_or(false)
}

/// Normalizes a `vcodec`/`acodec` JSON field, treating `null`, `""`, `"none"`, and `"null"` as absent.
fn clean_codec_value(val: Option<&Value>) -> String {
    let Some(raw) = val.and_then(|v| v.as_str()) else {
        return String::new();
    };
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.eq_ignore_ascii_case("none")
        || trimmed.eq_ignore_ascii_case("null")
    {
        String::new()
    } else {
        trimmed.to_string()
    }
}

/// Extracts a video pixel height (144..=8640) from `yt-dlp` `resolution` (`"1920x1080"`)
/// or `format_note` (`"1080p60"`, `"2160p HDR"`).
pub(crate) fn parse_height_from_text(text: &str) -> Option<u32> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    // Check `WxH` pattern (e.g. `1920x1080`, `3840x2160`)
    if let Some((w_part, h_part)) = trimmed.split_once(['x', 'X']) {
        let w_digits: String = w_part
            .chars()
            .rev()
            .take_while(|c| c.is_ascii_digit())
            .collect();
        let h_digits: String = h_part.chars().take_while(|c| c.is_ascii_digit()).collect();
        if !w_digits.is_empty() && !h_digits.is_empty() {
            if let Ok(h) = h_digits.parse::<u32>() {
                if (144..=8640).contains(&h) {
                    return Some(h);
                }
            }
        }
    }
    // Check `<digits>p` pattern (e.g. `1080p`, `1080p60`, `720p`)
    let bytes = trimmed.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if (b == b'p' || b == b'P') && idx >= 3 {
            let mut start = idx;
            while start > 0 && bytes[start - 1].is_ascii_digit() {
                start -= 1;
            }
            if start < idx {
                if let Ok(h) = trimmed[start..idx].parse::<u32>() {
                    if (144..=8640).contains(&h) {
                        return Some(h);
                    }
                }
            }
        }
    }
    None
}

/// Extracts frame rate from `format_note` suffixes like `"1080p60"` or `"720p50"`.
pub(crate) fn parse_fps_from_note(note: &str) -> Option<f64> {
    let bytes = note.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if (b == b'p' || b == b'P') && idx + 2 <= bytes.len() {
            let tail = &note[idx + 1..];
            let digits: String = tail.chars().take_while(|c| c.is_ascii_digit()).collect();
            if let Ok(fps) = digits.parse::<u32>() {
                if (24..=120).contains(&fps) {
                    return Some(fps as f64);
                }
            }
        }
    }
    None
}

fn build_audio_only_format(
    raw: &RawYtDlpFormat,
    container_ext: &str,
    label_prefix: &str,
    webpage_url: &str,
) -> MediaStreamFormat {
    let kbps = raw.abr_kbps.max(raw.tbr_kbps).round() as u64;
    let quality_label = if kbps > 0 {
        format!("{label_prefix} ({kbps} kbps)")
    } else {
        label_prefix.to_string()
    };
    let mime_type = if container_ext == "webm" {
        "audio/webm".to_string()
    } else {
        "audio/mp4".to_string()
    };
    let headers_json =
        serde_json::to_string(&raw.http_headers).unwrap_or_else(|_| "{}".to_string());

    MediaStreamFormat {
        itag: raw.itag,
        video_format_id: None,
        audio_format_id: Some(raw.format_id.clone()),
        url: raw.url.clone(),
        video_url: None,
        audio_url: Some(raw.url.clone()),
        paired_audio_url: None,
        paired_audio_mime: None,
        paired_audio_bytes: 0,
        mime_type,
        container: container_ext.to_string(),
        container_ext: container_ext.to_string(),
        extension: {
            let norm = normalize_extension(container_ext);
            if norm.is_empty() {
                ".m4a".to_string()
            } else {
                norm
            }
        },
        quality_label,
        width: None,
        height: None,
        fps: None,
        bitrate_bps: (raw.abr_kbps.max(raw.tbr_kbps) * 1000.0) as u64,
        content_length_bytes: raw.total_bytes,
        total_bytes: raw.total_bytes,
        size_mb: bytes_to_mb(raw.total_bytes),
        is_progressive: true,
        has_video: false,
        has_audio: true,
        needs_ffmpeg_mux: false,
        is_hls: raw.is_hls,
        protocol: if raw.is_hls {
            "m3u8_native".to_string()
        } else {
            "https".to_string()
        },
        codec: Some(raw.acodec.clone()),
        required_headers: raw.http_headers.clone(),
        http_headers_json: headers_json,
        webpage_url: Some(webpage_url.to_string()),
        is_capped_fallback: false,
        needs_ytdlp_url_resolve: raw.needs_ytdlp_url_resolve,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum VideoCodecFamily {
    H264,
    Vp9,
    Av1,
}

impl VideoCodecFamily {
    fn from_raw(vcodec: &str, ext: &str) -> Self {
        let vc = vcodec.to_ascii_lowercase();
        if vc.starts_with("avc") || vc.starts_with("h264") {
            Self::H264
        } else if vc.starts_with("av01") || vc.starts_with("av1") {
            Self::Av1
        } else if vc.starts_with("vp9") || vc.starts_with("vp09") || vc.starts_with("vp8") {
            Self::Vp9
        } else if ext.eq_ignore_ascii_case("webm") {
            Self::Vp9
        } else {
            Self::H264
        }
    }

    fn rank(self) -> u8 {
        match self {
            Self::H264 => 3,
            Self::Vp9 => 2,
            Self::Av1 => 1,
        }
    }

    fn label_suffix(self) -> &'static str {
        match self {
            Self::H264 => "H.264 MP4",
            Self::Vp9 => "VP9 WebM",
            Self::Av1 => "AV1 MP4",
        }
    }
}

fn youtube_total_format_count(res: &MediaFetchResult) -> usize {
    res.adaptive_video_streams.len()
        + res.progressive_streams.len()
        + res.adaptive_audio_streams.len()
}

fn has_rich_youtube_formats(res: &MediaFetchResult) -> bool {
    let has_hd_or_adaptive = !res.adaptive_video_streams.is_empty()
        || res
            .progressive_streams
            .iter()
            .any(|f| f.height.unwrap_or(0) >= 720);
    has_hd_or_adaptive && !res.adaptive_audio_streams.is_empty()
}

/// Maps `(width, height)` — including 21:9 ultrawide (`height >= 72 || width >= 128`) and 9:16
/// vertical Shorts — to the canonical YouTube resolution tier (`4320p`..`144p`).
pub(crate) fn resolve_youtube_standard_tier(width: Option<u32>, height: Option<u32>) -> Option<u32> {
    let w = width.unwrap_or(0);
    let h = height.unwrap_or(0);
    if h < 72 && w < 128 {
        return None;
    }
    let short_side = if w > 0 && h > 0 { w.min(h) } else { h };
    let long_side = w.max(h);
    let tier = if short_side >= 4000 || long_side >= 7200 {
        4320
    } else if short_side >= 2000 || long_side >= 3600 {
        2160
    } else if short_side >= 1350 || long_side >= 2400 {
        1440
    } else if short_side >= 950 || long_side >= 1800 {
        1080
    } else if short_side >= 650 || long_side >= 1200 {
        720
    } else if short_side >= 420 || long_side >= 800 {
        480
    } else if short_side >= 300 || long_side >= 600 {
        360
    } else if short_side >= 200 || long_side >= 400 {
        240
    } else {
        144
    };
    Some(tier)
}

/// True for `c=ANDROID` stream URLs, written as a query pair or an HLS path component.
fn is_android_gvs_url(url: &str) -> bool {
    extract_gvs_client_name(url).is_some_and(|c| c == "ANDROID") || url.contains("/c/ANDROID/")
}

fn compare_video_bucket_candidates(a: &RawYtDlpFormat, b: &RawYtDlpFormat) -> std::cmp::Ordering {
    (!a.is_hls)
        .cmp(&(!b.is_hls))
        .then_with(|| a.tbr_kbps.total_cmp(&b.tbr_kbps))
        .then_with(|| a.total_bytes.cmp(&b.total_bytes))
}

fn build_youtube_quality_label(
    tier_p: u32,
    is_high_fps: bool,
    codec_family: VideoCodecFamily,
) -> String {
    let fps_suffix = if is_high_fps { "60" } else { "" };
    let tier = match tier_p {
        h if h >= 4320 => " 8K",
        h if h >= 2160 => " 4K",
        h if h >= 1440 => " 2K",
        _ => "",
    };
    format!(
        "{tier_p}p{fps_suffix}{tier} · {}",
        codec_family.label_suffix()
    )
}

fn bytes_to_mb(bytes: u64) -> f64 {
    if bytes == 0 {
        0.0
    } else {
        ((bytes as f64) / (1024.0 * 1024.0) * 100.0).round() / 100.0
    }
}

// ============================================================================
// YouTube URL & GoogleVideo Stream Helpers (Shared with SegmentEngine & Lib)
// ============================================================================

pub fn is_ytdlp_resolve_uri(url: &str) -> bool {
    url.trim().starts_with("ytdlp://resolve/")
}

pub fn parse_ytdlp_resolve_uri(uri: &str) -> Option<(String, String)> {
    let rest = uri.trim().strip_prefix("ytdlp://resolve/")?;
    let mut parts = rest.splitn(2, '/');
    let vid = parts.next()?.trim();
    let fid = parts.next().unwrap_or("").trim();
    if vid.is_empty() || fid.is_empty() {
        None
    } else {
        Some((vid.to_string(), fid.to_string()))
    }
}

pub fn is_valid_youtube_id(id: &str) -> bool {
    id.len() == 11
        && id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

pub fn is_youtube_url(url_str: &str) -> bool {
    extract_youtube_video_id(url_str).is_some()
}

pub fn extract_youtube_video_id(url_str: &str) -> Option<String> {
    let parsed = Url::parse(url_str.trim()).ok()?;
    let host = parsed.host_str()?.to_ascii_lowercase();

    if host == "youtu.be" || host == "www.youtu.be" {
        let seg = parsed.path_segments()?.next()?;
        let id = seg.trim();
        return is_valid_youtube_id(id).then(|| id.to_string());
    }

    let is_yt_host = host == "youtube.com"
        || host == "www.youtube.com"
        || host == "m.youtube.com"
        || host == "music.youtube.com"
        || host == "youtube-nocookie.com"
        || host == "www.youtube-nocookie.com";
    if !is_yt_host {
        return None;
    }

    for (k, v) in parsed.query_pairs() {
        if k == "v" {
            let id = v.trim();
            if is_valid_youtube_id(id) {
                return Some(id.to_string());
            }
        }
    }

    let segments: Vec<&str> = parsed
        .path_segments()
        .map(|s| s.filter(|p| !p.is_empty()).collect())
        .unwrap_or_default();
    if segments.len() >= 2
        && matches!(
            segments[0],
            "shorts" | "live" | "embed" | "v" | "e"
        )
    {
        let id = segments[1].trim();
        if is_valid_youtube_id(id) {
            return Some(id.to_string());
        }
    }

    None
}

pub fn is_googlevideo_url(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    lower.contains("googlevideo.com/") || lower.contains(".googlevideo.com")
}

pub fn is_youtube_audio_stream_url(url: &str) -> bool {
    let lower = url.to_ascii_lowercase();
    if lower.contains("mime=audio") || lower.contains("mime%3daudio") {
        return true;
    }
    matches!(
        extract_gvs_itag(url),
        Some(139 | 140 | 141 | 249 | 250 | 251 | 256 | 258 | 327 | 328 | 599 | 600)
    )
}

pub fn is_hls_or_dash_protocol(protocol: &str) -> bool {
    let lower = protocol.trim().to_ascii_lowercase();
    lower.contains("m3u8") || lower.contains("dash")
}

pub fn is_sabr_or_youtube_hls_url(url: &str, protocol: DownloadProtocol) -> bool {
    if protocol == DownloadProtocol::Hls || is_hls_url(url) {
        return true;
    }
    let lower = url.to_ascii_lowercase();
    lower.contains(".m3u8")
        || lower.contains("manifest.googlevideo.com")
        || lower.contains("m3u8")
        || lower.contains("/dash")
        || lower.contains("http_dash_segments")
        || lower.contains("/sabr")
        || lower.contains("sabr=1")
}

pub fn extract_gvs_itag(url: &str) -> Option<u32> {
    if let Ok(parsed) = Url::parse(url) {
        for (k, v) in parsed.query_pairs() {
            if k == "itag" {
                if let Ok(id) = v.trim().parse::<u32>() {
                    return Some(id);
                }
            }
        }
    }
    None
}

pub fn extract_gvs_clen(url: &str) -> Option<u64> {
    if let Ok(parsed) = Url::parse(url) {
        for (k, v) in parsed.query_pairs() {
            if k == "clen" {
                if let Ok(n) = v.trim().parse::<u64>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// Strips ephemeral playback query params (`range`, `rn`, `rbuf`, `ump`, `srfvp`, `alr`, `cpn`)
/// so explicit `&range=start-end&rn=N&rbuf=0` segmented downloads are clean & deterministic.
pub fn strip_gvs_transient_params(url: &str) -> String {
    let Ok(mut parsed) = Url::parse(url.trim()) else {
        return url.trim().to_string();
    };
    let kept: Vec<(String, String)> = parsed
        .query_pairs()
        .filter(|(k, _)| {
            !matches!(
                k.to_ascii_lowercase().as_str(),
                "range" | "rn" | "rbuf" | "ump" | "srfvp" | "alr" | "cpn"
            )
        })
        .map(|(k, v)| (k.into_owned(), v.into_owned()))
        .collect();
    if kept.is_empty() {
        parsed.set_query(None);
    } else {
        let mut ser = parsed.query_pairs_mut();
        ser.clear();
        for (k, v) in kept {
            ser.append_pair(&k, &v);
        }
    }
    parsed.to_string()
}

pub fn set_gvs_range_query(base_url: &str, start: u64, end: u64) -> String {
    let clean = strip_gvs_transient_params(base_url);
    let sep = if clean.contains('?') { '&' } else { '?' };
    format!("{clean}{sep}range={start}-{end}")
}

pub fn set_gvs_range_rn_query(base_url: &str, start: u64, end: u64, rn: u32) -> String {
    let clean = strip_gvs_transient_params(base_url);
    let sep = if clean.contains('?') { '&' } else { '?' };
    format!("{clean}{sep}range={start}-{end}&rn={rn}&rbuf=0")
}

/// Preserves exact InnerTube / `yt-dlp` `http_headers` verbatim (deduplicating case-insensitive
/// keys such as `User-Agent` vs `user-agent`, so an InnerTube client UA is never shadowed by a
/// stale lowercase browser header), stripping any conflicting HTTP `Range` header (GVS uses
/// `&range=` query params), and ensuring `Accept-Encoding: identity` for exact byte offsets.
fn insert_sanitized_http_header(map: &mut HashMap<String, String>, raw_key: &str, raw_val: &str) {
    let kt = raw_key.trim();
    let vt = raw_val.trim();
    if kt.is_empty()
        || vt.is_empty()
        || kt
            .bytes()
            .any(|b| b == b'\r' || b == b'\n' || b == 0 || b == b':' || b.is_ascii_whitespace())
        || vt.bytes().any(|b| b == b'\r' || b == b'\n' || b == 0)
    {
        return;
    }
    map.retain(|existing_k, _| !existing_k.eq_ignore_ascii_case(kt));
    map.insert(kt.to_string(), vt.to_string());
}

fn collect_sanitized_http_headers(
    dst: &mut HashMap<String, String>,
    hdr_obj: &serde_json::Map<String, Value>,
) {
    for (k, v) in hdr_obj {
        if let Some(val_s) = v.as_str() {
            insert_sanitized_http_header(dst, k, val_s);
        }
    }
}

fn extract_gvs_client_name(url: &str) -> Option<String> {
    let parsed = Url::parse(url).ok()?;
    for (k, v) in parsed.query_pairs() {
        if k == "c" {
            let trimmed = v.trim();
            if !trimmed.is_empty() {
                return Some(trimmed.to_ascii_uppercase());
            }
        }
    }
    None
}

pub fn sanitize_youtube_stream_headers(
    _url: &str,
    headers: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut out: HashMap<String, String> = HashMap::new();
    let mut has_accept = false;
    for (k, v) in headers {
        let key_trim = k.trim();
        let val_trim = v.trim();
        if key_trim.is_empty()
            || val_trim.is_empty()
            || key_trim
                .bytes()
                .any(|b| b == b'\r' || b == b'\n' || b == 0 || b == b':' || b.is_ascii_whitespace())
            || val_trim.bytes().any(|b| b == b'\r' || b == b'\n' || b == 0)
        {
            continue;
        }
        let kl = key_trim.to_ascii_lowercase();
        if kl == "range" || kl == "accept-encoding" {
            continue;
        }
        if kl == "accept" {
            has_accept = true;
        }
        // Remove any prior case-variant duplicate before inserting so Title-Case `"User-Agent"`
        // from InnerTube never collides with lowercase `"user-agent"`.
        out.retain(|existing_k, _| !existing_k.eq_ignore_ascii_case(key_trim));
        out.insert(key_trim.to_string(), val_trim.to_string());
    }
    if !has_accept {
        out.insert("Accept".to_string(), "*/*".to_string());
    }
    out.insert("Accept-Encoding".to_string(), "identity".to_string());
    out
}

pub fn infer_extension_from_mime(mime: &str) -> &'static str {
    map_mime_to_extension(mime)
}

fn guess_mime_from_url(url: &str) -> &'static str {
    let lower = url.to_ascii_lowercase();
    if lower.contains(".webm") {
        "video/webm"
    } else if lower.contains(".m4a") {
        "audio/mp4"
    } else if lower.contains(".mp3") {
        "audio/mpeg"
    } else if lower.contains(".mkv") {
        "video/x-matroska"
    } else {
        "video/mp4"
    }
}

fn looks_like_direct_media_url(url: &str) -> bool {
    let path = Url::parse(url)
        .map(|u| u.path().to_ascii_lowercase())
        .unwrap_or_default();
    [".mp4", ".webm", ".mkv", ".m4a", ".mp3", ".ogg", ".flac", ".ts"]
        .iter()
        .any(|ext| path.ends_with(ext))
}

fn normalize_cache_key(url: &str) -> String {
    url.trim().trim_end_matches('/').to_string()
}

/// Strips ASCII/Unicode quotes (`"`, `“`, `”`, `„`, `«`, `»`, `` ` ``, and non-apostrophe `'`),
/// normalizes curly apostrophes (`’`, `‘` -> `'`), and collapses repeated whitespace so saved
/// filenames never contain unbalanced smart quotes before appending `_1080p` / `_2160p60`.
fn normalize_title_quotes_and_whitespace(raw: &str) -> String {
    let chars: Vec<char> = raw
        .chars()
        .map(|c| match c {
            '\u{2019}' | '\u{2018}' | '\u{02BC}' => '\'',
            _ => c,
        })
        .collect();
    let mut cleaned = String::with_capacity(raw.len());
    for (idx, &ch) in chars.iter().enumerate() {
        match ch {
            '"' | '\u{201C}' | '\u{201D}' | '\u{201E}' | '\u{00AB}' | '\u{00BB}' | '`' => continue,
            '\'' => {
                // Keep `'` only when it behaves as an internal word apostrophe (e.g. `It's`, `Rock'n'Roll`).
                let prev_alnum = idx > 0 && chars[idx - 1].is_alphanumeric();
                let next_alnum = idx + 1 < chars.len() && chars[idx + 1].is_alphanumeric();
                if prev_alnum && next_alnum {
                    cleaned.push('\'');
                }
            }
            c if c.is_whitespace() => {
                if !cleaned.ends_with(' ') {
                    cleaned.push(' ');
                }
            }
            c => cleaned.push(c),
        }
    }
    cleaned.trim().to_string()
}

fn sanitize_title_for_filename(title: &str) -> String {
    let normalized = normalize_title_quotes_and_whitespace(title);
    let clean = crate::models::sanitize_download_filename(
        &normalized,
        crate::models::DEFAULT_MAX_FILENAME_STEM_CHARS,
    );
    if clean.is_empty() {
        "youtube_video".to_string()
    } else {
        clean
    }
}

fn extract_magnet_display_name(magnet: &str) -> Option<String> {
    let parsed = Url::parse(magnet).ok()?;
    for (k, v) in parsed.query_pairs() {
        if k == "dn" {
            let t = v.trim();
            if !t.is_empty() {
                return Some(t.to_string());
            }
        }
    }
    None
}

fn parse_content_range_total(header_val: &str) -> Option<u64> {
    let trimmed = header_val.trim();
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
    if total_trimmed == "*" {
        return None;
    }
    let total = total_trimmed.parse::<u64>().ok()?;
    (total > 0 && total > r_end).then_some(total)
}

fn sanitize_content_disposition_name(raw: &str) -> Option<String> {
    let base = raw
        .rsplit(|c| c == '/' || c == '\\')
        .next()
        .unwrap_or(raw);
    let cleaned: String = base
        .chars()
        .filter(|c| !c.is_control() && *c != '\0')
        .collect();
    let trimmed = cleaned.trim().trim_matches('"').trim();
    if trimmed.is_empty() || trimmed == "." || trimmed == ".." {
        None
    } else {
        Some(trimmed.to_string())
    }
}

fn parse_content_disposition_filename(header_val: &str) -> Option<String> {
    // Priority 1: RFC 5987 `filename*=UTF-8''...`
    for part in header_val.split(';') {
        let trimmed = part.trim();
        let lower = trimmed.to_ascii_lowercase();
        if let Some(rest) = lower.strip_prefix("filename*=") {
            let orig_val = &trimmed[trimmed.len() - rest.len()..];
            let cleaned = orig_val.trim().trim_matches('"');
            let encoded = if let Some((_, after)) = cleaned.split_once("''") {
                after
            } else {
                cleaned
            };
            let decoded = percent_decode_utf8(encoded);
            if let Some(name) = sanitize_content_disposition_name(&decoded) {
                return Some(name);
            }
        }
    }
    // Priority 2: Standard `filename="..."`
    for part in header_val.split(';') {
        let trimmed = part.trim();
        let lower = trimmed.to_ascii_lowercase();
        if let Some(rest) = lower.strip_prefix("filename=") {
            let orig_val = &trimmed[trimmed.len() - rest.len()..];
            let cleaned = orig_val.trim().trim_matches('"');
            let decoded = percent_decode_utf8(cleaned);
            if let Some(name) = sanitize_content_disposition_name(&decoded) {
                return Some(name);
            }
        }
    }
    None
}

fn percent_decode_utf8(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let h1 = (bytes[i + 1] as char).to_digit(16);
            let h2 = (bytes[i + 2] as char).to_digit(16);
            if let (Some(a), Some(b)) = (h1, h2) {
                out.push(((a << 4) | b) as u8);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| input.to_string())
}

fn extract_url_path_basename(url_str: &str) -> Option<String> {
    let parsed = Url::parse(url_str).ok()?;
    let seg = parsed.path_segments()?.rev().find(|s| !s.is_empty())?;
    let decoded = percent_decode_utf8(seg);
    let trimmed = decoded.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed.to_string())
    }
}

fn strip_extension_suffix(filename: &str, ext: &str) -> String {
    let norm = normalize_extension(ext);
    if norm.is_empty() {
        return filename.to_string();
    }
    let lower = filename.to_ascii_lowercase();
    if lower.ends_with(&norm) && filename.len() > norm.len() {
        filename[..filename.len() - norm.len()].to_string()
    } else {
        filename.to_string()
    }
}

// ============================================================================
// Universal Zero-Failure Probe Helpers (Magic Bytes, HLS, DASH, HTML)
// ============================================================================

struct UniversalProbeOutcome {
    is_media_page: bool,
    cacheable_direct: bool,
    extractor: String,
    title: String,
    filename: String,
    base_name: String,
    extension: String,
    mime_type: String,
    total_bytes: u64,
    supports_range: bool,
    resolved_url: String,
    etag: Option<String>,
    last_modified: Option<String>,
    formats: Vec<MediaStreamFormat>,
}

impl UniversalProbeOutcome {
    fn into_url_probe_result(self) -> UrlProbeResult {
        UrlProbeResult {
            ok: true,
            is_media_page: self.is_media_page,
            title: self.title,
            filename: self.filename,
            base_name: self.base_name,
            extension: self.extension,
            mime_type: self.mime_type,
            total_bytes: self.total_bytes,
            supports_range: self.supports_range,
            resolved_url: self.resolved_url,
            formats: self.formats,
            error: None,
        }
    }

    fn into_media_fetch_result(self, source_url: &str) -> MediaFetchResult {
        let mut progressive = Vec::new();
        let mut adaptive_audio = Vec::new();
        for f in self.formats {
            if !f.has_video && f.has_audio {
                adaptive_audio.push(f);
            } else {
                progressive.push(f);
            }
        }
        MediaFetchResult {
            source_url: source_url.to_string(),
            extractor: self.extractor,
            video_id: None,
            title: self.title,
            author: None,
            thumbnail_url: None,
            duration_secs: 0,
            extension: self.extension,
            total_bytes: self.total_bytes,
            progressive_streams: progressive,
            adaptive_video_streams: Vec::new(),
            adaptive_audio_streams: adaptive_audio,
            error: None,
        }
    }
}

fn build_auto_detect_outcome(
    url: &str,
    hdrs: &HashMap<String, String>,
    label: &str,
) -> UniversalProbeOutcome {
    let raw_name = extract_url_path_basename(url)
        .filter(|s| !is_generic_basename(s))
        .unwrap_or_else(|| host_slug_from_url(url));
    let ext = resolve_display_extension_with_size(Some(&raw_name), url, None, 0);
    let (filename, base_name, dot_ext) = finalize_filename_140(&raw_name, &ext);
    let effective_mime = upgrade_generic_mime("", &dot_ext);
    let fmt = build_direct_stream_format(
        url,
        url,
        &filename,
        &effective_mime,
        &dot_ext,
        0,
        "http",
        label,
        hdrs,
    );
    let tentative_supports_range = is_onion_probe_host(url);
    UniversalProbeOutcome {
        is_media_page: false,
        cacheable_direct: false,
        extractor: "direct-fallback".to_string(),
        title: base_name.clone(),
        filename,
        base_name,
        extension: dot_ext,
        mime_type: effective_mime,
        total_bytes: 0,
        supports_range: tentative_supports_range,
        resolved_url: url.to_string(),
        etag: None,
        last_modified: None,
        formats: vec![fmt],
    }
}

#[allow(clippy::too_many_arguments)]
fn build_direct_stream_format(
    url: &str,
    webpage_url: &str,
    _filename: &str,
    mime_type: &str,
    dot_ext: &str,
    total_bytes: u64,
    protocol: &str,
    label: &str,
    hdrs: &HashMap<String, String>,
) -> MediaStreamFormat {
    let norm_ext = normalize_extension(dot_ext);
    let ext_bare = norm_ext.trim_start_matches('.').to_string();
    let is_audio = mime_type.starts_with("audio/");
    let is_video = mime_type.starts_with("video/");
    let headers_json = serde_json::to_string(hdrs).unwrap_or_else(|_| "{}".to_string());
    MediaStreamFormat {
        itag: None,
        video_format_id: None,
        audio_format_id: None,
        url: url.to_string(),
        video_url: if is_video { Some(url.to_string()) } else { None },
        audio_url: if is_audio { Some(url.to_string()) } else { None },
        paired_audio_url: None,
        paired_audio_mime: None,
        paired_audio_bytes: 0,
        mime_type: mime_type.to_string(),
        container: ext_bare.clone(),
        container_ext: ext_bare,
        extension: norm_ext,
        quality_label: label.to_string(),
        width: None,
        height: None,
        fps: None,
        bitrate_bps: 0,
        content_length_bytes: total_bytes,
        total_bytes,
        size_mb: bytes_to_mb(total_bytes),
        is_progressive: !is_audio,
        has_video: is_video,
        has_audio: is_audio || is_video,
        needs_ffmpeg_mux: false,
        is_hls: protocol == "hls",
        protocol: protocol.to_string(),
        codec: None,
        required_headers: hdrs.clone(),
        http_headers_json: headers_json,
        webpage_url: Some(webpage_url.to_string()),
        is_capped_fallback: false,
        needs_ytdlp_url_resolve: false,
    }
}

fn sniff_magic_extension_universal(bytes: &[u8]) -> &'static str {
    let base = sniff_extension_from_magic_bytes(bytes);
    if base == ".zip" {
        if bytes.windows(5).any(|w| w == b"word/") {
            return ".docx";
        }
        if bytes.windows(3).any(|w| w == b"xl/") {
            return ".xlsx";
        }
        if bytes.windows(4).any(|w| w == b"ppt/") {
            return ".pptx";
        }
    }
    if !base.is_empty() {
        return base;
    }
    if bytes.len() >= 4 && &bytes[..4] == b"\x7FELF" {
        return ".elf";
    }
    if bytes.len() >= 64 && bytes[0] == b'M' && bytes[1] == b'Z' {
        return ".exe";
    }
    if bytes.len() >= 262 && &bytes[257..262] == b"ustar" {
        return ".tar";
    }
    for off in [32_769usize, 34_817, 36_865] {
        if bytes.len() >= off + 5 && &bytes[off..off + 5] == b"CD001" {
            return ".iso";
        }
    }
    ""
}

fn is_generic_basename(name: &str) -> bool {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return true;
    }
    let lower = trimmed.to_ascii_lowercase();
    let stem = lower.split('.').next().unwrap_or(&lower);
    matches!(
        lower.as_str(),
        "load"
            | "load_files"
            | "download"
            | "get"
            | "index"
            | "file"
            | "media"
            | "video"
            | "stream"
            | "bin"
            | "index.php"
            | "download.php"
            | "load.php"
            | "get.php"
    ) || matches!(
        stem,
        "load" | "load_files" | "download" | "get" | "index" | "file"
    ) && (lower.ends_with(".php")
        || lower.ends_with(".asp")
        || lower.ends_with(".aspx")
        || lower.ends_with(".jsp")
        || lower.ends_with(".cgi")
        || !lower.contains('.'))
}

fn host_slug_from_url(url_str: &str) -> String {
    Url::parse(url_str)
        .ok()
        .and_then(|u| u.host_str().map(|h| h.to_string()))
        .map(|h| {
            let clean: String = h
                .chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect();
            clean.trim_matches('_').to_string()
        })
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "download".to_string())
}

fn finalize_filename_140(raw_name: &str, dot_ext: &str) -> (String, String, String) {
    let norm_ext = normalize_extension(dot_ext);
    let combined = enforce_preserved_extension(raw_name, &norm_ext);
    let capped = if combined.chars().count() > 140 {
        let ext_len = norm_ext.chars().count();
        let stem_budget = 140usize.saturating_sub(ext_len).max(1);
        let stem_raw = strip_extension_suffix(&combined, &norm_ext);
        let stem_cut: String = stem_raw.chars().take(stem_budget).collect();
        let stem_trim = stem_cut.trim_end_matches(|c: char| c == ' ' || c == '.');
        format!("{}{}", if stem_trim.is_empty() { "download" } else { stem_trim }, norm_ext)
    } else {
        combined
    };
    let base_name = strip_extension_suffix(&capped, &norm_ext);
    (capped, base_name, norm_ext)
}

fn resolve_universal_filename(
    content_disp: Option<&str>,
    final_url: &str,
    mime_type: &str,
    magic_ext: &str,
    total_bytes: u64,
) -> (String, String, String) {
    let cd_clean = content_disp
        .map(|s| s.trim())
        .filter(|s| !s.is_empty());
    let url_clean = extract_url_path_basename(final_url)
        .filter(|s| !is_generic_basename(s));
    let raw_name = cd_clean
        .map(|s| s.to_string())
        .or(url_clean)
        .unwrap_or_else(|| host_slug_from_url(final_url));

    let prelim_ext = if !magic_ext.is_empty() {
        magic_ext.to_string()
    } else {
        resolve_display_extension_with_size(Some(&raw_name), final_url, Some(mime_type), total_bytes)
    };
    let final_ext = if prelim_ext.is_empty() {
        let from_mime = map_mime_to_extension(mime_type);
        if !from_mime.is_empty() {
            normalize_extension(from_mime)
        } else {
            ".bin".to_string()
        }
    } else {
        normalize_extension(&prelim_ext)
    };
    finalize_filename_140(&raw_name, &final_ext)
}

fn is_dash_url(url_str: &str) -> bool {
    let path = url_str
        .split('?')
        .next()
        .unwrap_or(url_str)
        .split('#')
        .next()
        .unwrap_or(url_str);
    path.to_ascii_lowercase().ends_with(".mpd")
}

fn trim_leading_ascii_ws(mut bytes: &[u8]) -> &[u8] {
    while let Some(&b) = bytes.first() {
        if b.is_ascii_whitespace() {
            bytes = &bytes[1..];
        } else {
            break;
        }
    }
    bytes
}

fn starts_with_ascii_ci(haystack: &[u8], needle: &[u8]) -> bool {
    haystack.len() >= needle.len() && haystack[..needle.len()].eq_ignore_ascii_case(needle)
}

fn contains_ascii_ci(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    haystack
        .windows(needle.len())
        .any(|w| w.eq_ignore_ascii_case(needle))
}

async fn read_up_to_limit(
    resp: &mut reqwest::Response,
    buf: &mut Vec<u8>,
    max_bytes: usize,
    per_chunk_timeout: Duration,
) {
    while buf.len() < max_bytes {
        match tokio::time::timeout(per_chunk_timeout, resp.chunk()).await {
            Ok(Ok(Some(chunk))) => {
                let take = (max_bytes - buf.len()).min(chunk.len());
                buf.extend_from_slice(&chunk[..take]);
            }
            _ => break,
        }
    }
}

fn resolve_relative_url(base_url: &str, raw_ref: &str) -> Option<String> {
    let cleaned = raw_ref
        .trim()
        .replace("&amp;", "&")
        .replace("\\/", "/");
    if cleaned.is_empty()
        || cleaned.starts_with('#')
        || cleaned.to_ascii_lowercase().starts_with("javascript:")
        || cleaned.to_ascii_lowercase().starts_with("data:")
        || cleaned.to_ascii_lowercase().starts_with("blob:")
    {
        return None;
    }
    let resolved = Url::parse(base_url)
        .ok()
        .and_then(|b| b.join(&cleaned).ok())
        .or_else(|| Url::parse(&cleaned).ok())?;
    if matches!(resolved.scheme(), "http" | "https") {
        Some(resolved.to_string())
    } else {
        None
    }
}

fn parse_hls_master_formats(
    manifest_url: &str,
    body: &str,
    hdrs: &HashMap<String, String>,
    page_url: &str,
) -> Vec<MediaStreamFormat> {
    let mut out = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let headers_json = serde_json::to_string(hdrs).unwrap_or_else(|_| "{}".to_string());
    let mut pending_meta: Option<(Option<u32>, Option<u32>, u64, Option<String>)> = None;

    for raw_line in body.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(attrs) = line.strip_prefix("#EXT-X-STREAM-INF:") {
            let mut width: Option<u32> = None;
            let mut height: Option<u32> = None;
            let mut bw: u64 = 0;
            let mut codecs: Option<String> = None;
            for part in attrs.split(',') {
                let p = part.trim();
                let pl = p.to_ascii_lowercase();
                if let Some(res) = pl.strip_prefix("resolution=") {
                    if let Some((ws, hs)) = res.split_once('x') {
                        width = ws.trim().parse::<u32>().ok();
                        height = hs.trim().parse::<u32>().ok();
                    }
                } else if let Some(b) = pl.strip_prefix("bandwidth=") {
                    bw = b.trim().parse::<u64>().unwrap_or(0);
                } else if pl.starts_with("codecs=") {
                    let val = p[7..].trim().trim_matches('"');
                    if !val.is_empty() {
                        codecs = Some(val.to_string());
                    }
                }
            }
            pending_meta = Some((width, height, bw, codecs));
            continue;
        }
        if line.starts_with('#') {
            continue;
        }
        if let Some((width, height, bw, codecs)) = pending_meta.take() {
            if let Some(abs_url) = resolve_relative_url(manifest_url, line) {
                if seen.insert(abs_url.clone()) {
                    let label = match (height, bw) {
                        (Some(h), b) if b > 0 => format!("{h}p · HLS · {} kbps", b / 1000),
                        (Some(h), _) => format!("{h}p · HLS"),
                        (None, b) if b > 0 => format!("HLS · {} kbps", b / 1000),
                        _ => "HLS Variant".to_string(),
                    };
                    out.push(MediaStreamFormat {
                        itag: None,
                        video_format_id: None,
                        audio_format_id: None,
                        url: abs_url.clone(),
                        video_url: Some(abs_url),
                        audio_url: None,
                        paired_audio_url: None,
                        paired_audio_mime: None,
                        paired_audio_bytes: 0,
                        mime_type: "video/mp2t".to_string(),
                        container: "ts".to_string(),
                        container_ext: "ts".to_string(),
                        extension: ".ts".to_string(),
                        quality_label: label,
                        width,
                        height,
                        fps: None,
                        bitrate_bps: bw,
                        content_length_bytes: 0,
                        total_bytes: 0,
                        size_mb: 0.0,
                        is_progressive: true,
                        has_video: true,
                        has_audio: true,
                        needs_ffmpeg_mux: false,
                        is_hls: true,
                        protocol: "hls".to_string(),
                        codec: codecs,
                        required_headers: hdrs.clone(),
                        http_headers_json: headers_json.clone(),
                        webpage_url: Some(page_url.to_string()),
                        is_capped_fallback: false,
                        needs_ytdlp_url_resolve: false,
                    });
                }
            }
        }
    }

    out.sort_by(|a, b| {
        b.height
            .unwrap_or(0)
            .cmp(&a.height.unwrap_or(0))
            .then_with(|| b.bitrate_bps.cmp(&a.bitrate_bps))
    });
    if seen.insert(manifest_url.to_string()) {
        out.push(MediaStreamFormat {
            itag: None,
            video_format_id: None,
            audio_format_id: None,
            url: manifest_url.to_string(),
            video_url: Some(manifest_url.to_string()),
            audio_url: None,
            paired_audio_url: None,
            paired_audio_mime: None,
            paired_audio_bytes: 0,
            mime_type: "application/vnd.apple.mpegurl".to_string(),
            container: "ts".to_string(),
            container_ext: "ts".to_string(),
            extension: ".ts".to_string(),
            quality_label: "HLS Master Playlist".to_string(),
            width: None,
            height: None,
            fps: None,
            bitrate_bps: 0,
            content_length_bytes: 0,
            total_bytes: 0,
            size_mb: 0.0,
            is_progressive: true,
            has_video: true,
            has_audio: true,
            needs_ffmpeg_mux: false,
            is_hls: true,
            protocol: "hls".to_string(),
            codec: None,
            required_headers: hdrs.clone(),
            http_headers_json: headers_json,
            webpage_url: Some(page_url.to_string()),
            is_capped_fallback: false,
            needs_ytdlp_url_resolve: false,
        });
    }
    out
}

fn extract_xml_attr(tag: &str, attr_name: &str) -> Option<String> {
    let lower = tag.to_ascii_lowercase();
    let needle = format!("{}=", attr_name.to_ascii_lowercase());
    let mut pos = 0usize;
    while let Some(rel) = lower[pos..].find(&needle) {
        let idx = pos + rel;
        let prev_ok = idx == 0 || !lower.as_bytes()[idx - 1].is_ascii_alphanumeric();
        if prev_ok {
            let val_start = idx + needle.len();
            let rest = tag[val_start..].trim_start();
            let quote = rest.as_bytes().first().copied()?;
            if quote == b'"' || quote == b'\'' {
                let inner = &rest[1..];
                let end = inner.find(quote as char)?;
                return Some(inner[..end].trim().to_string());
            }
            let end = rest
                .find(|c: char| c.is_ascii_whitespace() || c == '>' || c == '/')
                .unwrap_or(rest.len());
            return Some(rest[..end].trim().to_string());
        }
        pos = idx + needle.len();
    }
    None
}

fn parse_dash_mpd_formats(
    mpd_url: &str,
    body: &str,
    hdrs: &HashMap<String, String>,
    page_url: &str,
) -> Vec<MediaStreamFormat> {
    let mut out = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let lower = body.to_ascii_lowercase();
    let headers_json = serde_json::to_string(hdrs).unwrap_or_else(|_| "{}".to_string());
    let mut search = 0usize;

    while let Some(rel) = lower[search..].find("<representation") {
        let start = search + rel;
        let Some(tag_end_rel) = body[start..].find('>') else {
            break;
        };
        let tag_end = start + tag_end_rel;
        let tag = &body[start..=tag_end];
        let close_pos = lower[tag_end + 1..]
            .find("</representation>")
            .map(|r| tag_end + 1 + r)
            .unwrap_or(body.len());
        let inner = &body[tag_end + 1..close_pos];
        search = (close_pos + 17).min(body.len());

        let width = extract_xml_attr(tag, "width").and_then(|s| s.parse::<u32>().ok());
        let height = extract_xml_attr(tag, "height").and_then(|s| s.parse::<u32>().ok());
        let bw = extract_xml_attr(tag, "bandwidth")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let mime = extract_xml_attr(tag, "mimeType")
            .unwrap_or_else(|| "video/mp4".to_string())
            .to_ascii_lowercase();
        let codecs = extract_xml_attr(tag, "codecs");

        let base_url_opt = {
            let il = inner.to_ascii_lowercase();
            il.find("<baseurl>").and_then(|b_start| {
                let after = b_start + 9;
                il[after..]
                    .find("</baseurl>")
                    .map(|b_end| inner[after..after + b_end].trim().to_string())
            })
        };
        let resolved_url = base_url_opt
            .as_deref()
            .and_then(|u| resolve_relative_url(mpd_url, u))
            .unwrap_or_else(|| mpd_url.to_string());
        if !seen.insert(resolved_url.clone()) {
            continue;
        }
        let is_audio = mime.starts_with("audio/");
        let ext = if is_audio { ".m4a" } else { ".mp4" };
        let label = match (is_audio, height, bw) {
            (true, _, b) if b > 0 => format!("DASH Audio · {} kbps", b / 1000),
            (true, _, _) => "DASH Audio".to_string(),
            (false, Some(h), b) if b > 0 => format!("{h}p · DASH · {} kbps", b / 1000),
            (false, Some(h), _) => format!("{h}p · DASH"),
            (false, None, b) if b > 0 => format!("DASH · {} kbps", b / 1000),
            _ => "DASH Stream".to_string(),
        };
        out.push(MediaStreamFormat {
            itag: None,
            video_format_id: None,
            audio_format_id: None,
            url: resolved_url.clone(),
            video_url: if is_audio { None } else { Some(resolved_url.clone()) },
            audio_url: if is_audio { Some(resolved_url) } else { None },
            paired_audio_url: None,
            paired_audio_mime: None,
            paired_audio_bytes: 0,
            mime_type: mime,
            container: ext.trim_start_matches('.').to_string(),
            container_ext: ext.trim_start_matches('.').to_string(),
            extension: ext.to_string(),
            quality_label: label,
            width,
            height,
            fps: None,
            bitrate_bps: bw,
            content_length_bytes: 0,
            total_bytes: 0,
            size_mb: 0.0,
            is_progressive: !is_audio,
            has_video: !is_audio,
            has_audio: is_audio,
            needs_ffmpeg_mux: false,
            is_hls: false,
            protocol: "dash".to_string(),
            codec: codecs,
            required_headers: hdrs.clone(),
            http_headers_json: headers_json.clone(),
            webpage_url: Some(page_url.to_string()),
            is_capped_fallback: false,
            needs_ytdlp_url_resolve: false,
        });
    }

    if out.is_empty() {
        out.push(MediaStreamFormat {
            itag: None,
            video_format_id: None,
            audio_format_id: None,
            url: mpd_url.to_string(),
            video_url: Some(mpd_url.to_string()),
            audio_url: None,
            paired_audio_url: None,
            paired_audio_mime: None,
            paired_audio_bytes: 0,
            mime_type: "application/dash+xml".to_string(),
            container: "mpd".to_string(),
            container_ext: "mpd".to_string(),
            extension: ".mpd".to_string(),
            quality_label: "DASH Manifest".to_string(),
            width: None,
            height: None,
            fps: None,
            bitrate_bps: 0,
            content_length_bytes: 0,
            total_bytes: 0,
            size_mb: 0.0,
            is_progressive: true,
            has_video: true,
            has_audio: true,
            needs_ffmpeg_mux: false,
            is_hls: false,
            protocol: "dash".to_string(),
            codec: None,
            required_headers: hdrs.clone(),
            http_headers_json: headers_json,
            webpage_url: Some(page_url.to_string()),
            is_capped_fallback: false,
            needs_ytdlp_url_resolve: false,
        });
    }
    out
}

fn extract_meta_refresh_url(html: &str, base_url: &str) -> Option<String> {
    let lower = html.to_ascii_lowercase();
    let mut pos = 0usize;
    while let Some(rel) = lower[pos..].find("<meta") {
        let start = pos + rel;
        let end = html[start..].find('>')? + start;
        let tag = &html[start..=end];
        if let Some(http_eq) = extract_xml_attr(tag, "http-equiv") {
            if http_eq.eq_ignore_ascii_case("refresh") {
                if let Some(content) = extract_xml_attr(tag, "content") {
                    let cl = content.to_ascii_lowercase();
                    if let Some(idx) = cl.find("url=") {
                        let raw_u = content[idx + 4..].trim().trim_matches(|c| c == '\'' || c == '"');
                        return resolve_relative_url(base_url, raw_u);
                    }
                }
            }
        }
        pos = end + 1;
    }
    None
}

fn is_downloadable_file_link(url_str: &str) -> bool {
    let path = url_str
        .split('?')
        .next()
        .unwrap_or(url_str)
        .split('#')
        .next()
        .unwrap_or(url_str)
        .to_ascii_lowercase();
    [
        ".mp4", ".mkv", ".webm", ".mov", ".m3u8", ".mpd", ".mp3", ".m4a", ".flac", ".zip", ".rar",
        ".7z", ".apk", ".pdf", ".iso", ".exe", ".dmg", ".torrent",
    ]
    .iter()
    .any(|ext| path.ends_with(ext))
}

fn extract_html_media_and_file_links(
    html: &str,
    base_url: &str,
    hdrs: &HashMap<String, String>,
) -> Vec<MediaStreamFormat> {
    let mut out = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let lower = html.to_ascii_lowercase();

    let mut push_candidate = |raw_url: &str, tag_label: &str| {
        if out.len() >= 32 {
            return;
        }
        let Some(abs_url) = resolve_relative_url(base_url, raw_url) else {
            return;
        };
        if !seen.insert(abs_url.clone()) {
            return;
        }
        let guessed_mime = guess_mime_from_url(&abs_url).to_string();
        let dot_ext = resolve_display_extension(None, &abs_url, Some(&guessed_mime));
        let proto = if is_hls_url(&abs_url) {
            "hls"
        } else if is_dash_url(&abs_url) {
            "dash"
        } else {
            "http"
        };
        let label = if !dot_ext.is_empty() {
            format!("{tag_label} · {}", dot_ext.trim_start_matches('.').to_ascii_uppercase())
        } else {
            tag_label.to_string()
        };
        let fname = extract_url_path_basename(&abs_url).unwrap_or_else(|| "download".to_string());
        out.push(build_direct_stream_format(
            &abs_url,
            base_url,
            &fname,
            &upgrade_generic_mime(&guessed_mime, &dot_ext),
            &dot_ext,
            0,
            proto,
            &label,
            hdrs,
        ));
    };

    // Scan `<video>`, `<audio>`, `<source>`, `<meta property="og:video*">`, `<a href>`
    let mut pos = 0usize;
    while let Some(lt_rel) = html[pos..].find('<') {
        let start = pos + lt_rel;
        let Some(gt_rel) = html[start..].find('>') else {
            break;
        };
        let end = start + gt_rel;
        let tag = &html[start..=end];
        let t_low = &lower[start..=end];
        pos = end + 1;

        if t_low.starts_with("<video") {
            if let Some(src) = extract_xml_attr(tag, "src") {
                push_candidate(&src, "Video");
            }
        } else if t_low.starts_with("<audio") {
            if let Some(src) = extract_xml_attr(tag, "src") {
                push_candidate(&src, "Audio");
            }
        } else if t_low.starts_with("<source") {
            if let Some(src) = extract_xml_attr(tag, "src") {
                push_candidate(&src, "Media Source");
            }
        } else if t_low.starts_with("<meta") {
            if let Some(prop) = extract_xml_attr(tag, "property") {
                let pl = prop.to_ascii_lowercase();
                if matches!(pl.as_str(), "og:video" | "og:video:url" | "og:video:secure_url") {
                    if let Some(content) = extract_xml_attr(tag, "content") {
                        push_candidate(&content, "OG Video");
                    }
                }
            }
        } else if t_low.starts_with("<a ") || t_low.starts_with("<a\t") || t_low.starts_with("<a\n") {
            let has_download_attr = t_low.contains(" download") || t_low.contains("\tdownload");
            if let Some(href) = extract_xml_attr(tag, "href") {
                if has_download_attr || is_downloadable_file_link(&href) {
                    push_candidate(&href, "File Link");
                }
            }
        }
    }

    // Scan JSON-LD `"contentUrl": "..."`
    let mut jpos = 0usize;
    while let Some(rel) = lower[jpos..].find("\"contenturl\"") {
        let idx = jpos + rel + 12;
        if let Some(colon_rel) = html[idx..].find(':') {
            let after_colon = html[idx + colon_rel + 1..].trim_start();
            if let Some(stripped) = after_colon.strip_prefix('"') {
                if let Some(end_q) = stripped.find('"') {
                    push_candidate(&stripped[..end_q], "JSON-LD Media");
                }
            }
        }
        jpos = idx;
    }

    out
}

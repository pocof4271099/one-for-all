use std::collections::{HashMap, HashSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use log::{info, warn};
use parking_lot::RwLock;
use regex::Regex;
use reqwest::header::{
    ACCEPT, ACCEPT_ENCODING, AUTHORIZATION, CONTENT_TYPE, COOKIE, ORIGIN, REFERER, USER_AGENT,
};
use reqwest::{Client, StatusCode};
use serde_json::{json, Value};
use sha1::{Digest, Sha1};
use tokio::process::Command;
use tokio::sync::{Mutex as AsyncMutex, Notify};
use tokio::task::JoinSet;
use url::Url;

use crate::hls_downloader::{parse_master_playlist, parse_media_playlist};
use crate::media_fetcher::{
    build_youtube_media_result, is_googlevideo_url, is_sabr_or_youtube_hls_url,
    is_valid_youtube_id, parse_fps_from_note, parse_height_from_text, parse_json_f64,
    parse_json_u64, resolve_youtube_standard_tier, split_mime_and_codecs,
    strip_gvs_transient_params, MediaFetchResult, ParsedYouTubeMeta, RawYtDlpFormat,
};
use crate::models::{now_epoch_secs, DownloadProtocol};

const INNERTUBE_PLAYER_ENDPOINT: &str =
    "https://www.youtube.com/youtubei/v1/player?prettyPrint=false";
const YOUTUBE_SW_JS_DATA_URL: &str = "https://www.youtube.com/sw.js_data";
const YOUTUBE_IFRAME_API_URL: &str = "https://www.youtube.com/iframe_api";
const INNERTUBE_REQUEST_TIMEOUT: Duration = Duration::from_secs(12);
const VISITOR_ID_FETCH_TIMEOUT: Duration = Duration::from_secs(4);
const PLAYER_JS_FETCH_TIMEOUT: Duration = Duration::from_secs(6);
const PLAYER_JS_MAX_BYTES: usize = 8 * 1024 * 1024;
const PLAYER_JS_CACHE_TTL_SECS: u64 = 24 * 60 * 60;
const VISITOR_DATA_CACHE_TTL_SECS: u64 = 30 * 60;
const INNERTUBE_EXPIRE_SAFETY_MARGIN_SECS: u64 = 120;
const INNERTUBE_DEFAULT_TTL_SECS: u64 = 30 * 60;
const LIVE_STREAM_EXPIRE_SAFETY_MARGIN_SECS: u64 = 60;
const DEFAULT_LIVE_STREAM_UA: &str =
    "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Mobile Safari/537.36";

/// Hardened dual preflight gate thresholds (catches IOS 4–7 MiB pot-less 403 cutoff before caching).
const PREFLIGHT_VIDEO_MIN_OFFSET: u64 = 4 * 1024 * 1024;
const PREFLIGHT_VIDEO_MID_THRESHOLD: u64 = 8 * 1024 * 1024;
const PREFLIGHT_AUDIO_OFFSET: u64 = 1_048_576;
const PREFLIGHT_TIMEOUT: Duration = Duration::from_millis(2_500);
const HLS_FETCH_TIMEOUT: Duration = Duration::from_millis(3_000);
const HLS_PLAYLIST_MAX_BYTES: usize = 2 * 1024 * 1024;
const QJS_EXEC_TIMEOUT: Duration = Duration::from_millis(3_500);
const MAX_QJS_CACHE_ENTRIES: usize = 512;
const MAX_SESSION_VIDEOS: usize = 64;
const MAX_WEBVIEW_PLAYER_SLOTS: usize = 32;
const WEBVIEW_PLAYER_TTL_SECS: u64 = 30 * 60;
const FRESH_GLOBAL_POT_MAX_AGE_SECS: u64 = 5 * 60;
const POT_TOKEN_SIGNAL_PREFIX: &str = "pot://token/";

/// Extractor tag stored on `MediaFetchResult::extractor` for pure-Rust InnerTube direct results.
pub const INNERTUBE_EXTRACTOR_NAME: &str = "youtube-innertube";
/// Extractor tag for live signed+PO-token GVS streams captured directly from Chromium playback.
pub const LIVE_WEBVIEW_EXTRACTOR_NAME: &str = "youtube-webview-live";
/// Extractor tag for WebView `streamingData` deciphered directly in Rust via batched `libqjs.so`.
pub const WEBVIEW_DIRECT_EXTRACTOR_NAME: &str = "youtube-webview-direct";

// ============================================================================
// Native Runtime Directory Registration & QuickJS Discovery
// ============================================================================

fn registered_tools_dir() -> &'static RwLock<Option<PathBuf>> {
    static DIR: OnceLock<RwLock<Option<PathBuf>>> = OnceLock::new();
    DIR.get_or_init(|| RwLock::new(None))
}

/// Registers the Android app's native library directory (holding `libqjs.so`) without
/// requiring any JNI signature changes.
pub fn register_tools_dir(dir: &Path) {
    if dir.as_os_str().is_empty() {
        return;
    }
    *registered_tools_dir().write() = Some(dir.to_path_buf());
}

fn find_qjs_in_dir(dir: &Path) -> Option<PathBuf> {
    for name in ["libqjs.so", "qjs"] {
        let candidate = dir.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

/// Discovers the bundled QuickJS executable (`libqjs.so`) from the registered native library
/// directory, `/proc/self/maps` (sibling of `liboneforall_rust.so`), or `current_exe()`.
fn discover_qjs_binary() -> Option<PathBuf> {
    if let Some(ref dir) = *registered_tools_dir().read() {
        if let Some(found) = find_qjs_in_dir(dir) {
            return Some(found);
        }
    }

    if let Ok(maps) = std::fs::read_to_string("/proc/self/maps") {
        for line in maps.lines() {
            if !line.contains("liboneforall_rust.so") {
                continue;
            }
            if let Some(idx) = line.find('/') {
                let so_path = line[idx..].trim();
                let clean = so_path
                    .split_whitespace()
                    .next()
                    .unwrap_or(so_path);
                if let Some(parent) = Path::new(clean).parent() {
                    if let Some(found) = find_qjs_in_dir(parent) {
                        return Some(found);
                    }
                }
            }
        }
    }

    if let Ok(exe) = std::env::current_exe() {
        if let Some(parent) = exe.parent() {
            if let Some(found) = find_qjs_in_dir(parent) {
                return Some(found);
            }
        }
    }

    None
}

/// Discovers a writable cache directory for YouTube's active player JS (`24h` disk cache)
/// and short-lived QuickJS solver scripts without changing JNI signatures.
fn discover_player_js_cache_dir() -> PathBuf {
    if let Ok(bytes) = std::fs::read("/proc/self/cmdline") {
        let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
        if let Ok(raw_pkg) = std::str::from_utf8(&bytes[..end]) {
            let pkg = raw_pkg.trim();
            let valid_pkg = !pkg.is_empty()
                && pkg.len() <= 128
                && pkg
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'_');
            if valid_pkg {
                for base in ["/data/user/0", "/data/data"] {
                    let candidate = Path::new(base)
                        .join(pkg)
                        .join("cache")
                        .join("yt_player_js");
                    if std::fs::create_dir_all(&candidate).is_ok() {
                        return candidate;
                    }
                }
            }
        }
    }
    let fallback = std::env::temp_dir().join("oneforall_yt_player_js");
    let _ = std::fs::create_dir_all(&fallback);
    fallback
}

/// RAII cleanup guard that deletes a temporary QuickJS script file on drop (even on timeout/abort).
struct TempScriptGuard {
    path: PathBuf,
}

impl Drop for TempScriptGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

// ============================================================================
// WebView YouTube Session Token & Live Verified GVS Stream Store
// ============================================================================

#[derive(Debug, Clone)]
pub struct LiveYoutubeStreamEntry {
    pub video_id: String,
    pub itag: u32,
    pub clean_url: String,
    pub user_agent: String,
    pub mime_type: String,
    pub content_length_bytes: u64,
    pub expire_epoch_secs: u64,
    pub captured_at_epoch: u64,
}

#[derive(Debug, Clone, Default)]
pub struct LiveStreamIngestOutcome {
    pub itag: Option<u32>,
    pub captured_new_pot: bool,
    pub po_token_len: usize,
    pub cached_stream: bool,
}

#[derive(Debug, Clone, Default)]
pub struct YoutubeSessionTokens {
    pub visitor_data: Option<String>,
    pub po_token: Option<String>,
    pub cookies: Option<String>,
    /// Verified live `itag -> LiveYoutubeStreamEntry` captured directly from playing Chromium.
    pub direct_playback_urls: HashMap<u32, LiveYoutubeStreamEntry>,
    pub po_token_updated_at_epoch: u64,
    pub updated_at_epoch: u64,
}

#[derive(Default)]
struct SessionTokenStore {
    by_video: HashMap<String, YoutubeSessionTokens>,
    latest: YoutubeSessionTokens,
}

fn session_store() -> &'static RwLock<SessionTokenStore> {
    static STORE: OnceLock<RwLock<SessionTokenStore>> = OnceLock::new();
    STORE.get_or_init(|| RwLock::new(SessionTokenStore::default()))
}

fn session_token_notify() -> &'static Notify {
    static NOTIFY: OnceLock<Notify> = OnceLock::new();
    NOTIFY.get_or_init(Notify::new)
}

/// 30-minute in-memory cache for auto-fetched `X-Goog-Visitor-Id` tokens used when no
/// browser-captured `visitorData` is available (e.g. cold-pasted YouTube links).
fn visitor_data_cache() -> &'static RwLock<Option<(String, u64)>> {
    static CACHE: OnceLock<RwLock<Option<(String, u64)>>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(None))
}

/// Dedicated 30-minute cookieless `visitorData` cache for `TVHTML5` (avoids mobile-web mismatch).
fn tv_visitor_data_cache() -> &'static RwLock<Option<(String, u64)>> {
    static CACHE: OnceLock<RwLock<Option<(String, u64)>>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(None))
}

#[derive(Debug, Clone)]
struct WebViewRawPlayerSlot {
    webpage_url: String,
    raw_json: String,
    player_js_url: Option<String>,
    sts: Option<u32>,
    visitor_data: Option<String>,
    po_token: Option<String>,
    stored_at_epoch: u64,
    slot_seq: u64,
    /// No format has a `url` or `signatureCipher`, so there is nothing for `libqjs` to solve.
    sabr_only: bool,
}

fn next_webview_player_seq() -> u64 {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    SEQ.fetch_add(1, Ordering::Relaxed)
}

fn webview_player_notify() -> &'static Notify {
    static NOTIFY: OnceLock<Notify> = OnceLock::new();
    NOTIFY.get_or_init(Notify::new)
}

fn webview_player_store() -> &'static RwLock<HashMap<String, WebViewRawPlayerSlot>> {
    static STORE: OnceLock<RwLock<HashMap<String, WebViewRawPlayerSlot>>> = OnceLock::new();
    STORE.get_or_init(|| RwLock::new(HashMap::new()))
}

fn normalize_player_js_url(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let candidate = if trimmed.starts_with("/s/player/") {
        format!("https://www.youtube.com{trimmed}")
    } else if trimmed.starts_with("https://www.youtube.com/s/player/")
        || trimmed.starts_with("https://m.youtube.com/s/player/")
    {
        trimmed.to_string()
    } else {
        return None;
    };
    if candidate.contains(' ') || candidate.contains('\n') || candidate.contains('\r') {
        return None;
    }
    Some(candidate)
}

fn extract_player_js_hash_from_url(raw_url: &str) -> Option<String> {
    let after = raw_url.split("/s/player/").nth(1)?;
    let hash = after.split('/').next()?.trim();
    if hash.len() >= 6
        && hash.len() <= 24
        && hash
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    {
        Some(hash.to_string())
    } else {
        None
    }
}

/// Stores WebView's raw `streamingData` payload (plus optional `playerJsUrl`, `sts`, `visitorData`,
/// and `poToken`) in a 30-minute per-`video_id` slot for direct `libqjs.so` deciphering.
/// Returns `true` when the payload included usable `playerJsUrl` or `poToken`.
pub fn store_webview_player_payload(video_id: &str, webpage_url: &str, raw_json: &str) -> bool {
    let clean_vid = video_id.trim();
    if !is_valid_youtube_id(clean_vid) {
        return false;
    }
    let Ok(root) = serde_json::from_str::<Value>(raw_json) else {
        return false;
    };
    let pr = root.get("playerResponse").unwrap_or(&root);
    let has_streaming = pr
        .get("streamingData")
        .and_then(|sd| {
            let a = sd
                .get("adaptiveFormats")
                .and_then(|v| v.as_array())
                .map_or(0, Vec::len);
            let p = sd
                .get("formats")
                .and_then(|v| v.as_array())
                .map_or(0, Vec::len);
            (a + p > 0).then_some(())
        })
        .is_some();
    if !has_streaming {
        return false;
    }

    let (mut direct_url, mut cipher_url, mut sabr_formats) = (0usize, 0usize, 0usize);
    for key in ["adaptiveFormats", "formats"] {
        let entries = pr
            .get("streamingData")
            .and_then(|sd| sd.get(key))
            .and_then(Value::as_array);
        for entry in entries.into_iter().flatten() {
            let has = |name: &str| {
                entry
                    .get(name)
                    .and_then(Value::as_str)
                    .is_some_and(|v| !v.trim().is_empty())
            };
            if has("url") {
                direct_url += 1;
            } else if has("signatureCipher") || has("cipher") {
                cipher_url += 1;
            } else {
                sabr_formats += 1;
            }
        }
    }
    let sabr_only = direct_url == 0 && cipher_url == 0;
    if sabr_only {
        log::debug!(
            "WebView playerResponse is SABR-only ({sabr_formats} formats); skipping libqjs decipher"
        );
    }

    let player_js_url = root
        .get("playerJsUrl")
        .or_else(|| pr.get("playerJsUrl"))
        .and_then(|v| v.as_str())
        .and_then(normalize_player_js_url);
    let sts = root
        .get("sts")
        .or_else(|| pr.get("sts"))
        .and_then(|v| {
            v.as_u64()
                .or_else(|| v.as_str().and_then(|s| s.trim().parse::<u64>().ok()))
        })
        .and_then(|n| u32::try_from(n).ok())
        .filter(|&n| n > 0);
    let visitor_data = root
        .get("responseContext")
        .or_else(|| pr.get("responseContext"))
        .and_then(|rc| rc.get("visitorData"))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string);
    let po_token = root
        .get("serviceIntegrityDimensions")
        .or_else(|| pr.get("serviceIntegrityDimensions"))
        .and_then(|sid| sid.get("poToken"))
        .or_else(|| root.get("poToken"))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| s.len() >= 16)
        .map(str::to_string);

    if visitor_data.is_some() || po_token.is_some() {
        update_youtube_session(
            clean_vid,
            visitor_data.as_deref().unwrap_or(""),
            po_token.as_deref().unwrap_or(""),
            "",
        );
    }

    let canonical_wp = if webpage_url.trim().is_empty() {
        format!("https://www.youtube.com/watch?v={clean_vid}")
    } else {
        webpage_url.trim().to_string()
    };
    let now = now_epoch_secs();
    let has_rich_hints = player_js_url.is_some() || po_token.is_some();

    let mut store = webview_player_store().write();
    if store.len() >= MAX_WEBVIEW_PLAYER_SLOTS && !store.contains_key(clean_vid) {
        store.retain(|_, s| now.saturating_sub(s.stored_at_epoch) < WEBVIEW_PLAYER_TTL_SECS);
        if store.len() >= MAX_WEBVIEW_PLAYER_SLOTS {
            if let Some(oldest) = store
                .iter()
                .min_by_key(|(_, s)| s.stored_at_epoch)
                .map(|(k, _)| k.clone())
            {
                store.remove(&oldest);
            }
        }
    }
    let existing_player_js = store
        .get(clean_vid)
        .and_then(|s| s.player_js_url.clone());
    let existing_sts = store.get(clean_vid).and_then(|s| s.sts);
    let existing_vd = store.get(clean_vid).and_then(|s| s.visitor_data.clone());
    let existing_pot = store.get(clean_vid).and_then(|s| s.po_token.clone());

    let slot_seq = next_webview_player_seq();
    store.insert(
        clean_vid.to_string(),
        WebViewRawPlayerSlot {
            webpage_url: canonical_wp,
            raw_json: raw_json.to_string(),
            player_js_url: player_js_url.or(existing_player_js),
            sts: sts.or(existing_sts),
            visitor_data: visitor_data.or(existing_vd),
            po_token: po_token.or(existing_pot),
            stored_at_epoch: now,
            slot_seq,
            sabr_only,
        },
    );
    drop(store);
    webview_player_notify().notify_waiters();
    has_rich_hints
}

/// Returns the monotonic sequence number for a fresh WebView player payload slot, if present.
pub fn webview_player_payload_seq(video_id: &str) -> Option<u64> {
    let clean_vid = video_id.trim();
    if !is_valid_youtube_id(clean_vid) {
        return None;
    }
    let now = now_epoch_secs();
    let store = webview_player_store().read();
    store
        .get(clean_vid)
        .filter(|s| now.saturating_sub(s.stored_at_epoch) < WEBVIEW_PLAYER_TTL_SECS)
        .filter(|s| !s.sabr_only)
        .map(|s| s.slot_seq)
}

/// Returns the WebView-captured `playerJsUrl` hint for `video_id`, if present and non-expired.
pub fn get_webview_player_js_url_hint(video_id: &str) -> Option<String> {
    let clean_vid = video_id.trim();
    if !is_valid_youtube_id(clean_vid) {
        return None;
    }
    let now = now_epoch_secs();
    let store = webview_player_store().read();
    store
        .get(clean_vid)
        .filter(|s| now.saturating_sub(s.stored_at_epoch) < WEBVIEW_PLAYER_TTL_SECS)
        .and_then(|s| s.player_js_url.clone())
        .or_else(|| {
            // `base.js` is shared across videos, so the newest captured URL is a good hint.
            store
                .values()
                .filter(|s| now.saturating_sub(s.stored_at_epoch) < WEBVIEW_PLAYER_TTL_SECS)
                .filter(|s| s.player_js_url.is_some())
                .max_by_key(|s| s.slot_seq)
                .and_then(|s| s.player_js_url.clone())
        })
}

/// Waits up to `max_wait` for either a fresh `poToken` or a newer WebView player payload slot
/// (`slot_seq != seen_seq`), waking immediately on arrival.
pub async fn wait_for_pot_or_webview_player(
    video_id: &str,
    seen_seq: Option<u64>,
    max_wait: Duration,
) -> (bool, Option<u64>) {
    let clean_vid = video_id.trim();
    let check_now = || -> (bool, Option<u64>) {
        let pot = has_fresh_po_token(clean_vid);
        let seq = webview_player_payload_seq(clean_vid);
        (pot, seq)
    };
    if max_wait.is_zero() {
        return check_now();
    }
    let deadline = tokio::time::Instant::now() + max_wait;
    loop {
        let pot_notified = session_token_notify().notified();
        let wv_notified = webview_player_notify().notified();
        tokio::pin!(pot_notified);
        tokio::pin!(wv_notified);
        pot_notified.as_mut().enable();
        wv_notified.as_mut().enable();

        let (pot, seq) = check_now();
        if pot || (seq.is_some() && seq != seen_seq) {
            return (pot, seq);
        }
        let now_inst = tokio::time::Instant::now();
        if now_inst >= deadline {
            return (pot, seq);
        }
        let remaining = deadline.saturating_duration_since(now_inst);
        tokio::select! {
            _ = &mut pot_notified => continue,
            _ = &mut wv_notified => continue,
            _ = tokio::time::sleep(remaining) => return check_now(),
        }
    }
}

pub fn has_webview_player_payload(video_id: &str) -> bool {
    webview_player_payload_seq(video_id).is_some()
}

#[derive(Debug, Clone)]
struct CachedPlayerJs {
    hash: String,
    sts: Option<u32>,
    js_source: String,
    fetched_at_epoch: u64,
}

fn player_js_cache() -> &'static RwLock<Option<CachedPlayerJs>> {
    static CACHE: OnceLock<RwLock<Option<CachedPlayerJs>>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(None))
}

fn player_js_fetch_lock() -> &'static AsyncMutex<()> {
    static LOCK: OnceLock<AsyncMutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| AsyncMutex::new(()))
}

#[derive(Default)]
struct QjsSolvedCache {
    sigs: HashMap<(String, String), String>,
    ns: HashMap<(String, String), String>,
}

fn qjs_solved_cache() -> &'static RwLock<QjsSolvedCache> {
    static CACHE: OnceLock<RwLock<QjsSolvedCache>> = OnceLock::new();
    CACHE.get_or_init(|| RwLock::new(QjsSolvedCache::default()))
}

fn next_script_seq() -> u64 {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    SEQ.fetch_add(1, Ordering::Relaxed)
}

#[inline]
fn has_fresh_po_token_locked(store: &SessionTokenStore, clean_vid: &str, now: u64) -> bool {
    if is_valid_youtube_id(clean_vid) {
        if let Some(entry) = store.by_video.get(clean_vid) {
            if entry
                .po_token
                .as_deref()
                .is_some_and(|p| !p.trim().is_empty())
            {
                return true;
            }
        }
    }
    store
        .latest
        .po_token
        .as_deref()
        .is_some_and(|p| !p.trim().is_empty())
        && store.latest.po_token_updated_at_epoch > 0
        && now.saturating_sub(store.latest.po_token_updated_at_epoch) < FRESH_GLOBAL_POT_MAX_AGE_SECS
}

/// Returns `true` immediately when a fresh non-empty `po_token` is cached
/// for `video_id` (or globally within `FRESH_GLOBAL_POT_MAX_AGE_SECS`).
pub fn has_fresh_po_token(video_id: &str) -> bool {
    let now = now_epoch_secs();
    let store = session_store().read();
    has_fresh_po_token_locked(&store, video_id.trim(), now)
}

/// Waits up to `max_wait` for a fresh non-empty `po_token` for `video_id`
/// (or a fresh `< 5 min` global WebView `po_token`).
/// Returns `true` immediately when already present, or `false` on timeout.
pub async fn wait_for_pot_or_session(video_id: &str, max_wait: Duration) -> bool {
    let clean_vid = video_id.trim();
    if max_wait.is_zero() {
        let now = now_epoch_secs();
        let store = session_store().read();
        return has_fresh_po_token_locked(&store, clean_vid, now);
    }
    let deadline = tokio::time::Instant::now() + max_wait;
    loop {
        let notified = session_token_notify().notified();
        tokio::pin!(notified);
        notified.as_mut().enable();
        {
            let now = now_epoch_secs();
            let store = session_store().read();
            if has_fresh_po_token_locked(&store, clean_vid, now) {
                return true;
            }
        }
        let now_inst = tokio::time::Instant::now();
        if now_inst >= deadline {
            return false;
        }
        let remaining = deadline.saturating_duration_since(now_inst);
        match tokio::time::timeout(remaining, &mut notified).await {
            Ok(()) => continue,
            Err(_) => {
                let now = now_epoch_secs();
                let store = session_store().read();
                return has_fresh_po_token_locked(&store, clean_vid, now);
            }
        }
    }
}

/// Decodes a `pot://token/<raw_or_percent_encoded_token>` synthetic signal if present.
fn extract_pot_token_signal(raw_input: &str) -> Option<String> {
    let trimmed = raw_input.trim();
    let prefix_len = POT_TOKEN_SIGNAL_PREFIX.len();
    if trimmed.len() <= prefix_len
        || !trimmed[..prefix_len].eq_ignore_ascii_case(POT_TOKEN_SIGNAL_PREFIX)
    {
        return None;
    }
    let token_part = trimmed[prefix_len..]
        .split('?')
        .next()
        .unwrap_or("")
        .split('#')
        .next()
        .unwrap_or("")
        .trim();
    if token_part.is_empty() {
        return None;
    }
    let bytes = token_part.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2])) {
                decoded.push((hi << 4) | lo);
                i += 3;
                continue;
            }
        }
        decoded.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(decoded)
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .or_else(|| Some(token_part.to_string()))
}

#[inline]
fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

#[inline]
fn normalize_opt_token(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed.to_string())
    }
}

#[inline]
fn is_known_audio_itag(itag: u32) -> bool {
    matches!(
        itag,
        139 | 140 | 141 | 171 | 172 | 249 | 250 | 251 | 256 | 258 | 327 | 328
    )
}

#[inline]
fn evict_oldest_session_if_full(store: &mut SessionTokenStore, incoming_vid: &str) {
    if store.by_video.len() >= MAX_SESSION_VIDEOS && !store.by_video.contains_key(incoming_vid) {
        if let Some(oldest_key) = store
            .by_video
            .iter()
            .min_by_key(|(_, val)| val.updated_at_epoch)
            .map(|(k, _)| k.clone())
        {
            store.by_video.remove(&oldest_key);
        }
    }
}

/// Percent-encodes a query parameter value according to RFC 3986 unreserved characters.
fn percent_encode_query_value(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + input.len() / 4);
    for b in input.bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => {
                out.push(b as char);
            }
            _ => {
                const HEX: &[u8; 16] = b"0123456789ABCDEF";
                out.push('%');
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0F) as usize] as char);
            }
        }
    }
    out
}

/// Checks whether a URL already carries a non-empty `pot=` query parameter.
fn url_has_pot_param(url: &str) -> bool {
    if let Ok(parsed) = Url::parse(url) {
        for (k, v) in parsed.query_pairs() {
            if k.eq_ignore_ascii_case("pot") && !v.trim().is_empty() {
                return true;
            }
        }
        return false;
    }
    url.contains("?pot=") || url.contains("&pot=")
}

/// Appends `&pot=<url_encoded_pot>` to a GVS stream URL when `pot` is non-empty and absent.
fn append_pot_param_if_missing(clean_url: &str, po_token: Option<&str>) -> String {
    let Some(pot) = po_token.map(str::trim).filter(|s| !s.is_empty()) else {
        return clean_url.to_string();
    };
    if url_has_pot_param(clean_url) {
        return clean_url.to_string();
    }
    let sep = if clean_url.contains('?') { '&' } else { '?' };
    format!("{clean_url}{sep}pot={}", percent_encode_query_value(pot))
}

fn extract_query_param(url: &str, target: &str) -> Option<String> {
    let parsed = Url::parse(url).ok()?;
    for (k, v) in parsed.query_pairs() {
        if k.eq_ignore_ascii_case(target) {
            let trimmed = v.trim();
            if !trimmed.is_empty() {
                return Some(trimmed.to_string());
            }
        }
    }
    None
}

fn replace_or_append_query_param(url: &str, key: &str, value: &str) -> String {
    let encoded_key = percent_encode_query_value(key);
    let encoded_val = percent_encode_query_value(value);
    let Some((base, rest)) = url.split_once('?') else {
        return format!("{url}?{encoded_key}={encoded_val}");
    };
    let (query, frag) = match rest.split_once('#') {
        Some((q, f)) => (q, Some(f)),
        None => (rest, None),
    };
    let mut parts: Vec<String> = Vec::with_capacity(16);
    let mut replaced = false;
    for pair in query.split('&') {
        if pair.is_empty() {
            continue;
        }
        let pair_key = pair.split('=').next().unwrap_or("");
        if pair_key.eq_ignore_ascii_case(key) || pair_key.eq_ignore_ascii_case(&encoded_key) {
            if !replaced {
                parts.push(format!("{encoded_key}={encoded_val}"));
                replaced = true;
            }
        } else {
            parts.push(pair.to_string());
        }
    }
    if !replaced {
        parts.push(format!("{encoded_key}={encoded_val}"));
    }
    match frag {
        Some(f) => format!("{base}?{}#{f}", parts.join("&")),
        None => format!("{base}?{}", parts.join("&")),
    }
}

/// Updates per-`video_id` and global latest WebView YouTube session tokens.
/// Empty arguments preserve previously captured non-empty values.
pub fn update_youtube_session(
    video_id: &str,
    visitor_data: &str,
    po_token: &str,
    cookies: &str,
) {
    let now = now_epoch_secs();
    let v_tok = normalize_opt_token(visitor_data);
    let p_tok = normalize_opt_token(po_token);
    let c_tok = normalize_opt_token(cookies);

    if v_tok.is_none() && p_tok.is_none() && c_tok.is_none() {
        return;
    }

    let clean_vid = video_id.trim();
    let mut po_token_changed = false;
    let mut visitor_changed = false;
    let mut store = session_store().write();
    if let Some(ref v) = v_tok {
        if store.latest.visitor_data.as_deref() != Some(v.as_str()) {
            visitor_changed = true;
        }
        store.latest.visitor_data = Some(v.clone());
    }
    if let Some(ref p) = p_tok {
        if store.latest.po_token.as_deref() != Some(p.as_str()) {
            po_token_changed = true;
        }
        store.latest.po_token = Some(p.clone());
        store.latest.po_token_updated_at_epoch = now;
    }
    if let Some(ref c) = c_tok {
        store.latest.cookies = Some(c.clone());
    }
    store.latest.updated_at_epoch = now;

    if is_valid_youtube_id(clean_vid) {
        evict_oldest_session_if_full(&mut store, clean_vid);
        let entry = store.by_video.entry(clean_vid.to_string()).or_default();
        if let Some(v) = v_tok {
            if entry.visitor_data.as_deref() != Some(v.as_str()) {
                visitor_changed = true;
            }
            entry.visitor_data = Some(v);
        }
        if let Some(p) = p_tok {
            if entry.po_token.as_deref() != Some(p.as_str()) {
                po_token_changed = true;
            }
            entry.po_token = Some(p);
            entry.po_token_updated_at_epoch = now;
        }
        if let Some(c) = c_tok {
            entry.cookies = Some(c);
        }
        entry.updated_at_epoch = now;
    }
    let has_visitor = store.latest.visitor_data.is_some();
    let has_pot = has_fresh_po_token_locked(&store, clean_vid, now);
    let has_cookies = store.latest.cookies.is_some();
    drop(store);

    if po_token_changed || visitor_changed {
        session_token_notify().notify_waiters();
    }
    info!(
        "Updated YouTube session tokens (vid='{}', visitor={}, pot={}, pot_new={}, cookies={})",
        clean_vid, has_visitor, has_pot, po_token_changed, has_cookies
    );
}

/// Extracts a named cookie value from a semicolon-delimited `Cookie` header.
fn extract_cookie_value<'a>(cookie_header: &'a str, target_name: &str) -> Option<&'a str> {
    for pair in cookie_header.split(';') {
        let trimmed = pair.trim();
        if let Some((name, value)) = trimmed.split_once('=') {
            if name.trim() == target_name {
                let v = value.trim();
                if !v.is_empty() {
                    return Some(v);
                }
            }
        }
    }
    None
}

/// Computes YouTube's `Authorization: SAPISIDHASH <ts>_<sha1>` header from `SAPISID`
/// (falling back to `__Secure-3PAPISID` / `__Secure-1PAPISID`).
/// Returns `None` when no SAPISID cookie is present so `MWEB` runs cleanly cookieless.
fn compute_sapisidhash_header(cookie_header: &str, origin: &str) -> Option<String> {
    let sapisid = extract_cookie_value(cookie_header, "SAPISID")
        .or_else(|| extract_cookie_value(cookie_header, "__Secure-3PAPISID"))
        .or_else(|| extract_cookie_value(cookie_header, "__Secure-1PAPISID"))?;
    let ts = now_epoch_secs();
    let mut hasher = Sha1::new();
    hasher.update(format!("{ts} {sapisid} {origin}").as_bytes());
    let digest = hex::encode(hasher.finalize());
    Some(format!("SAPISIDHASH {ts}_{digest}"))
}

/// Captures EITHER a synthetic `pot://token/<raw_po_token>` signal OR a live verified
/// `googlevideo.com/videoplayback` URL directly from Chromium playback.
pub fn ingest_live_youtube_stream(
    video_id: &str,
    stream_url: &str,
    user_agent: &str,
) -> LiveStreamIngestOutcome {
    let clean_vid = video_id.trim();
    let raw_url = stream_url.trim();
    if !is_valid_youtube_id(clean_vid) {
        return LiveStreamIngestOutcome::default();
    }

    if let Some(raw_pot) = extract_pot_token_signal(raw_url) {
        let now = now_epoch_secs();
        let pot_len = raw_pot.len();
        let mut store = session_store().write();
        evict_oldest_session_if_full(&mut store, clean_vid);
        let prev_pot = store
            .by_video
            .get(clean_vid)
            .and_then(|e| e.po_token.clone());
        let captured_new_pot = prev_pot.as_deref() != Some(raw_pot.as_str());
        store.latest.po_token = Some(raw_pot.clone());
        store.latest.po_token_updated_at_epoch = now;
        store.latest.updated_at_epoch = now;

        let entry = store.by_video.entry(clean_vid.to_string()).or_default();
        entry.po_token = Some(raw_pot);
        entry.po_token_updated_at_epoch = now;
        entry.updated_at_epoch = now;
        drop(store);

        session_token_notify().notify_waiters();
        if captured_new_pot {
            info!(
                "Captured live WebView poToken (vid='{}', pot_len={}, source='pot_signal')",
                clean_vid, pot_len
            );
        }
        return LiveStreamIngestOutcome {
            itag: None,
            captured_new_pot,
            po_token_len: pot_len,
            cached_stream: false,
        };
    }

    if !is_googlevideo_url(raw_url) {
        return LiveStreamIngestOutcome::default();
    }
    if is_sabr_or_youtube_hls_url(raw_url, DownloadProtocol::YouTube) {
        return LiveStreamIngestOutcome::default();
    }
    let Ok(parsed) = Url::parse(raw_url) else {
        return LiveStreamIngestOutcome::default();
    };
    if !parsed.path().contains("/videoplayback") {
        return LiveStreamIngestOutcome::default();
    }

    let mut itag: Option<u32> = None;
    let mut pot: Option<String> = None;
    let mut clen: u64 = 0;
    let mut mime = String::new();
    let mut expire_epoch: u64 = 0;

    for (k, v) in parsed.query_pairs() {
        let key = k.as_ref();
        if key.eq_ignore_ascii_case("itag") {
            itag = v.trim().parse::<u32>().ok();
        } else if key.eq_ignore_ascii_case("pot") {
            let trimmed = v.trim();
            if !trimmed.is_empty() {
                pot = Some(trimmed.to_string());
            }
        } else if key.eq_ignore_ascii_case("clen") {
            if let Ok(n) = v.trim().parse::<u64>() {
                if n > 0 {
                    clen = n;
                }
            }
        } else if key.eq_ignore_ascii_case("mime") {
            let trimmed = v.trim();
            if !trimmed.is_empty() {
                mime = trimmed.to_string();
            }
        } else if key.eq_ignore_ascii_case("expire") {
            if let Ok(ts) = v.trim().parse::<u64>() {
                if ts > 0 {
                    expire_epoch = ts;
                }
            }
        }
    }

    if itag.is_none() && pot.is_none() {
        return LiveStreamIngestOutcome::default();
    }

    let now = now_epoch_secs();
    let effective_expire = if expire_epoch > now {
        expire_epoch
    } else {
        now.saturating_add(INNERTUBE_DEFAULT_TTL_SECS)
    };
    if effective_expire <= now.saturating_add(LIVE_STREAM_EXPIRE_SAFETY_MARGIN_SECS) {
        return LiveStreamIngestOutcome::default();
    }

    let clean_url = strip_gvs_transient_params(raw_url);
    if clean_url.is_empty() {
        return LiveStreamIngestOutcome::default();
    }
    let effective_ua = {
        let ua = user_agent.trim();
        if ua.is_empty() {
            DEFAULT_LIVE_STREAM_UA.to_string()
        } else {
            ua.to_string()
        }
    };

    let mut outcome = LiveStreamIngestOutcome {
        itag,
        captured_new_pot: false,
        po_token_len: pot.as_ref().map_or(0, String::len),
        cached_stream: false,
    };

    let mut store = session_store().write();
    evict_oldest_session_if_full(&mut store, clean_vid);
    let prev_pot = store
        .by_video
        .get(clean_vid)
        .and_then(|e| e.po_token.clone());

    if let Some(ref p) = pot {
        outcome.captured_new_pot = prev_pot.as_deref() != Some(p.as_str());
        store.latest.po_token = Some(p.clone());
        store.latest.po_token_updated_at_epoch = now;
        store.latest.updated_at_epoch = now;
    }

    let entry = store.by_video.entry(clean_vid.to_string()).or_default();
    if let Some(p) = pot {
        entry.po_token = Some(p);
        entry.po_token_updated_at_epoch = now;
    }
    entry.updated_at_epoch = now;

    if let Some(itag_val) = itag {
        entry.direct_playback_urls.insert(
            itag_val,
            LiveYoutubeStreamEntry {
                video_id: clean_vid.to_string(),
                itag: itag_val,
                clean_url,
                user_agent: effective_ua,
                mime_type: mime,
                content_length_bytes: clen,
                expire_epoch_secs: effective_expire,
                captured_at_epoch: now,
            },
        );
        outcome.cached_stream = true;
    }
    drop(store);

    if outcome.po_token_len > 0 || outcome.cached_stream {
        session_token_notify().notify_waiters();
    }
    if outcome.captured_new_pot {
        info!(
            "Captured live WebView poToken (vid='{}', pot_len={}, source='videoplayback')",
            clean_vid, outcome.po_token_len
        );
    }
    if outcome.cached_stream {
        if let Some(itag_val) = outcome.itag {
            info!(
                "Cached live WebView GVS stream (vid='{}', itag={}, clen={}, pot={})",
                clean_vid,
                itag_val,
                clen,
                outcome.po_token_len > 0
            );
        }
    }
    outcome
}

/// Records a direct playback URL + User-Agent captured from the playing WebView for `itag`.
pub fn record_webview_playback_url(video_id: &str, itag: u32, url: &str, user_agent: &str) {
    let clean_vid = video_id.trim();
    let clean_url = strip_gvs_transient_params(url);
    if !is_valid_youtube_id(clean_vid) || clean_url.is_empty() {
        return;
    }
    let now = now_epoch_secs();
    let expire_epoch = extract_url_expire_epoch(&clean_url)
        .unwrap_or_else(|| now.saturating_add(INNERTUBE_DEFAULT_TTL_SECS));
    let mut store = session_store().write();
    evict_oldest_session_if_full(&mut store, clean_vid);
    let entry = store.by_video.entry(clean_vid.to_string()).or_default();
    let ua = user_agent.trim();
    entry.direct_playback_urls.insert(
        itag,
        LiveYoutubeStreamEntry {
            video_id: clean_vid.to_string(),
            itag,
            clean_url,
            user_agent: if ua.is_empty() {
                DEFAULT_LIVE_STREAM_UA.to_string()
            } else {
                ua.to_string()
            },
            mime_type: String::new(),
            content_length_bytes: 0,
            expire_epoch_secs: expire_epoch,
            captured_at_epoch: now,
        },
    );
    entry.updated_at_epoch = now;
    drop(store);
    session_token_notify().notify_waiters();
}

/// Looks up a fresh verified live WebView GVS stream by `(video_id, itag)`.
pub fn lookup_live_youtube_stream(
    video_id: &str,
    itag: Option<u32>,
    is_audio: bool,
) -> Option<LiveYoutubeStreamEntry> {
    let clean_vid = video_id.trim();
    if !is_valid_youtube_id(clean_vid) {
        return None;
    }
    let now = now_epoch_secs();
    let store = session_store().read();
    let entry = store.by_video.get(clean_vid)?;
    let is_fresh = |item: &LiveYoutubeStreamEntry| -> bool {
        item.expire_epoch_secs > now.saturating_add(LIVE_STREAM_EXPIRE_SAFETY_MARGIN_SECS)
    };

    if let Some(target_itag) = itag {
        if let Some(exact) = entry.direct_playback_urls.get(&target_itag) {
            if is_fresh(exact) {
                return Some(exact.clone());
            }
        }
    }

    if is_audio {
        return entry
            .direct_playback_urls
            .values()
            .filter(|item| {
                is_fresh(item)
                    && (item.mime_type.to_ascii_lowercase().starts_with("audio/")
                        || is_known_audio_itag(item.itag))
            })
            .max_by_key(|item| item.content_length_bytes)
            .cloned();
    }

    None
}

/// Evicts a live WebView cached GVS stream after HTTP 403/410 so recovery never loops on it.
pub fn clear_expired_live_stream(video_id: &str, itag: Option<u32>, bad_url: &str) {
    let clean_vid = video_id.trim();
    if !is_valid_youtube_id(clean_vid) {
        return;
    }
    let bad_clean = strip_gvs_transient_params(bad_url);
    let mut store = session_store().write();
    if let Some(entry) = store.by_video.get_mut(clean_vid) {
        if let Some(target_itag) = itag {
            let matches = entry
                .direct_playback_urls
                .get(&target_itag)
                .is_some_and(|e| bad_clean.is_empty() || e.clean_url == bad_clean);
            if matches {
                entry.direct_playback_urls.remove(&target_itag);
            }
        }
        if !bad_clean.is_empty() {
            entry
                .direct_playback_urls
                .retain(|_, v| v.clean_url != bad_clean);
        }
    }
}

/// Returns the latest non-empty `po_token` for `video_id`, falling back to global latest.
pub fn get_latest_po_token(video_id: Option<&str>) -> Option<String> {
    let store = session_store().read();
    if let Some(vid) = video_id.map(str::trim).filter(|s| is_valid_youtube_id(s)) {
        if let Some(p) = store.by_video.get(vid).and_then(|e| e.po_token.clone()) {
            return Some(p);
        }
    }
    store.latest.po_token.clone()
}

/// Returns merged session tokens for `video_id`, falling back to global latest tokens per field.
pub fn get_youtube_session(video_id: &str) -> YoutubeSessionTokens {
    let store = session_store().read();
    let clean_vid = video_id.trim();
    if let Some(specific) = store.by_video.get(clean_vid) {
        YoutubeSessionTokens {
            visitor_data: specific
                .visitor_data
                .clone()
                .or_else(|| store.latest.visitor_data.clone()),
            po_token: specific
                .po_token
                .clone()
                .or_else(|| store.latest.po_token.clone()),
            cookies: specific
                .cookies
                .clone()
                .or_else(|| store.latest.cookies.clone()),
            direct_playback_urls: specific.direct_playback_urls.clone(),
            po_token_updated_at_epoch: if specific.po_token.is_some() {
                specific.po_token_updated_at_epoch
            } else {
                store.latest.po_token_updated_at_epoch
            },
            updated_at_epoch: specific.updated_at_epoch,
        }
    } else {
        YoutubeSessionTokens {
            visitor_data: store.latest.visitor_data.clone(),
            po_token: store.latest.po_token.clone(),
            cookies: store.latest.cookies.clone(),
            direct_playback_urls: HashMap::new(),
            po_token_updated_at_epoch: store.latest.po_token_updated_at_epoch,
            updated_at_epoch: store.latest.updated_at_epoch,
        }
    }
}

// ============================================================================
// InnerTube Error & Client Profile Definitions
// ============================================================================

#[derive(Debug, Clone)]
pub enum InnerTubeError {
    InvalidVideoId(String),
    Network(String),
    HttpStatus {
        client: &'static str,
        status: u16,
    },
    NonOkPlayability {
        client: &'static str,
        status: String,
        reason: Option<String>,
    },
    NoDirectFormats {
        client: &'static str,
    },
    PreflightRejected {
        client: &'static str,
        status: u16,
    },
    Parse {
        client: &'static str,
        detail: String,
    },
}

impl fmt::Display for InnerTubeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InnerTubeError::InvalidVideoId(id) => {
                write!(f, "Invalid YouTube video ID for InnerTube: '{id}'")
            }
            InnerTubeError::Network(msg) => write!(f, "InnerTube network error: {msg}"),
            InnerTubeError::HttpStatus { client, status } => {
                write!(f, "InnerTube ({client}) returned HTTP {status}")
            }
            InnerTubeError::NonOkPlayability {
                client,
                status,
                reason,
            } => {
                if let Some(r) = reason.as_deref().filter(|s| !s.trim().is_empty()) {
                    write!(f, "InnerTube ({client}) playability={status}: {r}")
                } else {
                    write!(f, "InnerTube ({client}) playability={status}")
                }
            }
            InnerTubeError::NoDirectFormats { client } => {
                write!(f, "InnerTube ({client}) returned no direct/solved formats")
            }
            InnerTubeError::PreflightRejected { client, status } => {
                write!(
                    f,
                    "InnerTube ({client}) failed dual preflight gate (HTTP {status})"
                )
            }
            InnerTubeError::Parse { client, detail } => {
                write!(f, "InnerTube ({client}) parse error: {detail}")
            }
        }
    }
}

impl std::error::Error for InnerTubeError {}

#[derive(Debug, Clone)]
pub struct InnerTubeResolved {
    pub result: MediaFetchResult,
    pub client_name: &'static str,
    pub user_agent: &'static str,
    pub direct_format_count: usize,
    pub expires_at_epoch_secs: u64,
    pub elapsed_ms: u64,
}

#[derive(Clone, Copy)]
struct InnerTubeClientProfile {
    client_name: &'static str,
    client_name_id: &'static str,
    client_version: &'static str,
    android_sdk_version: Option<u32>,
    device_make: &'static str,
    device_model: &'static str,
    os_name: &'static str,
    os_version: &'static str,
    user_agent: &'static str,
    strategy_id: i32,
    append_pot_to_url: bool,
    send_cookies: bool,
    send_pot: bool,
    send_sts: bool,
    origin: &'static str,
    referer: &'static str,
    referer_watch_page: bool,
    use_sapisidhash: bool,
}

/// Cookieless Oculus Quest 3 profile (1.61.48 / Android 12L / SDK 32) paired with WebView `visitorData`.
const ANDROID_VR_PROFILE: InnerTubeClientProfile = InnerTubeClientProfile {
    client_name: "ANDROID_VR",
    client_name_id: "28",
    client_version: "1.61.48",
    android_sdk_version: Some(32),
    device_make: "Oculus",
    device_model: "Quest 3",
    os_name: "Android",
    os_version: "12L",
    user_agent: "com.google.android.apps.youtube.vr.oculus/1.61.48 (Linux; U; Android 12L; eureka-user Build/SQ3A.220605.009.A1) gzip",
    strategy_id: -13,
    append_pot_to_url: false,
    send_cookies: false,
    send_pot: false,
    send_sts: false,
    origin: "",
    referer: "",
    referer_watch_page: false,
    use_sapisidhash: false,
};

/// Strictly cookieless TVHTML5 client with Cobalt UA, TV referer, and cached `sts` + batched `libqjs.so`.
const TVHTML5_PROFILE: InnerTubeClientProfile = InnerTubeClientProfile {
    client_name: "TVHTML5",
    client_name_id: "7",
    client_version: "7.20260301.10.00",
    android_sdk_version: None,
    device_make: "",
    device_model: "",
    os_name: "",
    os_version: "",
    user_agent: "Mozilla/5.0 (ChromiumStylePlatform) Cobalt/Version",
    strategy_id: -15,
    append_pot_to_url: false,
    send_cookies: false,
    send_pot: false,
    send_sts: true,
    origin: "https://www.youtube.com",
    referer: "https://www.youtube.com/tv",
    referer_watch_page: false,
    use_sapisidhash: false,
};

/// Primary high-success client when `pot=true`: sends `SAPISIDHASH` if SAPISID cookie exists, else cookieless.
const MWEB_PROFILE: InnerTubeClientProfile = InnerTubeClientProfile {
    client_name: "MWEB",
    client_name_id: "2",
    client_version: "2.20261201.01.00",
    android_sdk_version: None,
    device_make: "Apple",
    device_model: "iPhone",
    os_name: "iPhone",
    os_version: "18.3",
    user_agent: "Mozilla/5.0 (iPhone; CPU iPhone OS 18_3 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.3 Mobile/15E148 Safari/604.1",
    strategy_id: -10,
    append_pot_to_url: true,
    send_cookies: true,
    send_pot: true,
    send_sts: true,
    origin: "https://m.youtube.com",
    referer: "https://m.youtube.com/",
    referer_watch_page: true,
    use_sapisidhash: true,
};

const IOS_PROFILE: InnerTubeClientProfile = InnerTubeClientProfile {
    client_name: "IOS",
    client_name_id: "5",
    client_version: "20.10.4",
    android_sdk_version: None,
    device_make: "Apple",
    device_model: "iPhone16,2",
    os_name: "iPhone",
    os_version: "18.3.2.22D82",
    user_agent: "com.google.ios.youtube/20.10.4 (iPhone16,2; U; CPU iOS 18_3_2 like Mac OS X;)",
    strategy_id: -11,
    append_pot_to_url: true,
    send_cookies: true,
    send_pot: true,
    send_sts: false,
    origin: "",
    referer: "",
    referer_watch_page: false,
    use_sapisidhash: false,
};

/// Authenticated desktop `WEB` profile paired with WebView cookies + `SAPISIDHASH` + `sts`.
const WEB_PROFILE: InnerTubeClientProfile = InnerTubeClientProfile {
    client_name: "WEB",
    client_name_id: "1",
    client_version: "2.20260301.00.00",
    android_sdk_version: None,
    device_make: "",
    device_model: "",
    os_name: "",
    os_version: "",
    user_agent: DEFAULT_LIVE_STREAM_UA,
    strategy_id: -14,
    append_pot_to_url: true,
    send_cookies: true,
    send_pot: true,
    send_sts: true,
    origin: "https://www.youtube.com",
    referer: "https://www.youtube.com/",
    referer_watch_page: true,
    use_sapisidhash: true,
};

/// Profile used when deciphering WebView's live `streamingData` directly via `libqjs.so`.
const WEBVIEW_DIRECT_PROFILE: InnerTubeClientProfile = InnerTubeClientProfile {
    client_name: "WEBVIEW_DIRECT",
    client_name_id: "2",
    client_version: "2.20260301.00.00",
    android_sdk_version: None,
    device_make: "",
    device_model: "",
    os_name: "Android",
    os_version: "17",
    user_agent: DEFAULT_LIVE_STREAM_UA,
    strategy_id: -12,
    append_pot_to_url: true,
    send_cookies: true,
    send_pot: true,
    send_sts: true,
    origin: "https://m.youtube.com",
    referer: "https://m.youtube.com/",
    referer_watch_page: false,
    use_sapisidhash: false,
};

/// Client profiles raced concurrently when a fresh WebView `poToken` or `SAPISID` auth cookie is present.
const CLIENT_ORDER_WITH_POT_OR_AUTH: [&InnerTubeClientProfile; 5] = [
    &MWEB_PROFILE,
    &WEB_PROFILE,
    &ANDROID_VR_PROFILE,
    &TVHTML5_PROFILE,
    &IOS_PROFILE,
];

/// Client profiles raced concurrently when both `poToken` and `SAPISID` auth cookies are absent.
const CLIENT_ORDER_NO_POT: [&InnerTubeClientProfile; 3] = [
    &ANDROID_VR_PROFILE,
    &TVHTML5_PROFILE,
    &IOS_PROFILE,
];

fn has_sapisid_cookie(session: &YoutubeSessionTokens) -> bool {
    session.cookies.as_deref().is_some_and(|cookie| {
        extract_cookie_value(cookie, "SAPISID").is_some()
            || extract_cookie_value(cookie, "__Secure-3PAPISID").is_some()
            || extract_cookie_value(cookie, "__Secure-1PAPISID").is_some()
    })
}

// ============================================================================
// YouTube Player JS Cache (`24h` TTL) & Batched `libqjs.so` Solver
// ============================================================================

fn re_player_hash_iframe() -> Option<&'static Regex> {
    static RE: OnceLock<Option<Regex>> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r#"player\\/([0-9a-fA-F]{6,16})\\/|/s/player/([0-9a-fA-F]{6,16})/"#).ok())
        .as_ref()
}

fn re_sts() -> Option<&'static Regex> {
    static RE: OnceLock<Option<Regex>> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r#"(?:"sts"|signatureTimestamp)\s*[:=]\s*(\d{5,6})"#).ok())
        .as_ref()
}

fn re_sig_func_name() -> Option<&'static Regex> {
    static RE: OnceLock<Option<Regex>> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r#"\b[a-zA-Z0-9$]+\s*&&\s*[a-zA-Z0-9$]+\.set\(\s*[a-zA-Z0-9$]+\s*,\s*(?:encodeURIComponent\s*\(\s*)?([a-zA-Z0-9$]+)\("#,
        )
        .ok()
    })
    .as_ref()
}

fn re_sig_inline_def() -> Option<&'static Regex> {
    static RE: OnceLock<Option<Regex>> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"([a-zA-Z0-9$]+)=function\(a\)\{a=a\.split\(""\);([a-zA-Z0-9$]+)\."#).ok()
    })
    .as_ref()
}

fn re_n_func_ref() -> Option<&'static Regex> {
    static RE: OnceLock<Option<Regex>> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"\.get\("n"\)\)\s*&&\s*\([a-zA-Z0-9$]+=([a-zA-Z0-9$]+)(?:\[(\d+)\])?\("#).ok()
    })
    .as_ref()
}

fn re_helper_ref() -> Option<&'static Regex> {
    static RE: OnceLock<Option<Regex>> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r#"([a-zA-Z0-9$]+)\.[a-zA-Z0-9$]+\(a,"#).ok())
        .as_ref()
}

fn extract_sts_from_js(js: &str) -> Option<u32> {
    let re = re_sts()?;
    re.captures(js)
        .and_then(|c| c.get(1))
        .and_then(|m| m.as_str().parse::<u32>().ok())
}

fn get_cached_player_js_mem() -> Option<CachedPlayerJs> {
    let now = now_epoch_secs();
    let guard = player_js_cache().read();
    let entry = guard.as_ref()?;
    if now.saturating_sub(entry.fetched_at_epoch) < PLAYER_JS_CACHE_TTL_SECS {
        Some(entry.clone())
    } else {
        None
    }
}

fn get_cached_sts_fast() -> Option<u32> {
    if let Some(mem) = get_cached_player_js_mem() {
        return mem.sts;
    }
    let meta_path = discover_player_js_cache_dir().join("latest.meta");
    let raw = std::fs::read_to_string(meta_path).ok()?;
    let mut lines = raw.lines();
    let _hash = lines.next()?.trim();
    let sts_str = lines.next()?.trim();
    let fetched_epoch = lines.next()?.trim().parse::<u64>().ok()?;
    if now_epoch_secs().saturating_sub(fetched_epoch) >= PLAYER_JS_CACHE_TTL_SECS {
        return None;
    }
    sts_str.parse::<u32>().ok().filter(|&s| s > 0)
}

fn load_player_js_from_disk() -> Option<CachedPlayerJs> {
    let dir = discover_player_js_cache_dir();
    let meta_raw = std::fs::read_to_string(dir.join("latest.meta")).ok()?;
    let mut lines = meta_raw.lines();
    let hash = lines.next()?.trim().to_string();
    if hash.is_empty() || !hash.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
        return None;
    }
    let sts = lines.next().and_then(|s| s.trim().parse::<u32>().ok()).filter(|&s| s > 0);
    let fetched_at_epoch = lines.next()?.trim().parse::<u64>().ok()?;
    if now_epoch_secs().saturating_sub(fetched_at_epoch) >= PLAYER_JS_CACHE_TTL_SECS {
        return None;
    }
    let js_path = dir.join(format!("{hash}.js"));
    let js_source = std::fs::read_to_string(js_path).ok()?;
    if js_source.len() < 10_000 || js_source.len() > PLAYER_JS_MAX_BYTES {
        return None;
    }
    Some(CachedPlayerJs {
        hash,
        sts: sts.or_else(|| extract_sts_from_js(&js_source)),
        js_source,
        fetched_at_epoch,
    })
}

fn save_player_js_to_disk(entry: &CachedPlayerJs) {
    let dir = discover_player_js_cache_dir();
    let _ = std::fs::create_dir_all(&dir);
    let js_tmp = dir.join(format!("{}.js.tmp", entry.hash));
    let js_final = dir.join(format!("{}.js", entry.hash));
    if std::fs::write(&js_tmp, entry.js_source.as_bytes()).is_ok() {
        let _ = std::fs::rename(&js_tmp, &js_final);
    }
    let meta_content = format!(
        "{}\n{}\n{}\n",
        entry.hash,
        entry.sts.unwrap_or(0),
        entry.fetched_at_epoch
    );
    let meta_tmp = dir.join("latest.meta.tmp");
    if std::fs::write(&meta_tmp, meta_content.as_bytes()).is_ok() {
        let _ = std::fs::rename(&meta_tmp, dir.join("latest.meta"));
    }
}

async fn fetch_player_hash(client: &Client, video_id: &str) -> Option<String> {
    let re = re_player_hash_iframe()?;
    if let Ok(resp) = client
        .get(YOUTUBE_IFRAME_API_URL)
        .timeout(PLAYER_JS_FETCH_TIMEOUT)
        .header(USER_AGENT, TVHTML5_PROFILE.user_agent)
        .send()
        .await
    {
        if resp.status().is_success() {
            if let Ok(text) = resp.text().await {
                if let Some(caps) = re.captures(&text) {
                    if let Some(m) = caps.get(1).or_else(|| caps.get(2)) {
                        return Some(m.as_str().to_string());
                    }
                }
            }
        }
    }

    if is_valid_youtube_id(video_id) {
        let watch_url = format!(
            "https://www.youtube.com/watch?v={video_id}&bpctr=9999999999&has_verified=1"
        );
        if let Ok(resp) = client
            .get(&watch_url)
            .timeout(PLAYER_JS_FETCH_TIMEOUT)
            .header(USER_AGENT, MWEB_PROFILE.user_agent)
            .send()
            .await
        {
            if resp.status().is_success() {
                if let Ok(text) = resp.text().await {
                    if let Some(caps) = re.captures(&text) {
                        if let Some(m) = caps.get(1).or_else(|| caps.get(2)) {
                            return Some(m.as_str().to_string());
                        }
                    }
                }
            }
        }
    }

    None
}

/// Ensures `base.js` is cached, preferring a WebView-supplied `playerJsUrl` when provided so
/// direct WebView deciphering skips scraping `iframe_api` completely.
async fn ensure_player_js_with_hint(
    client: &Client,
    video_id: &str,
    player_js_url_hint: Option<&str>,
) -> Option<CachedPlayerJs> {
    let hint_url = player_js_url_hint.and_then(normalize_player_js_url);
    let hint_hash = hint_url
        .as_deref()
        .and_then(extract_player_js_hash_from_url);

    if let Some(mem) = get_cached_player_js_mem() {
        if hint_hash.as_deref().map_or(true, |hh| hh == mem.hash) {
            return Some(mem);
        }
    }
    let _guard = player_js_fetch_lock().lock().await;
    if let Some(mem) = get_cached_player_js_mem() {
        if hint_hash.as_deref().map_or(true, |hh| hh == mem.hash) {
            return Some(mem);
        }
    }
    if let Some(disk) = load_player_js_from_disk() {
        if hint_hash.as_deref().map_or(true, |hh| hh == disk.hash) {
            *player_js_cache().write() = Some(disk.clone());
            return Some(disk);
        }
    }

    let started = Instant::now();
    let mut player_urls: Vec<String> = Vec::with_capacity(3);
    let resolved_hash = if let Some(h) = hint_hash {
        if let Some(ref u) = hint_url {
            player_urls.push(u.clone());
        }
        player_urls.push(format!(
            "https://www.youtube.com/s/player/{h}/player_ias.vflset/en_US/base.js"
        ));
        h
    } else {
        let h = fetch_player_hash(client, video_id).await?;
        player_urls.push(format!(
            "https://www.youtube.com/s/player/{h}/player_ias.vflset/en_US/base.js"
        ));
        player_urls.push(format!(
            "https://www.youtube.com/s/player/{h}/tv-player-ias.vflset/tv-player-ias.js"
        ));
        h
    };

    for url in &player_urls {
        let Ok(resp) = client
            .get(url)
            .timeout(PLAYER_JS_FETCH_TIMEOUT)
            .header(USER_AGENT, TVHTML5_PROFILE.user_agent)
            .send()
            .await
        else {
            continue;
        };
        if !resp.status().is_success() {
            continue;
        }
        let Ok(bytes) = resp.bytes().await else {
            continue;
        };
        if bytes.len() < 10_000 || bytes.len() > PLAYER_JS_MAX_BYTES {
            continue;
        }
        let Ok(js_source) = String::from_utf8(bytes.to_vec()) else {
            continue;
        };
        let sts = extract_sts_from_js(&js_source);
        let entry = CachedPlayerJs {
            hash: resolved_hash.clone(),
            sts,
            js_source,
            fetched_at_epoch: now_epoch_secs(),
        };
        save_player_js_to_disk(&entry);
        *player_js_cache().write() = Some(entry.clone());
        info!(
            "Cached YouTube player JS (hash={}, sts={:?}, bytes={}, from_hint={}) in {}ms",
            entry.hash,
            entry.sts,
            entry.js_source.len(),
            hint_url.is_some(),
            started.elapsed().as_millis()
        );
        return Some(entry);
    }

    None
}

/// Scans forward from an opening `{` or `[` to its matching closing delimiter while skipping
/// string literals, escape sequences, and single/multi-line comments safely.
fn find_matching_delimiter(src: &str, open_idx: usize, open_ch: u8, close_ch: u8) -> Option<usize> {
    let bytes = src.as_bytes();
    if open_idx >= bytes.len() || bytes[open_idx] != open_ch {
        return None;
    }
    let mut depth: usize = 0;
    let mut i = open_idx;
    let mut in_single = false;
    let mut in_double = false;
    let mut in_backtick = false;
    let mut in_line_comment = false;
    let mut in_block_comment = false;
    let mut escaped = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
            continue;
        }
        if in_block_comment {
            if b == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                in_block_comment = false;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if in_single || in_double || in_backtick {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if (in_single && b == b'\'')
                || (in_double && b == b'"')
                || (in_backtick && b == b'`')
            {
                in_single = false;
                in_double = false;
                in_backtick = false;
            }
            i += 1;
            continue;
        }

        if b == b'/' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'/' {
                in_line_comment = true;
                i += 2;
                continue;
            }
            if bytes[i + 1] == b'*' {
                in_block_comment = true;
                i += 2;
                continue;
            }
        }
        if b == b'\'' {
            in_single = true;
        } else if b == b'"' {
            in_double = true;
        } else if b == b'`' {
            in_backtick = true;
        } else if b == open_ch {
            depth += 1;
        } else if b == close_ch {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn extract_js_function_by_name(js: &str, name: &str) -> Option<String> {
    if name.is_empty() {
        return None;
    }
    let patterns = [
        format!("{name}=function("),
        format!("var {name}=function("),
        format!("function {name}("),
    ];
    for pat in &patterns {
        let mut search_from = 0;
        while let Some(rel) = js[search_from..].find(pat.as_str()) {
            let start = search_from + rel;
            let body_search = start + pat.len();
            let Some(rel_brace) = js[body_search..].find('{') else {
                break;
            };
            let brace_idx = body_search + rel_brace;
            if let Some(end_brace) = find_matching_delimiter(js, brace_idx, b'{', b'}') {
                if end_brace > brace_idx && end_brace - start <= 180_000 {
                    let snippet = &js[start..=end_brace];
                    return Some(if snippet.starts_with("function ") {
                        snippet.to_string()
                    } else if snippet.starts_with("var ") {
                        format!("{snippet};")
                    } else {
                        format!("var {snippet};")
                    });
                }
            }
            search_from = body_search;
        }
    }
    None
}

fn extract_js_object_by_name(js: &str, name: &str) -> Option<String> {
    if name.is_empty() {
        return None;
    }
    let pat = format!("var {name}={{");
    if let Some(start) = js.find(&pat) {
        let brace_idx = start + pat.len() - 1;
        if let Some(end_brace) = find_matching_delimiter(js, brace_idx, b'{', b'}') {
            if end_brace - start <= 32_768 {
                return Some(format!("{};", &js[start..=end_brace]));
            }
        }
    }
    None
}

fn extract_sig_solver_js(js: &str) -> Option<String> {
    let mut func_name = re_sig_func_name()
        .and_then(|re| re.captures(js))
        .and_then(|c| c.get(1))
        .map(|m| m.as_str().to_string());

    let mut helper_name: Option<String> = None;
    if func_name.is_none() {
        if let Some(caps) = re_sig_inline_def().and_then(|re| re.captures(js)) {
            func_name = caps.get(1).map(|m| m.as_str().to_string());
            helper_name = caps.get(2).map(|m| m.as_str().to_string());
        }
    }

    let fn_name = func_name?;
    let fn_def = extract_js_function_by_name(js, &fn_name)?;
    if !fn_def.contains("split(\"\")") || !fn_def.contains("join(\"\")") {
        return None;
    }
    let helper = helper_name.or_else(|| {
        re_helper_ref()
            .and_then(|re| re.captures(&fn_def))
            .and_then(|c| c.get(1))
            .map(|m| m.as_str().to_string())
    })?;
    let helper_def = extract_js_object_by_name(js, &helper)?;
    Some(format!("{helper_def}\n{fn_def}\nvar __ofa_sig = {fn_name};\n"))
}

fn extract_n_solver_js(js: &str) -> Option<String> {
    let caps = re_n_func_ref().and_then(|re| re.captures(js))?;
    let arr_or_fn = caps.get(1)?.as_str();
    let idx_opt = caps.get(2).and_then(|m| m.as_str().parse::<usize>().ok());

    let real_fn_name = if let Some(idx) = idx_opt {
        let pat = format!("var {arr_or_fn}=[");
        let start = js.find(&pat)?;
        let bracket = start + pat.len() - 1;
        let end_bracket = find_matching_delimiter(js, bracket, b'[', b']')?;
        let inner = &js[bracket + 1..end_bracket];
        inner
            .split(',')
            .nth(idx)
            .map(str::trim)
            .filter(|s| !s.is_empty())?
            .to_string()
    } else {
        arr_or_fn.to_string()
    };

    let fn_def = extract_js_function_by_name(js, &real_fn_name)?;
    Some(format!("{fn_def}\nvar __ofa_n = {real_fn_name};\n"))
}

/// Runs ONE single batched QuickJS (`libqjs.so`) invocation to decrypt all uncached `signatureCipher`
/// values and transform all uncached `n=` challenge values for a video in ~80–250ms.
async fn solve_ciphers_with_qjs_batched(
    player_js: &CachedPlayerJs,
    sig_inputs: &[String],
    n_inputs: &[String],
) -> Option<(HashMap<String, String>, HashMap<String, String>)> {
    if sig_inputs.is_empty() && n_inputs.is_empty() {
        return Some((HashMap::new(), HashMap::new()));
    }
    let qjs_path = discover_qjs_binary()?;

    let mut script_parts: Vec<String> = Vec::with_capacity(4);
    script_parts.push("\"use strict\";".to_string());

    if !sig_inputs.is_empty() {
        if let Some(sig_js) = extract_sig_solver_js(&player_js.js_source) {
            script_parts.push(sig_js);
        }
    }
    if !n_inputs.is_empty() {
        if let Some(n_js) = extract_n_solver_js(&player_js.js_source) {
            script_parts.push(n_js);
        }
    }
    if script_parts.len() == 1 {
        return None;
    }

    let sig_json = serde_json::to_string(sig_inputs).ok()?;
    let n_json = serde_json::to_string(n_inputs).ok()?;
    script_parts.push(format!(
        "(function(){{\
var si={sig_json};\
var ni={n_json};\
var s={{}};\
var n={{}};\
if(typeof __ofa_sig==='function'){{for(var i=0;i<si.length;i++){{try{{s[si[i]]=String(__ofa_sig(si[i]));}}catch(e){{}}}}}}\
if(typeof __ofa_n==='function'){{for(var j=0;j<ni.length;j++){{try{{n[ni[j]]=String(__ofa_n(ni[j]));}}catch(e){{}}}}}}\
var out=JSON.stringify({{sigs:s,ns:n}});\
if(typeof print==='function'){{print(out);}}else if(typeof std!=='undefined'&&std.out){{std.out.puts(out+'\\n');}}\
}})();"
    ));

    let full_script = script_parts.join("\n");
    let cache_dir = discover_player_js_cache_dir();
    let script_path = cache_dir.join(format!(
        "solve_{}_{}.js",
        std::process::id(),
        next_script_seq()
    ));
    if std::fs::write(&script_path, full_script.as_bytes()).is_err() {
        return None;
    }
    let _tmp_guard = TempScriptGuard {
        path: script_path.clone(),
    };

    let started = Instant::now();
    let output_res = tokio::time::timeout(
        QJS_EXEC_TIMEOUT,
        Command::new(&qjs_path)
            .arg(&script_path)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .output(),
    )
    .await;

    let output = match output_res {
        Ok(Ok(o)) if o.status.success() => o,
        Ok(Ok(o)) => {
            warn!(
                "libqjs.so exited status={:?} in {}ms: {}",
                o.status.code(),
                started.elapsed().as_millis(),
                String::from_utf8_lossy(&o.stderr).trim()
            );
            return None;
        }
        Ok(Err(err)) => {
            warn!("Failed spawning libqjs.so at {:?}: {}", qjs_path, err);
            return None;
        }
        Err(_) => {
            warn!(
                "libqjs.so cipher batch timed out after {}ms",
                QJS_EXEC_TIMEOUT.as_millis()
            );
            return None;
        }
    };

    let stdout_str = String::from_utf8_lossy(&output.stdout);
    let json_line = stdout_str
        .lines()
        .rev()
        .find(|l| l.trim_start().starts_with('{'))?;
    let parsed: Value = serde_json::from_str(json_line).ok()?;

    let mut sigs_out = HashMap::new();
    if let Some(obj) = parsed.get("sigs").and_then(|v| v.as_object()) {
        for (k, v) in obj {
            if let Some(s) = v.as_str().filter(|s| !s.is_empty()) {
                sigs_out.insert(k.clone(), s.to_string());
            }
        }
    }
    let mut ns_out = HashMap::new();
    if let Some(obj) = parsed.get("ns").and_then(|v| v.as_object()) {
        for (k, v) in obj {
            if let Some(s) = v.as_str().filter(|s| !s.is_empty()) {
                ns_out.insert(k.clone(), s.to_string());
            }
        }
    }

    info!(
        "libqjs.so solved batch (sigs={}/{}, ns={}/{}) in {}ms (player={})",
        sigs_out.len(),
        sig_inputs.len(),
        ns_out.len(),
        n_inputs.len(),
        started.elapsed().as_millis(),
        player_js.hash
    );

    Some((sigs_out, ns_out))
}

// ============================================================================
// InnerTube Request / Response Helpers
// ============================================================================

/// Extracts the `expire=<unix_epoch_secs>` query parameter from a `googlevideo.com` URL.
pub fn extract_url_expire_epoch(url: &str) -> Option<u64> {
    let parsed = Url::parse(url).ok()?;
    for (k, v) in parsed.query_pairs() {
        if k.eq_ignore_ascii_case("expire") {
            if let Ok(ts) = v.trim().parse::<u64>() {
                if ts > 0 {
                    return Some(ts);
                }
            }
        }
    }
    None
}

/// Computes a safe cache expiration epoch from the earliest stream `expire=` parameter
/// minus a 120-second safety margin, defaulting to 30 minutes from now when absent.
fn compute_cache_expiry_epoch(raw_formats: &[RawYtDlpFormat]) -> u64 {
    let now = now_epoch_secs();
    let max_ttl_cap = now.saturating_add(INNERTUBE_DEFAULT_TTL_SECS);
    let min_expire = raw_formats
        .iter()
        .filter_map(|f| extract_url_expire_epoch(&f.url))
        .min();
    match min_expire {
        Some(exp) if exp > now.saturating_add(INNERTUBE_EXPIRE_SAFETY_MARGIN_SECS) => {
            exp.saturating_sub(INNERTUBE_EXPIRE_SAFETY_MARGIN_SECS)
                .min(max_ttl_cap)
        }
        Some(exp) if exp > now => now.saturating_add(30).min(exp),
        _ => max_ttl_cap,
    }
}

fn build_request_body(
    video_id: &str,
    profile: &InnerTubeClientProfile,
    session: &YoutubeSessionTokens,
    sts: Option<u32>,
) -> Value {
    let mut client_obj = json!({
        "clientName": profile.client_name,
        "clientVersion": profile.client_version,
        "hl": "en",
        "gl": "US"
    });
    if let Some(map) = client_obj.as_object_mut() {
        if !profile.os_name.is_empty() {
            map.insert("osName".to_string(), json!(profile.os_name));
        }
        if !profile.os_version.is_empty() {
            map.insert("osVersion".to_string(), json!(profile.os_version));
        }
        if !profile.device_make.is_empty() {
            map.insert("deviceMake".to_string(), json!(profile.device_make));
        }
        if !profile.device_model.is_empty() {
            map.insert("deviceModel".to_string(), json!(profile.device_model));
        }
        if let Some(sdk) = profile.android_sdk_version {
            map.insert("androidSdkVersion".to_string(), json!(sdk));
        }
        if let Some(ref visitor) = session.visitor_data {
            map.insert("visitorData".to_string(), json!(visitor));
        }
    }

    let context_obj = json!({
        "client": client_obj
    });

    let mut body = json!({
        "videoId": video_id,
        "contentCheckOk": true,
        "racyCheckOk": true,
        "context": context_obj
    });
    if profile.send_sts {
        if let (Some(sts_val), Some(root_map)) = (sts, body.as_object_mut()) {
            root_map.insert(
                "playbackContext".to_string(),
                json!({
                    "contentPlaybackContext": {
                        "html5Preference": "HTML5_PREF_WANTS",
                        "signatureTimestamp": sts_val
                    }
                }),
            );
        }
    }
    if profile.send_pot {
        if let (Some(ref pot), Some(root_map)) = (session.po_token.as_ref(), body.as_object_mut()) {
            root_map.insert(
                "serviceIntegrityDimensions".to_string(),
                json!({ "poToken": pot }),
            );
        }
    }
    body
}

fn is_valid_visitor_data(raw: &str) -> bool {
    let len = raw.len();
    (16..=512).contains(&len)
        && raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'%' | b'='))
}

fn find_visitor_data_in_json(val: &Value, depth: u8) -> Option<String> {
    if depth > 8 {
        return None;
    }
    match val {
        Value::String(s) => {
            let trimmed = s.trim();
            if trimmed.starts_with("Cg") && trimmed.len() >= 20 && is_valid_visitor_data(trimmed) {
                Some(trimmed.to_string())
            } else {
                None
            }
        }
        Value::Array(items) => {
            for item in items {
                if let Some(found) = find_visitor_data_in_json(item, depth.saturating_add(1)) {
                    return Some(found);
                }
            }
            None
        }
        Value::Object(map) => {
            for (k, v) in map {
                if k.eq_ignore_ascii_case("visitorData") {
                    if let Some(s) = v.as_str().map(str::trim).filter(|s| is_valid_visitor_data(s))
                    {
                        return Some(s.to_string());
                    }
                }
            }
            for v in map.values() {
                if let Some(found) = find_visitor_data_in_json(v, depth.saturating_add(1)) {
                    return Some(found);
                }
            }
            None
        }
        _ => None,
    }
}

/// Fetches a fresh `X-Goog-Visitor-Id` once from YouTube's `sw.js_data` endpoint when neither
/// WebView's live `visitorData` nor the 30-minute in-memory cache is populated.
async fn fetch_visitor_data_from_sw_js_data(client: &Client) -> Option<String> {
    let started = Instant::now();
    let resp = match client
        .get(YOUTUBE_SW_JS_DATA_URL)
        .timeout(VISITOR_ID_FETCH_TIMEOUT)
        .header(ACCEPT, "application/json,text/plain,*/*")
        .header(USER_AGENT, DEFAULT_LIVE_STREAM_UA)
        .header(REFERER, "https://www.youtube.com/")
        .send()
        .await
    {
        Ok(r) if r.status().is_success() => r,
        Ok(r) => {
            warn!(
                "Rust InnerTube sw.js_data visitorData fetch returned HTTP {} in {}ms",
                r.status().as_u16(),
                started.elapsed().as_millis()
            );
            return None;
        }
        Err(err) => {
            warn!(
                "Rust InnerTube sw.js_data visitorData fetch failed in {}ms: {}",
                started.elapsed().as_millis(),
                err
            );
            return None;
        }
    };

    let raw_body = match resp.text().await {
        Ok(text) => text,
        Err(err) => {
            warn!(
                "Rust InnerTube sw.js_data read failed in {}ms: {}",
                started.elapsed().as_millis(),
                err
            );
            return None;
        }
    };

    let trimmed = raw_body.trim_start();
    let json_slice = trimmed
        .strip_prefix(")]}'")
        .map(str::trim_start)
        .unwrap_or(trimmed);
    let json_val: Value = match serde_json::from_str(json_slice) {
        Ok(v) => v,
        Err(err) => {
            warn!(
                "Rust InnerTube sw.js_data JSON parse failed in {}ms: {}",
                started.elapsed().as_millis(),
                err
            );
            return None;
        }
    };

    let standard_vd = json_val
        .get(0)
        .and_then(|v| v.get(2))
        .and_then(|v| v.get(0))
        .and_then(|v| v.get(0))
        .and_then(|v| v.get(13))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|s| is_valid_visitor_data(s))
        .map(str::to_string);

    let fresh_vd = standard_vd.or_else(|| find_visitor_data_in_json(&json_val, 0));
    if let Some(ref vd) = fresh_vd {
        info!(
            "Rust InnerTube fetched visitorData from sw.js_data (len={}) in {}ms (cached 30m)",
            vd.len(),
            started.elapsed().as_millis()
        );
    } else {
        warn!(
            "Rust InnerTube sw.js_data did not contain a valid VISITOR_DATA token ({}ms)",
            started.elapsed().as_millis()
        );
    }
    fresh_vd
}

/// Ensures `session.visitor_data` is populated using WebView's live token, the 30-minute
/// in-memory cache, or a single fallback GET to `https://www.youtube.com/sw.js_data`.
async fn ensure_visitor_data(client: &Client, session: &mut YoutubeSessionTokens) {
    let has_session_vd = session
        .visitor_data
        .as_deref()
        .is_some_and(|s| !s.trim().is_empty());
    if has_session_vd {
        return;
    }

    let now = now_epoch_secs();
    {
        let cache = visitor_data_cache().read();
        if let Some((ref cached_vd, expires_at)) = *cache {
            if now < expires_at && !cached_vd.trim().is_empty() {
                session.visitor_data = Some(cached_vd.clone());
                return;
            }
        }
    }

    if let Some(vd) = fetch_visitor_data_from_sw_js_data(client).await {
        let expires_at = now_epoch_secs().saturating_add(VISITOR_DATA_CACHE_TTL_SECS);
        *visitor_data_cache().write() = Some((vd.clone(), expires_at));
        {
            let mut store = session_store().write();
            if store
                .latest
                .visitor_data
                .as_deref()
                .map_or(true, |s| s.trim().is_empty())
            {
                store.latest.visitor_data = Some(vd.clone());
                store.latest.updated_at_epoch = now_epoch_secs();
            }
        }
        session.visitor_data = Some(vd);
    }
}

/// Resolves `visitorData` for `TVHTML5` by reusing WebView's live `visitorData` immediately
/// (avoiding wasted `/youtubei/v1/visitor_id` HTTP 400 calls), falling back to the 30-minute
/// cache or a single `sw.js_data` GET only when no cached token exists yet.
async fn ensure_tv_visitor_data(client: &Client, fallback_vd: Option<&str>) -> Option<String> {
    if let Some(live_vd) = fallback_vd
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
    {
        return Some(live_vd);
    }
    let now = now_epoch_secs();
    {
        let cache = tv_visitor_data_cache().read();
        if let Some((ref cached_vd, expires_at)) = *cache {
            if now < expires_at && !cached_vd.trim().is_empty() {
                return Some(cached_vd.clone());
            }
        }
    }
    {
        let cache = visitor_data_cache().read();
        if let Some((ref cached_vd, expires_at)) = *cache {
            if now < expires_at && !cached_vd.trim().is_empty() {
                return Some(cached_vd.clone());
            }
        }
    }

    let fresh_vd = fetch_visitor_data_from_sw_js_data(client).await?;
    let expires_at = now_epoch_secs().saturating_add(VISITOR_DATA_CACHE_TTL_SECS);
    *tv_visitor_data_cache().write() = Some((fresh_vd.clone(), expires_at));
    *visitor_data_cache().write() = Some((fresh_vd.clone(), expires_at));
    Some(fresh_vd)
}

fn build_preflight_url(clean_url: &str, start: u64, end: u64) -> String {
    let sep = if clean_url.contains('?') { '&' } else { '?' };
    format!("{clean_url}{sep}range={start}-{end}&rn=3&rbuf=0")
}

fn compute_video_mid_probe_range(total_bytes: u64) -> (u64, u64) {
    if total_bytes <= 128 {
        return (0, total_bytes.saturating_sub(1));
    }
    let max_start = total_bytes.saturating_sub(128);
    let start = if total_bytes > PREFLIGHT_VIDEO_MID_THRESHOLD {
        (total_bytes / 2)
            .max(PREFLIGHT_VIDEO_MIN_OFFSET)
            .min(max_start)
    } else {
        (total_bytes / 2).min(max_start)
    };
    let end = start.saturating_add(127).min(total_bytes.saturating_sub(1));
    (start, end)
}

fn compute_audio_probe_range(total_bytes: u64) -> (u64, u64) {
    if total_bytes <= 128 {
        return (0, total_bytes.saturating_sub(1));
    }
    let max_start = total_bytes.saturating_sub(128);
    let start = if total_bytes > 2 * 1024 * 1024 {
        PREFLIGHT_AUDIO_OFFSET.min(max_start)
    } else {
        (total_bytes / 2).min(max_start)
    };
    let end = start.saturating_add(127).min(total_bytes.saturating_sub(1));
    (start, end)
}

async fn send_single_preflight_probe(
    client: &Client,
    sample: &RawYtDlpFormat,
    profile: &InnerTubeClientProfile,
    session: &YoutubeSessionTokens,
    range_start: u64,
    range_end: u64,
) -> Result<(u64, u64, u16), (u64, u64, u16)> {
    let probe_url = build_preflight_url(&sample.url, range_start, range_end);
    let mut req = client
        .get(&probe_url)
        .timeout(PREFLIGHT_TIMEOUT)
        .header(ACCEPT, "*/*")
        .header(ACCEPT_ENCODING, "identity");

    let mut has_ua = false;
    let mut has_origin = false;
    let mut has_referer = false;
    let mut has_cookie = false;
    for (k, v) in &sample.http_headers {
        let kl = k.trim().to_ascii_lowercase();
        let vt = v.trim();
        if kl.is_empty() || vt.is_empty() || kl == "range" || kl == "accept" || kl == "accept-encoding" {
            continue;
        }
        match kl.as_str() {
            "user-agent" => {
                has_ua = true;
                req = req.header(USER_AGENT, vt);
            }
            "origin" => {
                has_origin = true;
                req = req.header(ORIGIN, vt);
            }
            "referer" => {
                has_referer = true;
                req = req.header(REFERER, vt);
            }
            "cookie" => {
                has_cookie = true;
                req = req.header(COOKIE, vt);
            }
            _ => {}
        }
    }
    if !has_ua {
        req = req.header(USER_AGENT, profile.user_agent);
    }
    if !has_origin && !profile.origin.is_empty() {
        req = req.header(ORIGIN, profile.origin);
    }
    if !has_referer && !profile.referer.is_empty() {
        req = req.header(REFERER, profile.referer);
    }
    if !has_cookie && profile.send_cookies {
        if let Some(ref cookie) = session.cookies {
            let attach_cookie = if profile.use_sapisidhash {
                compute_sapisidhash_header(cookie.as_str(), profile.origin).is_some()
            } else {
                true
            };
            if attach_cookie {
                req = req.header(COOKIE, cookie.as_str());
            }
        }
    }

    match req.send().await {
        Ok(mut resp) => {
            let status = resp.status();
            let code = status.as_u16();
            let is_ok_status = status == StatusCode::OK || status == StatusCode::PARTIAL_CONTENT;
            let has_body_byte = if is_ok_status {
                matches!(resp.chunk().await, Ok(Some(chunk)) if !chunk.is_empty())
            } else {
                false
            };
            drop(resp);
            if is_ok_status && has_body_byte {
                Ok((range_start, range_end, code))
            } else {
                Err((range_start, range_end, code))
            }
        }
        Err(_) => Err((range_start, range_end, 0)),
    }
}

/// Hardened dual preflight gate:
/// 1) Probes VIDEO at mid-file (`clen / 2`, clamped `>= 4 MiB` when `clen > 8 MiB`) to catch
///    YouTube's `IOS` 4–7 MiB `pot`-less HTTP 403 cutoff BEFORE accepting the client.
/// 2) Probes best AUDIO (`itag=140`/`251`, fallback largest audio) at `1 MiB` (or `clen / 2`)
///    in parallel via `tokio::join!`.
/// 3) Uses the exact same `User-Agent` and headers that `segment_engine.rs` will send.
async fn verify_dual_preflight(
    client: &Client,
    profile: &InnerTubeClientProfile,
    raw_formats: &[RawYtDlpFormat],
    session: &YoutubeSessionTokens,
) -> Result<(), InnerTubeError> {
    let video_sample = raw_formats
        .iter()
        .filter(|f| f.has_video && !f.has_audio)
        .max_by_key(|f| f.total_bytes)
        .or_else(|| {
            raw_formats
                .iter()
                .filter(|f| f.has_video)
                .max_by_key(|f| f.total_bytes)
        });
    let audio_sample = raw_formats
        .iter()
        .filter(|f| f.has_audio && !f.has_video)
        .max_by_key(|f| {
            let pref: u8 = match f.itag {
                Some(140) => 2,
                Some(251) => 1,
                _ => 0,
            };
            (pref, f.total_bytes)
        });

    if video_sample.is_none() && audio_sample.is_none() {
        return Err(InnerTubeError::NoDirectFormats {
            client: profile.client_name,
        });
    }

    let started = Instant::now();
    let pot_used = profile.send_pot && session.po_token.is_some();

    let (video_res, audio_res) = tokio::join!(
        async {
            if let Some(vs) = video_sample {
                let (s, e) = compute_video_mid_probe_range(vs.total_bytes);
                Some(send_single_preflight_probe(client, vs, profile, session, s, e).await)
            } else {
                None
            }
        },
        async {
            if let Some(aus) = audio_sample {
                let (s, e) = compute_audio_probe_range(aus.total_bytes);
                Some(send_single_preflight_probe(client, aus, profile, session, s, e).await)
            } else {
                None
            }
        },
    );

    let video_ok = video_res.as_ref().map_or(true, Result::is_ok);
    let audio_ok = audio_res.as_ref().map_or(true, Result::is_ok);
    let ios_no_pot_missing_pair = profile.client_name == "IOS"
        && !pot_used
        && (video_res.is_none() || audio_res.is_none());

    if video_ok && audio_ok && !ios_no_pot_missing_pair {
        if profile.client_name == WEBVIEW_DIRECT_PROFILE.client_name {
            info!(
                "Rust WebView-Direct (libqjs) PASSED dual preflight gate in {}ms (formats={}, pot={})",
                started.elapsed().as_millis(),
                raw_formats.len(),
                pot_used
            );
        } else {
            info!(
                "Rust InnerTube ({}) PASSED dual preflight gate in {}ms (formats={}, video={:?}, audio={:?}, pot={})",
                profile.client_name,
                started.elapsed().as_millis(),
                raw_formats.len(),
                video_res,
                audio_res,
                pot_used
            );
        }
        Ok(())
    } else {
        let reject_status = match (&video_res, &audio_res) {
            (Some(Err((_, _, code))), _) => *code,
            (_, Some(Err((_, _, code)))) => *code,
            _ => 403,
        };
        if profile.client_name == WEBVIEW_DIRECT_PROFILE.client_name {
            warn!(
                "Rust WebView-Direct (libqjs) REJECTED dual preflight gate in {}ms (formats={}, pot={}, video={:?}, audio={:?})",
                started.elapsed().as_millis(),
                raw_formats.len(),
                pot_used,
                video_res,
                audio_res
            );
        } else {
            warn!(
                "Rust InnerTube ({}) REJECTED by dual preflight gate in {}ms (video={:?}, audio={:?}, pot={})",
                profile.client_name,
                started.elapsed().as_millis(),
                video_res,
                audio_res,
                pot_used
            );
        }
        Err(InnerTubeError::PreflightRejected {
            client: profile.client_name,
            status: reject_status,
        })
    }
}

struct PendingFormatCandidate {
    raw_url: String,
    cipher_sig: Option<String>,
    sig_param: String,
    n_param: Option<String>,
    is_progressive_bucket: bool,
    format: RawYtDlpFormat,
}

fn parse_signature_cipher(cipher_str: &str) -> Option<(String, String, String)> {
    let mut url_val: Option<String> = None;
    let mut sig_val: Option<String> = None;
    let mut sp_val: String = "signature".to_string();
    for (k, v) in url::form_urlencoded::parse(cipher_str.as_bytes()) {
        match k.as_ref() {
            "url" => {
                let t = v.trim();
                if !t.is_empty() {
                    url_val = Some(t.to_string());
                }
            }
            "s" => {
                let t = v.trim();
                if !t.is_empty() {
                    sig_val = Some(t.to_string());
                }
            }
            "sp" => {
                let t = v.trim();
                if !t.is_empty() {
                    sp_val = t.to_string();
                }
            }
            _ => {}
        }
    }
    Some((url_val?, sig_val?, sp_val))
}

fn parse_innertube_candidates(
    video_id: &str,
    canonical_webpage: &str,
    profile: &InnerTubeClientProfile,
    session: &YoutubeSessionTokens,
    root: &Value,
    allow_missing_playability: bool,
) -> Result<(Vec<PendingFormatCandidate>, ParsedYouTubeMeta), InnerTubeError> {
    let playability = root.get("playabilityStatus");
    if !(allow_missing_playability && playability.is_none()) {
        let playability_status = playability
            .and_then(|p| p.get("status"))
            .and_then(|s| s.as_str())
            .map(str::trim)
            .unwrap_or("UNKNOWN");
        if !playability_status.eq_ignore_ascii_case("OK") {
            let reason = playability
                .and_then(|p| p.get("reason"))
                .and_then(|r| r.as_str())
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_string);
            return Err(InnerTubeError::NonOkPlayability {
                client: profile.client_name,
                status: playability_status.to_string(),
                reason,
            });
        }
    }

    let streaming_data = root
        .get("streamingData")
        .ok_or_else(|| InnerTubeError::NoDirectFormats {
            client: profile.client_name,
        })?;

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

    let video_details = root.get("videoDetails");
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
        .or_else(|| Some(format!("https://i.ytimg.com/vi/{video_id}/hqdefault.jpg")));
    let duration_f64 = parse_json_f64(video_details.and_then(|v| v.get("lengthSeconds")))
        .unwrap_or(0.0)
        .max(0.0);
    let duration_secs = duration_f64.round() as u64;

    let mut candidates: Vec<PendingFormatCandidate> =
        Vec::with_capacity(adaptive_arr.len() + progressive_arr.len());

    let mut push_entry = |entry: &Value, is_progressive_bucket: bool| {
        let Some(itag_u64) = entry.get("itag").and_then(|v| v.as_u64()) else {
            return;
        };
        let itag_u32 = itag_u64 as u32;
        if entry
            .get("drmFamilies")
            .and_then(|v| v.as_array())
            .is_some_and(|a| !a.is_empty())
        {
            return;
        }

        let (raw_url, cipher_sig, sig_param) = if let Some(direct) = entry
            .get("url")
            .and_then(|v| v.as_str())
            .map(str::trim)
            .filter(|s| s.starts_with("https://") || s.starts_with("http://"))
        {
            (direct.to_string(), None, "signature".to_string())
        } else if let Some(cipher_str) = entry
            .get("signatureCipher")
            .or_else(|| entry.get("cipher"))
            .and_then(|v| v.as_str())
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            let Some((u, s, sp)) = parse_signature_cipher(cipher_str) else {
                return;
            };
            if !u.starts_with("https://") && !u.starts_with("http://") {
                return;
            }
            (u, Some(s), sp)
        } else {
            return;
        };

        if is_sabr_or_youtube_hls_url(&raw_url, DownloadProtocol::YouTube) {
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

        let mut headers = HashMap::with_capacity(6);
        headers.insert("User-Agent".to_string(), profile.user_agent.to_string());
        headers.insert("Accept".to_string(), "*/*".to_string());
        headers.insert("Accept-Encoding".to_string(), "identity".to_string());
        if !profile.origin.is_empty() {
            headers.insert("Origin".to_string(), profile.origin.to_string());
        }
        if profile.referer_watch_page {
            let base_origin = if profile.origin.is_empty() {
                "https://m.youtube.com"
            } else {
                profile.origin
            };
            headers.insert(
                "Referer".to_string(),
                format!("{base_origin}/watch?v={video_id}"),
            );
        } else if !profile.referer.is_empty() {
            headers.insert("Referer".to_string(), profile.referer.to_string());
        }
        if profile.send_cookies {
            if let Some(ref cookie) = session.cookies {
                let attach = if profile.use_sapisidhash {
                    compute_sapisidhash_header(cookie.as_str(), profile.origin).is_some()
                } else {
                    true
                };
                if attach {
                    headers.insert("Cookie".to_string(), cookie.clone());
                }
            }
        }

        let n_param = extract_query_param(&raw_url, "n");
        candidates.push(PendingFormatCandidate {
            raw_url: raw_url.clone(),
            cipher_sig,
            sig_param,
            n_param,
            is_progressive_bucket,
            format: RawYtDlpFormat {
                format_id: itag_u32.to_string(),
                itag: Some(itag_u32),
                url: raw_url,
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
                needs_ytdlp_url_resolve: false,
                http_headers: headers,
            },
        });
    };

    for entry in adaptive_arr {
        push_entry(entry, false);
    }
    for entry in progressive_arr {
        push_entry(entry, true);
    }

    // An empty list is rejected by the finalize step, so `meta` stays usable for HLS.
    let meta = ParsedYouTubeMeta {
        extractor: INNERTUBE_EXTRACTOR_NAME.to_string(),
        video_id: Some(video_id.to_string()),
        webpage_url: canonical_webpage.to_string(),
        title,
        author,
        thumbnail_url,
        duration_secs,
        strategy: profile.strategy_id,
    };

    Ok((candidates, meta))
}

/// Applies batched `libqjs.so` cipher + `n`-challenge solving to candidate formats when needed.
async fn finalize_candidates_with_qjs_hint(
    client: &Client,
    clean_vid: &str,
    profile: &InnerTubeClientProfile,
    session: &YoutubeSessionTokens,
    candidates: Vec<PendingFormatCandidate>,
    player_js_url_hint: Option<&str>,
) -> Result<(Vec<RawYtDlpFormat>, usize), InnerTubeError> {
    let needs_any_sig = candidates.iter().any(|c| c.cipher_sig.is_some());
    let needs_any_n = candidates.iter().any(|c| c.n_param.is_some());

    let mut solved_sigs: HashMap<String, String> = HashMap::new();
    let mut solved_ns: HashMap<String, String> = HashMap::new();

    if needs_any_sig || needs_any_n {
        if let Some(player_js) =
            ensure_player_js_with_hint(client, clean_vid, player_js_url_hint).await
        {
            let mut missing_sigs: Vec<String> = Vec::new();
            let mut seen_sigs: HashSet<String> = HashSet::new();
            let mut missing_ns: Vec<String> = Vec::new();
            let mut seen_ns: HashSet<String> = HashSet::new();

            {
                let cache = qjs_solved_cache().read();
                for c in &candidates {
                    if let Some(ref s) = c.cipher_sig {
                        if let Some(val) = cache.sigs.get(&(player_js.hash.clone(), s.clone())) {
                            solved_sigs.insert(s.clone(), val.clone());
                        } else if seen_sigs.insert(s.clone()) {
                            missing_sigs.push(s.clone());
                        }
                    }
                    if let Some(ref n) = c.n_param {
                        if let Some(val) = cache.ns.get(&(player_js.hash.clone(), n.clone())) {
                            solved_ns.insert(n.clone(), val.clone());
                        } else if seen_ns.insert(n.clone()) {
                            missing_ns.push(n.clone());
                        }
                    }
                }
            }

            if !missing_sigs.is_empty() || !missing_ns.is_empty() {
                if let Some((batch_sigs, batch_ns)) =
                    solve_ciphers_with_qjs_batched(&player_js, &missing_sigs, &missing_ns).await
                {
                    let mut cache = qjs_solved_cache().write();
                    if cache.sigs.len() >= MAX_QJS_CACHE_ENTRIES {
                        cache.sigs.clear();
                    }
                    if cache.ns.len() >= MAX_QJS_CACHE_ENTRIES {
                        cache.ns.clear();
                    }
                    for (k, v) in batch_sigs {
                        cache.sigs.insert((player_js.hash.clone(), k.clone()), v.clone());
                        solved_sigs.insert(k, v);
                    }
                    for (k, v) in batch_ns {
                        cache.ns.insert((player_js.hash.clone(), k.clone()), v.clone());
                        solved_ns.insert(k, v);
                    }
                }
            }
        }
    }

    let mut raw_formats: Vec<RawYtDlpFormat> = Vec::with_capacity(candidates.len());
    let mut adaptive_count: usize = 0;

    for mut cand in candidates {
        let mut url = cand.raw_url;
        if let Some(ref s) = cand.cipher_sig {
            let Some(decrypted) = solved_sigs.get(s) else {
                continue;
            };
            url = replace_or_append_query_param(&url, &cand.sig_param, decrypted);
        }
        if let Some(ref n_val) = cand.n_param {
            let Some(solved_n) = solved_ns.get(n_val) else {
                continue;
            };
            url = replace_or_append_query_param(&url, "n", solved_n);
        }
        let stripped = strip_gvs_transient_params(&url);
        if stripped.is_empty() {
            continue;
        }
        let final_url = if profile.append_pot_to_url {
            append_pot_param_if_missing(&stripped, session.po_token.as_deref())
        } else {
            stripped
        };
        cand.format.url = final_url;
        if !cand.is_progressive_bucket {
            adaptive_count += 1;
        }
        raw_formats.push(cand.format);
    }

    if raw_formats.is_empty() || adaptive_count == 0 {
        return Err(InnerTubeError::NoDirectFormats {
            client: profile.client_name,
        });
    }

    let format_count = raw_formats.len();
    Ok((raw_formats, format_count))
}

/// Reads `/itag/<id>/` from a googlevideo HLS playlist path.
fn hls_path_itag(url: &str) -> Option<u32> {
    url.split("/itag/").nth(1)?.split('/').next()?.parse().ok()
}

async fn fetch_hls_text(client: &Client, url: &str, user_agent: &str) -> Option<(Url, String)> {
    let response = client
        .get(url)
        .timeout(HLS_FETCH_TIMEOUT)
        .header(USER_AGENT, user_agent)
        .send()
        .await
        .ok()?;
    if !response.status().is_success() {
        return None;
    }
    let base = response.url().clone();
    let body = response.text().await.ok()?;
    (body.len() <= HLS_PLAYLIST_MAX_BYTES).then_some((base, body))
}

/// Checks that the middle segment of a finished (non-live) media playlist can be read.
async fn probe_hls_mid_segment(client: &Client, playlist_url: &str, user_agent: &str) -> bool {
    let Some((base, body)) = fetch_hls_text(client, playlist_url, user_agent).await else {
        return false;
    };
    let Ok(media) = parse_media_playlist(&base, &body) else {
        return false;
    };
    if !media.is_endlist {
        return false;
    }
    let Some(segment) = media.segments.get(media.segments.len() / 2) else {
        return false;
    };
    client
        .get(&segment.url)
        .timeout(PREFLIGHT_TIMEOUT)
        .header(USER_AGENT, user_agent)
        .send()
        .await
        .is_ok_and(|r| r.status().is_success())
}

/// Turns an IOS `hlsManifestUrl` into video variants and audio renditions, after verifying one
/// segment of the best video variant and of its audio.
async fn resolve_ios_hls_formats(
    client: &Client,
    manifest_url: &str,
    user_agent: &'static str,
    duration_secs: u64,
) -> Option<Vec<RawYtDlpFormat>> {
    let (base, body) = fetch_hls_text(client, manifest_url, user_agent).await?;
    let master = parse_master_playlist(&base, &body).ok()?;
    let top = master.variants.first()?;
    let audio_ok = async {
        match top.audio_url.as_deref() {
            Some(url) => probe_hls_mid_segment(client, url, user_agent).await,
            None => true,
        }
    };
    let (video_ok, audio_ok) = tokio::join!(
        probe_hls_mid_segment(client, &top.url, user_agent),
        audio_ok
    );
    if !video_ok || !audio_ok {
        return None;
    }

    let headers = HashMap::from([("User-Agent".to_string(), user_agent.to_string())]);
    let estimate = |kbps: f64| (kbps * 1000.0 / 8.0 * duration_secs as f64) as u64;
    let mut formats = Vec::new();

    for (index, variant) in master.variants.iter().enumerate() {
        let Some(tier) = resolve_youtube_standard_tier(variant.width, variant.height) else {
            continue;
        };
        let codecs = variant.codecs.as_deref().unwrap_or("");
        let find = |prefixes: &[&str]| {
            codecs
                .split(',')
                .map(str::trim)
                .find(|c| prefixes.iter().any(|p| c.starts_with(p)))
                .unwrap_or("")
                .to_string()
        };
        let has_audio = variant.audio_url.is_none() && !find(&["mp4a"]).is_empty();
        let kbps = variant.average_bandwidth.unwrap_or(variant.bandwidth) as f64 / 1000.0;
        let itag = hls_path_itag(&variant.url);
        formats.push(RawYtDlpFormat {
            format_id: itag.map_or_else(|| format!("hls-{index}"), |i| i.to_string()),
            itag,
            url: variant.url.clone(),
            ext: "mp4".to_string(),
            vcodec: find(&["avc1", "vp09", "vp9", "av01"]),
            acodec: if has_audio { find(&["mp4a"]) } else { String::new() },
            width: variant.width,
            height: Some(tier),
            fps: variant.frame_rate.map(f64::from),
            tbr_kbps: kbps,
            abr_kbps: 0.0,
            total_bytes: estimate(kbps),
            protocol: "m3u8_native".to_string(),
            is_hls: true,
            has_video: true,
            has_audio,
            needs_ytdlp_url_resolve: false,
            http_headers: headers.clone(),
        });
    }

    for rendition in &master.audio_renditions {
        // One rendition per group: the default (original language) track when marked.
        let preferred = master
            .audio_renditions
            .iter()
            .find(|a| a.group_id == rendition.group_id && a.is_default)
            .or_else(|| {
                master
                    .audio_renditions
                    .iter()
                    .find(|a| a.group_id == rendition.group_id)
            });
        if preferred.map(|a| a.uri.as_str()) != Some(rendition.uri.as_str()) {
            continue;
        }
        let kbps = if rendition.group_id == "233" { 48.0 } else { 128.0 };
        let itag = hls_path_itag(&rendition.uri);
        formats.push(RawYtDlpFormat {
            format_id: itag.map_or_else(|| rendition.group_id.clone(), |i| i.to_string()),
            itag,
            url: rendition.uri.clone(),
            ext: "mp4".to_string(),
            vcodec: String::new(),
            acodec: "mp4a.40.2".to_string(),
            width: None,
            height: None,
            fps: None,
            tbr_kbps: kbps,
            abr_kbps: kbps,
            total_bytes: estimate(kbps),
            protocol: "m3u8_native".to_string(),
            is_hls: true,
            has_video: false,
            has_audio: true,
            needs_ytdlp_url_resolve: false,
            http_headers: headers.clone(),
        });
    }

    formats.iter().any(|f| f.has_video).then_some(formats)
}

async fn resolve_single_client_profile(
    client: Client,
    profile: &'static InnerTubeClientProfile,
    clean_vid: String,
    canonical_webpage: String,
    mut session: YoutubeSessionTokens,
    has_pot: bool,
    initial_sts: Option<u32>,
) -> Result<InnerTubeResolved, InnerTubeError> {
    let started = Instant::now();
    // TVHTML5 reuses WebView visitorData when available (avoiding broken visitor_id HTTP 400).
    if profile.client_name == "TVHTML5" {
        session.visitor_data =
            ensure_tv_visitor_data(&client, session.visitor_data.as_deref()).await;
        session.cookies = None;
    }
    let sts = if profile.send_sts {
        match initial_sts {
            Some(s) => Some(s),
            None => {
                let player_js_hint = get_webview_player_js_url_hint(&clean_vid);
                ensure_player_js_with_hint(&client, &clean_vid, player_js_hint.as_deref())
                    .await
                    .and_then(|p| p.sts)
            }
        }
    } else {
        None
    };

    let body = build_request_body(&clean_vid, profile, &session, sts);
    let mut req = client
        .post(INNERTUBE_PLAYER_ENDPOINT)
        .timeout(INNERTUBE_REQUEST_TIMEOUT)
        .header(CONTENT_TYPE, "application/json")
        .header(ACCEPT, "application/json")
        .header(USER_AGENT, profile.user_agent)
        .header("X-YouTube-Client-Name", profile.client_name_id)
        .header("X-YouTube-Client-Version", profile.client_version);
    if !profile.origin.is_empty() {
        req = req.header(ORIGIN, profile.origin);
    }
    if profile.referer_watch_page {
        let base_origin = if profile.origin.is_empty() {
            "https://m.youtube.com"
        } else {
            profile.origin
        };
        let watch_referer = format!("{base_origin}/watch?v={clean_vid}");
        req = req.header(REFERER, watch_referer.as_str());
    } else if !profile.referer.is_empty() {
        req = req.header(REFERER, profile.referer);
    }
    if let Some(ref visitor) = session.visitor_data {
        req = req.header("X-Goog-Visitor-Id", visitor.as_str());
    }
    if profile.send_cookies {
        if let Some(ref cookie) = session.cookies {
            if profile.use_sapisidhash {
                if let Some(auth_header) =
                    compute_sapisidhash_header(cookie.as_str(), profile.origin)
                {
                    req = req
                        .header(COOKIE, cookie.as_str())
                        .header(AUTHORIZATION, auth_header.as_str())
                        .header("X-Origin", profile.origin)
                        .header("X-Goog-AuthUser", "0");
                }
            } else {
                req = req.header(COOKIE, cookie.as_str());
            }
        }
    }

    let resp = match req.json(&body).send().await {
        Ok(r) => r,
        Err(err) => {
            warn!(
                "Rust InnerTube ({}) request failed for {} in {}ms: {}",
                profile.client_name,
                clean_vid,
                started.elapsed().as_millis(),
                err
            );
            return Err(InnerTubeError::Network(err.to_string()));
        }
    };

    let status = resp.status();
    if !status.is_success() {
        warn!(
            "Rust InnerTube ({}) returned HTTP {} for {} in {}ms",
            profile.client_name,
            status.as_u16(),
            clean_vid,
            started.elapsed().as_millis()
        );
        return Err(InnerTubeError::HttpStatus {
            client: profile.client_name,
            status: status.as_u16(),
        });
    }

    let json_val: Value = match resp.json().await {
        Ok(v) => v,
        Err(err) => {
            warn!(
                "Rust InnerTube ({}) JSON decode failed for {} in {}ms: {}",
                profile.client_name,
                clean_vid,
                started.elapsed().as_millis(),
                err
            );
            return Err(InnerTubeError::Parse {
                client: profile.client_name,
                detail: err.to_string(),
            });
        }
    };

    let (candidates, meta) = match parse_innertube_candidates(
        &clean_vid,
        &canonical_webpage,
        profile,
        &session,
        &json_val,
        false,
    ) {
        Ok(parsed) => parsed,
        Err(err) => {
            warn!(
                "Rust InnerTube ({}) unusable for {} in {}ms: {}",
                profile.client_name,
                clean_vid,
                started.elapsed().as_millis(),
                err
            );
            return Err(err);
        }
    };

    let player_js_hint = get_webview_player_js_url_hint(&clean_vid);
    let dash = async {
        let (formats, count) = finalize_candidates_with_qjs_hint(
            &client,
            &clean_vid,
            profile,
            &session,
            candidates,
            player_js_hint.as_deref(),
        )
        .await?;
        // Dual preflight gate: mid-file video (>= 4 MiB when clen > 8 MiB) + audio in parallel.
        verify_dual_preflight(&client, profile, &formats, &session).await?;
        Ok::<_, InnerTubeError>((formats, count))
    }
    .await;

    let (raw_formats, direct_count) = match dash {
        Ok(res) => res,
        Err(err) => {
            // Only IOS: use the HLS manifest from this same response when DASH is refused.
            let manifest = json_val
                .get("streamingData")
                .and_then(|sd| sd.get("hlsManifestUrl"))
                .and_then(Value::as_str)
                .filter(|_| profile.client_name == IOS_PROFILE.client_name);
            let hls = match manifest {
                Some(url) => {
                    resolve_ios_hls_formats(&client, url, profile.user_agent, meta.duration_secs)
                        .await
                }
                None => None,
            };
            match hls {
                Some(formats) => {
                    info!(
                        "Rust InnerTube (IOS) HLS VERIFIED {} formats for {} in {}ms (DASH: {})",
                        formats.len(),
                        clean_vid,
                        started.elapsed().as_millis(),
                        err
                    );
                    let count = formats.len();
                    (formats, count)
                }
                None => {
                    warn!(
                        "Rust InnerTube ({}) produced no usable formats for {} in {}ms: {}",
                        profile.client_name,
                        clean_vid,
                        started.elapsed().as_millis(),
                        err
                    );
                    return Err(err);
                }
            }
        }
    };

    let expires_at_epoch_secs = compute_cache_expiry_epoch(&raw_formats);
    match build_youtube_media_result(meta, raw_formats) {
        Ok(result) => {
            let elapsed_ms = started.elapsed().as_millis() as u64;
            info!(
                "Rust InnerTube ({}) VERIFIED {} formats for {} (pot={}, sts={:?}) in {}ms",
                profile.client_name, direct_count, clean_vid, has_pot, sts, elapsed_ms
            );
            Ok(InnerTubeResolved {
                result,
                client_name: profile.client_name,
                user_agent: profile.user_agent,
                direct_format_count: direct_count,
                expires_at_epoch_secs,
                elapsed_ms,
            })
        }
        Err(detail) => {
            warn!(
                "Rust InnerTube ({}) format assembly error for {}: {}",
                profile.client_name, clean_vid, detail
            );
            Err(InnerTubeError::Parse {
                client: profile.client_name,
                detail,
            })
        }
    }
}

/// Direct WebView `streamingData` decipher fast path (`strategy=-12`, `youtube-webview-direct`):
/// Deciphers WebView's already-captured `signatureCipher` + `n`-challenge formats in a single
/// batched `libqjs.so` invocation using cached `base.js` fetched from `playerJsUrl`, appends
/// `&pot=<poToken>` when present, and validates via the hardened dual preflight gate.
pub async fn try_resolve_webview_direct(
    client: &Client,
    video_id: &str,
) -> Result<InnerTubeResolved, InnerTubeError> {
    let clean_vid = video_id.trim();
    if !is_valid_youtube_id(clean_vid) {
        return Err(InnerTubeError::InvalidVideoId(clean_vid.to_string()));
    }
    let started = Instant::now();
    let slot = {
        let now = now_epoch_secs();
        let store = webview_player_store().read();
        store
            .get(clean_vid)
            .filter(|s| now.saturating_sub(s.stored_at_epoch) < WEBVIEW_PLAYER_TTL_SECS)
            .cloned()
    }
    .ok_or(InnerTubeError::NoDirectFormats {
        client: WEBVIEW_DIRECT_PROFILE.client_name,
    })?;

    let mut session = get_youtube_session(clean_vid);
    if session.visitor_data.is_none() {
        session.visitor_data = slot.visitor_data.clone();
    }
    if session.po_token.is_none() {
        session.po_token = slot.po_token.clone();
    }
    let has_pot = session
        .po_token
        .as_deref()
        .is_some_and(|p| p.trim().len() >= 16);

    let json_val: Value = serde_json::from_str(&slot.raw_json).map_err(|err| {
        let inner = InnerTubeError::Parse {
            client: WEBVIEW_DIRECT_PROFILE.client_name,
            detail: err.to_string(),
        };
        warn!(
            "Rust WebView-Direct (libqjs) REJECTED payload JSON for {} in {}ms: {}",
            clean_vid,
            started.elapsed().as_millis(),
            inner
        );
        inner
    })?;
    let pr_root = json_val.get("playerResponse").unwrap_or(&json_val);

    let (candidates, mut meta) = match parse_innertube_candidates(
        clean_vid,
        &slot.webpage_url,
        &WEBVIEW_DIRECT_PROFILE,
        &session,
        pr_root,
        true,
    ) {
        Ok(parsed) => parsed,
        Err(err) => {
            warn!(
                "Rust WebView-Direct (libqjs) REJECTED candidates for {} in {}ms (pot={}, has_player_js={}): {}",
                clean_vid,
                started.elapsed().as_millis(),
                has_pot,
                slot.player_js_url.is_some(),
                err
            );
            return Err(err);
        }
    };
    meta.extractor = WEBVIEW_DIRECT_EXTRACTOR_NAME.to_string();

    let (raw_formats, direct_count) = match finalize_candidates_with_qjs_hint(
        client,
        clean_vid,
        &WEBVIEW_DIRECT_PROFILE,
        &session,
        candidates,
        slot.player_js_url.as_deref(),
    )
    .await
    {
        Ok(res) => res,
        Err(err) => {
            warn!(
                "Rust WebView-Direct (libqjs) decipher failed for {} in {}ms (pot={}, has_player_js={}): {}",
                clean_vid,
                started.elapsed().as_millis(),
                has_pot,
                slot.player_js_url.is_some(),
                err
            );
            return Err(err);
        }
    };

    verify_dual_preflight(client, &WEBVIEW_DIRECT_PROFILE, &raw_formats, &session).await?;

    let expires_at_epoch_secs = compute_cache_expiry_epoch(&raw_formats);
    match build_youtube_media_result(meta, raw_formats) {
        Ok(result) => {
            let elapsed_ms = started.elapsed().as_millis() as u64;
            info!(
                "Rust WebView-Direct (libqjs) VERIFIED {} formats for {} (pot={}, has_player_js={}, sts={:?}) in {}ms",
                direct_count,
                clean_vid,
                has_pot,
                slot.player_js_url.is_some(),
                slot.sts,
                elapsed_ms
            );
            Ok(InnerTubeResolved {
                result,
                client_name: WEBVIEW_DIRECT_PROFILE.client_name,
                user_agent: WEBVIEW_DIRECT_PROFILE.user_agent,
                direct_format_count: direct_count,
                expires_at_epoch_secs,
                elapsed_ms,
            })
        }
        Err(detail) => Err(InnerTubeError::Parse {
            client: WEBVIEW_DIRECT_PROFILE.client_name,
            detail,
        }),
    }
}

/// Resolves direct or QuickJS-solved YouTube stream URLs in pure Rust by **racing**:
/// - `WEBVIEW_DIRECT` (`strategy=-12`) when WebView already supplied raw `streamingData`
/// - `MWEB` (`2.20260301.00.00`), `ANDROID_VR` (`1.61.48` SDK 32), `TVHTML5` (cookieless), `IOS`
///
/// Auto-refreshes a 30-minute cached `X-Goog-Visitor-Id` (separate cookieless cache for `TVHTML5`)
/// and a 24-hour cached player JS (`sts`).
/// Batched `libqjs.so` solves all `signatureCipher` + `n=` challenges in ONE invocation when needed.
/// Returns immediately on the **first** profile passing the hardened dual preflight gate.
pub async fn resolve_youtube_formats(
    client: &Client,
    video_id: &str,
    _webpage_url: &str,
) -> Result<InnerTubeResolved, InnerTubeError> {
    let clean_vid = video_id.trim();
    if !is_valid_youtube_id(clean_vid) {
        return Err(InnerTubeError::InvalidVideoId(clean_vid.to_string()));
    }
    let race_started = Instant::now();
    let canonical_webpage = format!("https://www.youtube.com/watch?v={clean_vid}");
    let mut session = get_youtube_session(clean_vid);
    ensure_visitor_data(client, &mut session).await;

    let cached_sts = get_cached_sts_fast();
    let has_pot = session
        .po_token
        .as_ref()
        .is_some_and(|p| !p.trim().is_empty());
    let has_sapisid_auth = has_sapisid_cookie(&session);
    let profile_order: &[&'static InnerTubeClientProfile] = if has_pot || has_sapisid_auth {
        &CLIENT_ORDER_WITH_POT_OR_AUTH
    } else {
        &CLIENT_ORDER_NO_POT
    };

    let mut join_set = JoinSet::new();
    let spawned_webview_direct = has_webview_player_payload(clean_vid);
    if spawned_webview_direct {
        let client_clone = client.clone();
        let vid_owned = clean_vid.to_string();
        join_set.spawn(async move {
            try_resolve_webview_direct(&client_clone, &vid_owned).await
        });
    }
    for &profile in profile_order {
        let client_clone = client.clone();
        let vid_owned = clean_vid.to_string();
        let webpage_owned = canonical_webpage.clone();
        let session_clone = session.clone();
        join_set.spawn(async move {
            resolve_single_client_profile(
                client_clone,
                profile,
                vid_owned,
                webpage_owned,
                session_clone,
                has_pot,
                cached_sts,
            )
            .await
        });
    }

    let total_clients = profile_order.len() + usize::from(spawned_webview_direct);
    let mut last_err = InnerTubeError::NoDirectFormats {
        client: ANDROID_VR_PROFILE.client_name,
    };

    while let Some(join_res) = join_set.join_next().await {
        match join_res {
            Ok(Ok(resolved)) => {
                let winner = resolved.client_name;
                let total_ms = race_started.elapsed().as_millis() as u64;
                join_set.abort_all();
                info!(
                    "Rust InnerTube race WON by {} in {}ms (vid='{}', formats={}, pot={}, sapisid_auth={})",
                    winner, total_ms, clean_vid, resolved.direct_format_count, has_pot, has_sapisid_auth
                );
                return Ok(resolved);
            }
            Ok(Err(err)) => {
                last_err = err;
            }
            Err(join_err) => {
                if !join_err.is_cancelled() {
                    warn!(
                        "Rust InnerTube race task aborted unexpectedly for {}: {}",
                        clean_vid, join_err
                    );
                }
            }
        }
    }

    warn!(
        "Rust InnerTube race exhausted all {} clients for {} in {}ms (pot={}, sapisid_auth={}): {}",
        total_clients,
        clean_vid,
        race_started.elapsed().as_millis(),
        has_pot,
        has_sapisid_auth,
        last_err
    );
    Err(last_err)
}

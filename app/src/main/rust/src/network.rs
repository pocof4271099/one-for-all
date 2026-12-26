use std::collections::{HashMap, VecDeque};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream, ToSocketAddrs, UdpSocket};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use log::{debug, info, warn};
use parking_lot::{Mutex, RwLock};
use reqwest::header::{HeaderMap, HeaderName, HeaderValue, RANGE, USER_AGENT};
use reqwest::{Client, Proxy};
use serde::{Deserialize, Serialize};
use thiserror::Error;
use tokio::sync::{watch, Notify};
use url::Url;

use crate::models::{AppSettings, NetworkType};

const ORBOT_DEFAULT_SOCKS_PORT: u16 = 9050;
const ORBOT_DEFAULT_HTTP_PORT: u16 = 8118;
const ORBOT_PORT_PROBE_TIMEOUT: Duration = Duration::from_millis(1500);
const TOR_WORKER_CACHE_MAX_ENTRIES: usize = 64;
const TOR_CONNECT_TIMEOUT: Duration = Duration::from_secs(40);
const TOR_REDIRECT_LIMIT: usize = 10;
const ORBOT_NOT_RUNNING_ERROR: &str =
    "Orbot Tor proxy is not running on 127.0.0.1:9050 or 127.0.0.1:8118 — open Orbot and tap Connect";
/// Coalesces redundant back-to-back same-`NetworkType` rebinds (e.g. cold-start `onAvailable` +
/// `onCapabilitiesChanged` fired milliseconds apart) while Orbot proxy config is unchanged.
const NETWORK_REBIND_COALESCE_WINDOW: Duration = Duration::from_millis(500);

static TOR_HTTP1_CACHE: OnceLock<RwLock<Option<(String, Client)>>> = OnceLock::new();
static TOR_WORKER_CLIENT_CACHE: OnceLock<Mutex<VecDeque<(String, Client)>>> = OnceLock::new();
static TOR_SOCKS_AUTH_REJECTED: AtomicBool = AtomicBool::new(false);

fn tor_http1_cache() -> &'static RwLock<Option<(String, Client)>> {
    TOR_HTTP1_CACHE.get_or_init(|| RwLock::new(None))
}

fn tor_worker_client_cache() -> &'static Mutex<VecDeque<(String, Client)>> {
    TOR_WORKER_CLIENT_CACHE
        .get_or_init(|| Mutex::new(VecDeque::with_capacity(TOR_WORKER_CACHE_MAX_ENTRIES)))
}

/// Invalidates both the shared Tor HTTP/1.1 client and all per-worker `IsolateSOCKSAuth` clients
/// so the next Tor request probes and rebuilds cleanly.
pub fn invalidate_tor_http1_client_cache() {
    {
        let mut guard = tor_http1_cache().write();
        *guard = None;
    }
    tor_worker_client_cache().lock().clear();
}

/// Records that the active SOCKS5 proxy rejected username/password auth (`IsolateSOCKSAuth`),
/// falling back cleanly to unauthenticated `socks5h://host:port` for subsequent Tor requests.
pub fn mark_tor_socks_auth_rejected() {
    if !TOR_SOCKS_AUTH_REJECTED.swap(true, Ordering::AcqRel) {
        warn!("SOCKS5 proxy rejected IsolateSOCKSAuth credentials; switching to unauthenticated socks5h://");
        tor_worker_client_cache().lock().clear();
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OrbotProxyHealth {
    Socks5h {
        host: String,
        port: u16,
        supports_auth: bool,
    },
    HttpFallback {
        host: String,
        port: u16,
    },
    Unavailable {
        reason: String,
    },
}

/// Checks whether a SOCKS5/proxy error string indicates rejected username/password authentication.
pub fn is_socks5_auth_rejected_error(msg_lower: &str) -> bool {
    msg_lower.contains("auth")
        || msg_lower.contains("method not acceptable")
        || msg_lower.contains("no acceptable authentication")
        || msg_lower.contains("socks5: invalid username")
        || msg_lower.contains("authentication failed")
}

/// Walks `err.source()` and joins all nested causes with `" -> "` so TCP, SOCKS5, DNS, and TLS
/// failures always expose their true root cause instead of reqwest's opaque top-level summary.
pub fn format_error_chain(err: &(dyn std::error::Error + 'static)) -> String {
    let mut parts: Vec<String> = Vec::with_capacity(4);
    let mut current: Option<&(dyn std::error::Error + 'static)> = Some(err);
    while let Some(cause) = current {
        let text = cause.to_string();
        if !text.is_empty() && parts.last().map(String::as_str) != Some(text.as_str()) {
            parts.push(text);
        }
        current = cause.source();
    }
    if parts.is_empty() {
        "unknown error".to_string()
    } else {
        parts.join(" -> ")
    }
}

#[derive(Debug, Error)]
pub enum NetworkError {
    #[error("HTTP client build error: {0}")]
    ClientBuild(#[from] reqwest::Error),
    #[error("Invalid proxy URI: {0}")]
    InvalidProxy(String),
    #[error("Invalid URL: {0}")]
    InvalidUrl(#[from] url::ParseError),
    #[error("QUIC socket error: {0}")]
    QuicSocket(#[from] std::io::Error),
    #[error("Onion address requires Orbot SOCKS5h proxy to prevent DNS leaks")]
    OnionRequiresOrbot,
    #[error("Orbot proxy unavailable: {0}")]
    OrbotUnavailable(String),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BuiltinUserAgent {
    pub id: &'static str,
    pub name: &'static str,
    pub value: &'static str,
}

pub const DEFAULT_CHROME_ANDROID_UA: &str =
    "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Mobile Safari/537.36";
pub const DEFAULT_CHROME_DESKTOP_UA: &str =
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Safari/537.36";
pub const DEFAULT_FIREFOX_ANDROID_UA: &str =
    "Mozilla/5.0 (Android 17; Mobile; rv:162.0) Gecko/162.0 Firefox/162.0";
pub const DEFAULT_FIREFOX_DESKTOP_UA: &str =
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:162.0) Gecko/20100101 Firefox/162.0";
pub const DEFAULT_EDGE_ANDROID_UA: &str =
    "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Mobile Safari/537.36 EdgA/159.0.0.0";
pub const DEFAULT_SAFARI_IOS_UA: &str =
    "Mozilla/5.0 (iPhone; CPU iPhone OS 18_7 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/27.3 Mobile/15E148 Safari/604.1";

pub const CHROME_159_SEC_CH_UA: &str =
    "\"Google Chrome\";v=\"159\", \"Chromium\";v=\"159\", \"Not?A_Brand\";v=\"24\"";
pub const EDGE_159_SEC_CH_UA: &str =
    "\"Microsoft Edge\";v=\"159\", \"Chromium\";v=\"159\", \"Not?A_Brand\";v=\"24\"";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClientHints {
    pub sec_ch_ua: &'static str,
    pub sec_ch_ua_mobile: &'static str,
    pub sec_ch_ua_platform: &'static str,
}

const CHROME_159_ANDROID_HINTS: ClientHints = ClientHints {
    sec_ch_ua: CHROME_159_SEC_CH_UA,
    sec_ch_ua_mobile: "?1",
    sec_ch_ua_platform: "\"Android\"",
};

const CHROME_159_DESKTOP_HINTS: ClientHints = ClientHints {
    sec_ch_ua: CHROME_159_SEC_CH_UA,
    sec_ch_ua_mobile: "?0",
    sec_ch_ua_platform: "\"Windows\"",
};

const EDGE_159_ANDROID_HINTS: ClientHints = ClientHints {
    sec_ch_ua: EDGE_159_SEC_CH_UA,
    sec_ch_ua_mobile: "?1",
    sec_ch_ua_platform: "\"Android\"",
};

pub fn resolve_client_hints_for_ua(ua_str: &str) -> Option<ClientHints> {
    if ua_str.contains("EdgA/159.") {
        Some(EDGE_159_ANDROID_HINTS)
    } else if ua_str.contains("Chrome/159.") && ua_str.contains("Mobile") && !ua_str.contains("Edg/")
    {
        Some(CHROME_159_ANDROID_HINTS)
    } else if ua_str.contains("Chrome/159.")
        && !ua_str.contains("Mobile")
        && !ua_str.contains("Edg/")
    {
        Some(CHROME_159_DESKTOP_HINTS)
    } else {
        None
    }
}

pub const BUILTIN_USER_AGENTS: &[BuiltinUserAgent] = &[
    BuiltinUserAgent {
        id: "chrome_android",
        name: "Chrome Android 159",
        value: DEFAULT_CHROME_ANDROID_UA,
    },
    BuiltinUserAgent {
        id: "chrome_desktop",
        name: "Chrome Desktop 159",
        value: DEFAULT_CHROME_DESKTOP_UA,
    },
    BuiltinUserAgent {
        id: "tor_browser",
        name: "Tor Browser",
        value: "Mozilla/5.0 (Windows NT 10.0; rv:128.0) Gecko/20100101 Firefox/128.0",
    },
    BuiltinUserAgent {
        id: "firefox_android",
        name: "Firefox Android 162",
        value: DEFAULT_FIREFOX_ANDROID_UA,
    },
    BuiltinUserAgent {
        id: "firefox_desktop",
        name: "Firefox Desktop 162",
        value: DEFAULT_FIREFOX_DESKTOP_UA,
    },
    BuiltinUserAgent {
        id: "brave",
        name: "Brave Android 159",
        value: DEFAULT_CHROME_ANDROID_UA,
    },
    BuiltinUserAgent {
        id: "edge",
        name: "Edge Android 159",
        value: DEFAULT_EDGE_ANDROID_UA,
    },
    BuiltinUserAgent {
        id: "safari",
        name: "Safari iOS 27.3",
        value: DEFAULT_SAFARI_IOS_UA,
    },
];

pub fn lookup_user_agent(id_or_literal: &str, settings: &AppSettings) -> String {
    let key = id_or_literal.trim();
    if let Some(builtin) = BUILTIN_USER_AGENTS.iter().find(|ua| ua.id == key) {
        return builtin.value.to_string();
    }
    if let Some(custom) = settings
        .custom_user_agents
        .iter()
        .find(|ua| ua.id == key || ua.name.eq_ignore_ascii_case(key))
    {
        if !custom.value.trim().is_empty() {
            return custom.value.clone();
        }
    }
    if !key.is_empty() && key.contains('/') {
        return key.to_string();
    }
    DEFAULT_CHROME_ANDROID_UA.to_string()
}

/// Resolves distinct User-Agent strings for HTTP vs HTTPS requests per user settings.
pub fn resolve_user_agent_for_url(url_str: &str, settings: &AppSettings) -> String {
    let is_https = Url::parse(url_str)
        .map(|u| u.scheme().eq_ignore_ascii_case("https"))
        .unwrap_or(true);
    let selected_key = if is_https {
        &settings.active_https_ua
    } else {
        &settings.active_http_ua
    };
    lookup_user_agent(selected_key, settings)
}

/// Returns `true` when the parsed host ends with `.onion` (case-insensitive, stripping trailing dot).
pub fn is_onion_url(url_str: &str) -> bool {
    Url::parse(url_str.trim())
        .ok()
        .and_then(|u| {
            u.host_str()
                .map(|h| h.trim_end_matches('.').to_ascii_lowercase())
        })
        .map(|host| host.ends_with(".onion") && host.len() > ".onion".len())
        .unwrap_or(false)
}

/// Probes `127.0.0.1:9050` (`socks5h://`, remote DNS inside Tor) with a fast 250ms timeout,
/// falling back to `127.0.0.1:8118` (`http://`) if the SOCKS5 listener is closed.
pub async fn resolve_active_orbot_proxy() -> Result<String, String> {
    let socks_addr = SocketAddr::from(([127, 0, 0, 1], ORBOT_DEFAULT_SOCKS_PORT));
    if matches!(
        tokio::time::timeout(
            ORBOT_PORT_PROBE_TIMEOUT,
            tokio::net::TcpStream::connect(socks_addr),
        )
        .await,
        Ok(Ok(_))
    ) {
        return Ok("socks5h://127.0.0.1:9050".to_string());
    }

    let http_addr = SocketAddr::from(([127, 0, 0, 1], ORBOT_DEFAULT_HTTP_PORT));
    if matches!(
        tokio::time::timeout(
            ORBOT_PORT_PROBE_TIMEOUT,
            tokio::net::TcpStream::connect(http_addr),
        )
        .await,
        Ok(Ok(_))
    ) {
        return Ok("http://127.0.0.1:8118".to_string());
    }

    Err(ORBOT_NOT_RUNNING_ERROR.to_string())
}

/// Builds a Tor HTTP/1.1 client for `proxy_url` with 32 pooled idle sockets per host,
/// 30s TCP keepalive, 40s connect timeout, `limited(10)` redirect policy inside Tor,
/// and NO total transfer timeout (so multi-hour large `.onion` files never hit wall-clock limits).
fn build_tor_http1_client_for_proxy(proxy_url: &str) -> Result<Client, NetworkError> {
    let proxy = Proxy::all(proxy_url).map_err(|e| {
        NetworkError::InvalidProxy(format!("{proxy_url}: {}", format_error_chain(&e)))
    })?;

    let client = Client::builder()
        .proxy(proxy)
        .use_rustls_tls()
        .http1_only()
        .pool_max_idle_per_host(32)
        .pool_idle_timeout(Duration::from_secs(120))
        .tcp_keepalive(Some(Duration::from_secs(30)))
        .tcp_nodelay(true)
        .connect_timeout(TOR_CONNECT_TIMEOUT)
        .no_gzip()
        .no_brotli()
        .redirect(reqwest::redirect::Policy::limited(TOR_REDIRECT_LIMIT))
        .build()?;
    Ok(client)
}

async fn probe_tcp_endpoint(host: &str, port: u16, timeout: Duration) -> bool {
    if port == 0 || host.trim().is_empty() {
        return false;
    }
    if let Ok(ip) = host.trim().parse::<IpAddr>() {
        let addr = SocketAddr::new(ip, port);
        return matches!(
            tokio::time::timeout(timeout, tokio::net::TcpStream::connect(addr)).await,
            Ok(Ok(_))
        );
    }
    let target = (host.trim(), port);
    if let Ok(Ok(addrs)) = tokio::time::timeout(
        timeout,
        tokio::net::lookup_host(target),
    )
    .await
    {
        for addr in addrs {
            if matches!(
                tokio::time::timeout(timeout, tokio::net::TcpStream::connect(addr)).await,
                Ok(Ok(_))
            ) {
                return true;
            }
        }
    }
    false
}

/// Inserts/retrieves a Tor HTTP/1.1 client from the bounded 64-entry LRU cache keyed by exact
/// `proxy_url` (including `IsolateSOCKSAuth` credentials `w{worker_id}_{circuit_epoch}:1`).
fn get_or_build_cached_tor_worker_client(proxy_url: &str) -> Result<Client, NetworkError> {
    {
        let mut cache = tor_worker_client_cache().lock();
        if let Some(pos) = cache.iter().position(|(k, _)| k == proxy_url) {
            if let Some(entry) = cache.remove(pos) {
                let client = entry.1.clone();
                cache.push_back(entry);
                return Ok(client);
            }
        }
    }

    let client = build_tor_http1_client_for_proxy(proxy_url)?;
    let mut cache = tor_worker_client_cache().lock();
    if let Some(pos) = cache.iter().position(|(k, _)| k == proxy_url) {
        if let Some(entry) = cache.remove(pos) {
            let existing = entry.1.clone();
            cache.push_back(entry);
            return Ok(existing);
        }
    }
    while cache.len() >= TOR_WORKER_CACHE_MAX_ENTRIES {
        let _ = cache.pop_front();
    }
    cache.push_back((proxy_url.to_string(), client.clone()));
    Ok(client)
}

/// Returns a cached Tor HTTP/1.1 client bound to the active local Orbot proxy
/// (`socks5h://127.0.0.1:9050` preferred, automatic fallback to `http://127.0.0.1:8118`).
/// Invalidated whenever `set_orbot_enabled` toggles or network rebinds occur.
pub async fn get_tor_http1_client() -> Result<(Client, String), String> {
    let proxy_url = resolve_active_orbot_proxy().await?;

    {
        let guard = tor_http1_cache().read();
        if let Some((cached_url, cached_client)) = guard.as_ref() {
            if cached_url == &proxy_url {
                return Ok((cached_client.clone(), proxy_url));
            }
        }
    }

    let client = build_tor_http1_client_for_proxy(&proxy_url).map_err(|e| {
        format!(
            "Failed to build Tor HTTP/1.1 client via {proxy_url}: {}",
            format_error_chain(&e)
        )
    })?;
    info!("Tor client ready via {proxy_url}");

    let mut guard = tor_http1_cache().write();
    if let Some((cached_url, cached_client)) = guard.as_ref() {
        if cached_url == &proxy_url {
            return Ok((cached_client.clone(), proxy_url));
        }
    }
    *guard = Some((proxy_url.clone(), client.clone()));
    Ok((client, proxy_url))
}

#[inline]
pub fn is_poisoned_browser_header_name(name_lower: &str) -> bool {
    matches!(
        name_lower,
        "range" | "if-range" | "if-modified-since" | "if-none-match" | "content-range"
    )
}

/// Strips partial-buffer / conditional browser headers (`Range`, `If-Range`,
/// `If-Modified-Since`, `If-None-Match`, `Content-Range`) case-insensitively so
/// poisoned WebView range state never leaks into probes or segment downloads.
pub fn strip_poisoned_browser_headers(
    headers: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut clean = HashMap::with_capacity(headers.len());
    for (k, v) in headers {
        let trimmed_k = k.trim();
        let trimmed_v = v.trim();
        if trimmed_k.is_empty() || trimmed_v.is_empty() {
            continue;
        }
        let lower_k = trimmed_k.to_ascii_lowercase();
        if is_poisoned_browser_header_name(&lower_k) {
            continue;
        }
        clean.insert(trimmed_k.to_string(), trimmed_v.to_string());
    }
    clean
}

/// Produces a canonical URL for duplicate-download detection by removing `#...`
/// fragments and (for non-YouTube GVS URLs) transient seek/range/cache-bust query
/// parameters so duplicate browser triggers coalesce onto one active task.
pub fn canonicalize_media_url(raw: &str) -> String {
    let trimmed = raw.trim();
    let Ok(mut parsed) = Url::parse(trimmed) else {
        return trimmed.split('#').next().unwrap_or(trimmed).to_string();
    };
    parsed.set_fragment(None);
    let host_lower = parsed
        .host_str()
        .map(|h| h.to_ascii_lowercase())
        .unwrap_or_default();
    let is_gvs = host_lower == "googlevideo.com" || host_lower.ends_with(".googlevideo.com");
    if !is_gvs {
        let kept: Vec<(String, String)> = parsed
            .query_pairs()
            .filter(|(k, _)| {
                let kl = k.to_ascii_lowercase();
                !matches!(
                    kl.as_str(),
                    "range" | "bytes" | "start" | "end" | "t" | "cb" | "_" | "cachebust"
                )
            })
            .map(|(k, v)| (k.into_owned(), v.into_owned()))
            .collect();
        if kept.is_empty() {
            parsed.set_query(None);
        } else {
            let mut serializer = parsed.query_pairs_mut();
            serializer.clear();
            for (k, v) in kept {
                serializer.append_pair(&k, &v);
            }
            drop(serializer);
        }
    }
    parsed.to_string()
}

fn bind_quic_udp_socket() -> std::io::Result<UdpSocket> {
    // Prefer dual-stack IPv6 wildcard; fall back cleanly to IPv4 on IPv4-only cellular networks.
    let v6_addr = SocketAddr::new(IpAddr::V6(Ipv6Addr::UNSPECIFIED), 0);
    if let Ok(sock) = UdpSocket::bind(v6_addr) {
        let _ = sock.set_nonblocking(true);
        return Ok(sock);
    }
    let v4_addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0);
    let sock = UdpSocket::bind(v4_addr)?;
    let _ = sock.set_nonblocking(true);
    Ok(sock)
}

/// Pooled HTTP/2 + HTTP/3 ALPN client for clearnet metadata probes, trackers, favicons,
/// YouTube GVS, and automatic fallback if an origin strictly refuses HTTP/1.1.
fn build_direct_http_client() -> Result<Client, NetworkError> {
    let client = Client::builder()
        .use_rustls_tls()
        .http2_adaptive_window(true)
        .pool_max_idle_per_host(32)
        .pool_idle_timeout(Duration::from_secs(90))
        .tcp_keepalive(Some(Duration::from_secs(30)))
        .tcp_nodelay(true)
        .connect_timeout(Duration::from_secs(20))
        .gzip(true)
        .brotli(true)
        .redirect(reqwest::redirect::Policy::limited(12))
        .build()?;
    Ok(client)
}

/// True Multi-Socket Accelerator Client for ALL parallel multi-connection downloads
/// (`segment_engine.rs` and `hls_downloader.rs`):
/// - Forces `.http1_only()` so EVERY concurrent worker (1..=32) opens its own independent
///   TCP socket and congestion window (eliminating single-socket HTTP/2 head-of-line &
///   per-socket CDN throttling).
/// - Uses dual-stack OS DNS naturally (never forces IPv4-only) so IPv6-bound CDN tokens
///   obtained by WebView always match the active IP family.
/// - Disables transparent gzip/brotli decompression (zero wasted CPU on binary/media payloads).
/// - Routes through Orbot `socks5h://` whenever `orbot_proxy` is `Some`.
pub fn build_multisocket_http1_client(
    orbot_proxy: Option<(&str, u16)>,
) -> Result<Client, NetworkError> {
    if let Some((socks_host, socks_port)) = orbot_proxy {
        // socks5h:// guarantees remote DNS resolution via Tor (zero DNS leaks + .onion support).
        // Dedicated HTTP/1.1 pool (32 idle sockets) keeps parallel .onion workers on independent
        // TCP streams across work-stealing segments with no total transfer timeout.
        let proxy_uri = format!("socks5h://{socks_host}:{socks_port}");
        return build_tor_http1_client_for_proxy(&proxy_uri);
    }

    let client = Client::builder()
        .use_rustls_tls()
        .http1_only()
        .tcp_nodelay(true)
        .tcp_keepalive(Some(Duration::from_secs(15)))
        .pool_max_idle_per_host(32)
        .pool_idle_timeout(Duration::from_secs(60))
        .no_gzip()
        .no_brotli()
        .connect_timeout(Duration::from_secs(12))
        .redirect(reqwest::redirect::Policy::limited(12))
        .build()?;
    Ok(client)
}

fn build_fresh_single_socket_client_for_proxy(
    proxy_url: Option<&str>,
) -> Result<Client, NetworkError> {
    let mut builder = Client::builder()
        .use_rustls_tls()
        .http1_only()
        .tcp_nodelay(true)
        .tcp_keepalive(Some(Duration::from_secs(30)))
        .pool_max_idle_per_host(0)
        .pool_idle_timeout(None::<Duration>)
        .no_gzip()
        .no_brotli()
        .redirect(reqwest::redirect::Policy::limited(12));

    if let Some(proxy_uri) = proxy_url {
        let proxy = Proxy::all(proxy_uri).map_err(|e| {
            NetworkError::InvalidProxy(format!("{proxy_uri}: {}", format_error_chain(&e)))
        })?;
        builder = builder
            .proxy(proxy)
            .connect_timeout(TOR_CONNECT_TIMEOUT)
            .redirect(reqwest::redirect::Policy::limited(TOR_REDIRECT_LIMIT));
    } else {
        builder = builder.connect_timeout(Duration::from_secs(12));
    }

    Ok(builder.build()?)
}

/// Zero-pooling single-socket HTTP/1.1 client used when retrying stalled, timed-out, or
/// tarpitted segments so the retry is guaranteed to dial a brand-new TCP connection.
pub fn build_fresh_single_socket_client(
    orbot_proxy: Option<(&str, u16)>,
) -> Result<Client, NetworkError> {
    match orbot_proxy {
        Some((socks_host, socks_port)) => {
            let proxy_uri = format!("socks5h://{socks_host}:{socks_port}");
            build_fresh_single_socket_client_for_proxy(Some(&proxy_uri))
        }
        None => build_fresh_single_socket_client_for_proxy(None),
    }
}

/// Warm, long-lived clearnet probe client (`pool_max_idle_per_host(32)`, `tcp_nodelay(true)`,
/// 20s connect/read timeouts, raw uncompressed body for accurate `Content-Range` & magic-byte
/// sniffing). Eliminates per-paste `reqwest::Client` creation and cold TLS handshakes.
fn build_clearnet_probe_client() -> Result<Client, NetworkError> {
    let client = Client::builder()
        .use_rustls_tls()
        .http2_adaptive_window(true)
        .pool_max_idle_per_host(32)
        .pool_idle_timeout(Duration::from_secs(90))
        .tcp_keepalive(Some(Duration::from_secs(30)))
        .tcp_nodelay(true)
        .connect_timeout(Duration::from_secs(20))
        .read_timeout(Duration::from_secs(20))
        .no_gzip()
        .no_brotli()
        .redirect(reqwest::redirect::Policy::limited(12))
        .build()?;
    Ok(client)
}

fn build_orbot_client_bundle(
    proxy_url: &str,
) -> Result<(Client, Client, Client), NetworkError> {
    let shared_tor = build_tor_http1_client_for_proxy(proxy_url)?;
    let multi_tor = build_tor_http1_client_for_proxy(proxy_url)?;
    let probe_tor = build_tor_http1_client_for_proxy(proxy_url)?;
    Ok((shared_tor, multi_tor, probe_tor))
}

struct OrbotConfigState {
    host: String,
    port: u16,
    http_port: u16,
    active_proxy_url: String,
    client: Client,
    multisocket_client: Client,
    probe_client: Client,
}

struct RebindCommitState {
    latest_gen: u64,
    last_network_type: NetworkType,
    last_rebind_instant: Option<Instant>,
    last_orbot_enabled: bool,
    last_orbot_proxy_url: String,
}

/// Centralized async networking hub managing:
/// - Dedicated multi-socket HTTP/1.1 accelerator clients (1..=32 independent TCP sockets)
/// - Warm pooled clearnet & Tor HTTP/1.1 probe clients (instant paste-link probing)
/// - Zero-pool fresh-socket retry clients for instant stall recovery
/// - HTTP/3 QUIC connection migration + pooled HTTP/2 ALPN clients for clearnet metadata/fallback
/// - Deep Orbot `socks5h://` (with `http://127.0.0.1:8118` fallback) routing & `.onion` isolation
pub struct NetworkManager {
    direct_client: RwLock<Client>,
    multisocket_direct_client: RwLock<Client>,
    clearnet_probe_client: RwLock<Client>,
    orbot_state: RwLock<OrbotConfigState>,
    orbot_enabled: AtomicBool,
    quic_enabled: AtomicBool,
    quic_endpoint: RwLock<Option<quinn::Endpoint>>,
    network_generation: AtomicU64,
    rebind_lock: Mutex<RebindCommitState>,
    network_type: RwLock<NetworkType>,
    migration_tx: watch::Sender<u64>,
    network_recovery_notify: Arc<Notify>,
}

impl NetworkManager {
    pub fn new(settings: &AppSettings) -> Result<Arc<Self>, NetworkError> {
        let direct_client = build_direct_http_client()?;
        let multisocket_direct_client = build_multisocket_http1_client(None)?;
        let clearnet_probe_client = build_clearnet_probe_client()?;
        let default_proxy_url = format!(
            "socks5h://{}:{}",
            settings.orbot_socks_host, settings.orbot_socks_port
        );
        let (orbot_client, orbot_multisocket_client, orbot_probe_client) =
            build_orbot_client_bundle(&default_proxy_url)?;
        let (migration_tx, _rx) = watch::channel(1u64);

        let quic_endpoint = if settings.quic_enabled {
            Self::create_quic_endpoint()
        } else {
            None
        };

        let initial_proxy_url = default_proxy_url.clone();
        Ok(Arc::new(Self {
            direct_client: RwLock::new(direct_client),
            multisocket_direct_client: RwLock::new(multisocket_direct_client),
            clearnet_probe_client: RwLock::new(clearnet_probe_client),
            orbot_state: RwLock::new(OrbotConfigState {
                host: settings.orbot_socks_host.clone(),
                port: settings.orbot_socks_port,
                http_port: settings.orbot_http_port,
                active_proxy_url: default_proxy_url,
                client: orbot_client,
                multisocket_client: orbot_multisocket_client,
                probe_client: orbot_probe_client,
            }),
            orbot_enabled: AtomicBool::new(settings.orbot_enabled),
            quic_enabled: AtomicBool::new(settings.quic_enabled),
            quic_endpoint: RwLock::new(quic_endpoint),
            network_generation: AtomicU64::new(1),
            rebind_lock: Mutex::new(RebindCommitState {
                latest_gen: 1,
                last_network_type: NetworkType::Unknown,
                last_rebind_instant: None,
                last_orbot_enabled: settings.orbot_enabled,
                last_orbot_proxy_url: initial_proxy_url,
            }),
            network_type: RwLock::new(NetworkType::Unknown),
            migration_tx,
            network_recovery_notify: Arc::new(Notify::new()),
        }))
    }

    fn create_quic_endpoint() -> Option<quinn::Endpoint> {
        if tokio::runtime::Handle::try_current().is_err() {
            return None;
        }
        catch_unwind(AssertUnwindSafe(|| {
            let sock = bind_quic_udp_socket().ok()?;
            let runtime = quinn::default_runtime()?;
            quinn::Endpoint::new(quinn::EndpointConfig::default(), None, sock, runtime).ok()
        }))
        .ok()
        .flatten()
    }

    fn rebuild_direct_pools(&self) {
        if let Ok(fresh_direct) = build_direct_http_client() {
            *self.direct_client.write() = fresh_direct;
        }
        if let Ok(fresh_multi) = build_multisocket_http1_client(None) {
            *self.multisocket_direct_client.write() = fresh_multi;
        }
        if let Ok(fresh_probe) = build_clearnet_probe_client() {
            *self.clearnet_probe_client.write() = fresh_probe;
        }
    }

    fn rebuild_orbot_pools_for_proxy(
        &self,
        proxy_url: &str,
        host: Option<String>,
        port: Option<u16>,
        http_port: Option<u16>,
    ) -> Result<(), NetworkError> {
        let (rebuilt, rebuilt_multi, rebuilt_probe) = build_orbot_client_bundle(proxy_url)?;
        let mut state = self.orbot_state.write();
        if let Some(h) = host {
            state.host = h;
        }
        if let Some(p) = port {
            state.port = p;
        }
        if let Some(hp) = http_port {
            state.http_port = hp;
        }
        state.active_proxy_url = proxy_url.to_string();
        state.client = rebuilt;
        state.multisocket_client = rebuilt_multi;
        state.probe_client = rebuilt_probe;
        Ok(())
    }

    /// Synchronizes `NetworkManager`'s pooled Tor clients with the active proxy selected by
    /// `get_tor_http1_client()` (e.g., `http://127.0.0.1:8118` fallback when port 9050 is closed),
    /// ensuring subsequent multi-connection downloads reuse the verified working proxy.
    pub fn sync_active_orbot_proxy(&self, proxy_url: &str, client: &Client) {
        let mut state = self.orbot_state.write();
        if state.active_proxy_url != proxy_url {
            info!(
                "Synchronized Orbot proxy pool from '{}' to '{}'",
                state.active_proxy_url, proxy_url
            );
            state.active_proxy_url = proxy_url.to_string();
            state.client = client.clone();
            state.multisocket_client = client.clone();
            state.probe_client = client.clone();
        }
    }

    /// Immediately toggles Orbot routing, invalidates the cached Tor HTTP/1.1 client, and
    /// rebuilds pooled clients so switching Tor on/off never leaves stale sockets behind.
    pub fn set_orbot_enabled(&self, enabled: bool) -> Result<(), NetworkError> {
        self.orbot_enabled.store(enabled, Ordering::Release);
        invalidate_tor_http1_client_cache();
        let default_proxy = {
            let state = self.orbot_state.read();
            format!("socks5h://{}:{}", state.host, state.port)
        };
        self.rebuild_orbot_pools_for_proxy(&default_proxy, None, None, None)?;
        self.rebuild_direct_pools();
        info!("Rebuilt network client pools after Orbot toggle (enabled={enabled})");
        Ok(())
    }

    pub fn apply_settings(&self, settings: &AppSettings) -> Result<(), NetworkError> {
        let prev_enabled = self
            .orbot_enabled
            .swap(settings.orbot_enabled, Ordering::AcqRel);
        let toggled = prev_enabled != settings.orbot_enabled;
        self.quic_enabled
            .store(settings.quic_enabled, Ordering::Release);
        if settings.quic_enabled {
            let mut ep = self.quic_endpoint.write();
            if ep.is_none() {
                *ep = Self::create_quic_endpoint();
            }
        } else {
            *self.quic_endpoint.write() = None;
        }

        let endpoint_changed = {
            let state = self.orbot_state.read();
            state.host != settings.orbot_socks_host
                || state.port != settings.orbot_socks_port
                || state.http_port != settings.orbot_http_port
        };

        if endpoint_changed || toggled {
            if endpoint_changed {
                TOR_SOCKS_AUTH_REJECTED.store(false, Ordering::Release);
            }
            invalidate_tor_http1_client_cache();
            let target_proxy = format!(
                "socks5h://{}:{}",
                settings.orbot_socks_host, settings.orbot_socks_port
            );
            self.rebuild_orbot_pools_for_proxy(
                &target_proxy,
                Some(settings.orbot_socks_host.clone()),
                Some(settings.orbot_socks_port),
                Some(settings.orbot_http_port),
            )?;
            if toggled {
                self.rebuild_direct_pools();
            }
            info!(
                "Reconfigured Orbot HTTP/1.1 proxy pool (enabled={}, default={target_proxy}, http_fallback=127.0.0.1:{})",
                settings.orbot_enabled, settings.orbot_http_port
            );
        }
        Ok(())
    }

    fn rebind_quic_safely(&self, network_type: NetworkType, gen: u64) {
        if tokio::runtime::Handle::try_current().is_err() {
            return;
        }
        let _ = catch_unwind(AssertUnwindSafe(|| {
            if let Some(endpoint) = self.quic_endpoint.read().as_ref() {
                match bind_quic_udp_socket() {
                    Ok(new_socket) => {
                        if let Err(err) = endpoint.rebind(new_socket) {
                            warn!(
                                "QUIC endpoint rebind warning (gen={gen}): {}",
                                format_error_chain(&err)
                            );
                        } else {
                            info!(
                                "QUIC connection migration rebind succeeded (type={network_type:?}, gen={gen})"
                            );
                        }
                    }
                    Err(err) => warn!(
                        "Failed to bind fresh UDP socket for QUIC migration: {}",
                        format_error_chain(&err)
                    ),
                }
            } else if self.quic_enabled.load(Ordering::Acquire) {
                if let Some(new_ep) = Self::create_quic_endpoint() {
                    *self.quic_endpoint.write() = Some(new_ep);
                }
            }
        }));
    }

    /// Rebinds QUIC and refreshes idle HTTP client pools across Wi-Fi <-> Cellular handoffs
    /// while strictly preserving the active Orbot Tor proxy state (never resets to direct).
    /// Serialized via `rebind_lock` with a monotonic generation guard so older generations can
    /// never overwrite newer ones, and duplicate same-`NetworkType` rebinds within `500ms`
    /// (with unchanged Orbot config) are coalesced into one clean rebuild.
    pub fn rebind_network(&self, network_type: NetworkType) -> u64 {
        let candidate_gen = self.network_generation.fetch_add(1, Ordering::AcqRel) + 1;
        let orbot_enabled = self.orbot_enabled.load(Ordering::Acquire);
        let active_proxy = self.orbot_state.read().active_proxy_url.clone();

        let mut rebind_guard = self.rebind_lock.lock();
        let latest_committed = rebind_guard.latest_gen;
        if candidate_gen < latest_committed {
            debug!(
                "Skipping stale network rebind gen={} < latest={}",
                candidate_gen, latest_committed
            );
            return latest_committed;
        }

        let latest_assigned = self.network_generation.load(Ordering::Acquire);
        if candidate_gen < latest_assigned {
            debug!(
                "Skipping stale network rebind gen={} < latest={}",
                candidate_gen, latest_assigned
            );
            return latest_assigned;
        }

        // Cold boot: Android reports `Unknown` just before the real capability callback. The
        // clients are brand new, so record the generation without rebuilding or waking workers.
        if network_type == NetworkType::Unknown
            && rebind_guard.last_network_type == NetworkType::Unknown
            && rebind_guard.last_rebind_instant.is_none()
            && !orbot_enabled
        {
            rebind_guard.latest_gen = candidate_gen;
            debug!("Skipping cold-start rebind for NetworkType::Unknown (gen={candidate_gen})");
            return candidate_gen;
        }

        let now = Instant::now();
        let orbot_unchanged = rebind_guard.last_orbot_enabled == orbot_enabled
            && rebind_guard.last_orbot_proxy_url == active_proxy;
        let within_coalesce_window = rebind_guard
            .last_rebind_instant
            .is_some_and(|prev| now.duration_since(prev) < NETWORK_REBIND_COALESCE_WINDOW);
        if rebind_guard.last_network_type == network_type
            && orbot_unchanged
            && within_coalesce_window
        {
            debug!(
                "Coalescing redundant network rebind (type={network_type:?}, gen={candidate_gen}, latest={latest_committed})"
            );
            return latest_committed;
        }

        *self.network_type.write() = network_type;
        self.rebind_quic_safely(network_type, candidate_gen);
        self.rebuild_direct_pools();

        // Preserve active Orbot proxy routing across network transitions instead of falling back
        // to unproxied direct clients.
        if orbot_enabled {
            invalidate_tor_http1_client_cache();
            if let Err(err) = self.rebuild_orbot_pools_for_proxy(&active_proxy, None, None, None) {
                warn!(
                    "Failed to refresh Orbot pool during network rebind ({active_proxy}): {}",
                    format_error_chain(&err)
                );
            } else {
                info!(
                    "Preserved Orbot proxy routing across network rebind ({active_proxy}, gen={candidate_gen})"
                );
            }
        }

        rebind_guard.latest_gen = candidate_gen;
        rebind_guard.last_network_type = network_type;
        rebind_guard.last_rebind_instant = Some(now);
        rebind_guard.last_orbot_enabled = orbot_enabled;
        rebind_guard.last_orbot_proxy_url = active_proxy;
        drop(rebind_guard);

        let _ = self.migration_tx.send(candidate_gen);
        self.network_recovery_notify.notify_waiters();
        candidate_gen
    }

    /// Invoked from Android's `ConnectivityManager.NetworkCallback` on Wi-Fi <-> Cellular
    /// handoffs. Rebinds the QUIC UDP socket for seamless HTTP/3 connection migration without
    /// terminating in-flight transfers, refreshes idle TCP pools while preserving Orbot routing,
    /// and signals waiting workers via watch channel + `Notify`.
    pub fn notify_network_changed(&self, network_type: NetworkType) -> u64 {
        self.rebind_network(network_type)
    }

    /// Invoked from Android's `ConnectivityManager.NetworkCallback.onAvailable`.
    /// Never panics even if no active download tasks or Tokio reactor handles are waiting.
    pub fn notify_network_available(&self) -> u64 {
        let current_type = *self.network_type.read();
        self.rebind_network(current_type)
    }

    pub fn subscribe_network_changes(&self) -> watch::Receiver<u64> {
        self.migration_tx.subscribe()
    }

    pub fn network_recovery_notifier(&self) -> Arc<Notify> {
        Arc::clone(&self.network_recovery_notify)
    }

    pub fn network_generation(&self) -> u64 {
        self.network_generation.load(Ordering::Acquire)
    }

    pub fn network_type(&self) -> NetworkType {
        *self.network_type.read()
    }

    pub fn is_orbot_enabled(&self) -> bool {
        self.orbot_enabled.load(Ordering::Acquire)
    }

    pub fn is_quic_available(&self) -> bool {
        self.quic_enabled.load(Ordering::Acquire) && self.quic_endpoint.read().is_some()
    }

    /// Checks whether Orbot is actively accepting TCP connections on `127.0.0.1:9050`
    /// (`socks5h://`), `127.0.0.1:8118` (`http://`), or configured host/ports within 250ms.
    pub fn is_orbot_reachable(&self) -> bool {
        let default_socks = SocketAddr::from(([127, 0, 0, 1], ORBOT_DEFAULT_SOCKS_PORT));
        if TcpStream::connect_timeout(&default_socks, ORBOT_PORT_PROBE_TIMEOUT).is_ok() {
            return true;
        }
        let default_http = SocketAddr::from(([127, 0, 0, 1], ORBOT_DEFAULT_HTTP_PORT));
        if TcpStream::connect_timeout(&default_http, ORBOT_PORT_PROBE_TIMEOUT).is_ok() {
            return true;
        }

        let (host, port, http_port) = {
            let state = self.orbot_state.read();
            (state.host.clone(), state.port, state.http_port)
        };
        let clean_host = host.trim();
        if clean_host.is_empty() {
            return false;
        }
        for candidate_port in [port, http_port] {
            if candidate_port == 0 {
                continue;
            }
            if clean_host == "127.0.0.1"
                && (candidate_port == ORBOT_DEFAULT_SOCKS_PORT
                    || candidate_port == ORBOT_DEFAULT_HTTP_PORT)
            {
                continue;
            }
            if let Ok(addrs) = (clean_host, candidate_port).to_socket_addrs() {
                for addr in addrs {
                    if TcpStream::connect_timeout(&addr, ORBOT_PORT_PROBE_TIMEOUT).is_ok() {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Direct pooled clearnet HTTP/2 + HTTP/3 client bypassing Tor.
    pub fn clearnet_client(&self) -> Client {
        self.direct_client.read().clone()
    }

    /// Direct pooled clearnet multi-socket HTTP/1.1 client bypassing Tor, used by tasks pinned
    /// to clearnet even if global Orbot is toggled ON mid-download.
    pub fn direct_multisocket_http1_client(&self) -> Client {
        self.multisocket_direct_client.read().clone()
    }

    /// Direct unpooled single-socket HTTP/1.1 client bypassing Tor, used when retrying a task
    /// pinned to clearnet even if global Orbot is toggled ON mid-download.
    pub fn direct_fresh_single_socket_client(&self) -> Result<Client, NetworkError> {
        build_fresh_single_socket_client_for_proxy(None)
    }

    /// Shared warm clearnet probe client (`pool_max_idle_per_host(32)`, `tcp_nodelay(true)`).
    pub fn clearnet_probe_client(&self) -> Client {
        self.clearnet_probe_client.read().clone()
    }

    /// Shared warm Tor HTTP/1.1 probe client (`pool_max_idle_per_host(32)`, `tcp_nodelay(true)`).
    pub fn tor_probe_client(&self) -> Client {
        self.orbot_state.read().probe_client.clone()
    }

    /// Selects the warm pooled probe client for `url_str` with strict `.onion` routing isolation:
    /// - `.onion` URLs ALWAYS route through `tor_probe_client()` (never clearnet).
    /// - Clearnet URLs route through `tor_probe_client()` when Orbot is enabled, or
    ///   `clearnet_probe_client()` when Orbot is off.
    pub fn probe_client_for_url(&self, url_str: &str) -> Result<Client, NetworkError> {
        if is_onion_url(url_str) || self.orbot_enabled.load(Ordering::Acquire) {
            return Ok(self.tor_probe_client());
        }
        Ok(self.clearnet_probe_client())
    }

    /// Returns the currently active Orbot proxy host and port for diagnostics.
    pub fn orbot_proxy_endpoint(&self) -> (String, u16) {
        let state = self.orbot_state.read();
        if let Ok(parsed) = Url::parse(&state.active_proxy_url) {
            if let (Some(h), Some(p)) = (parsed.host_str(), parsed.port()) {
                return (h.to_string(), p);
            }
        }
        (state.host.clone(), state.port)
    }

    /// Returns the active client for `url_str`:
    /// - Tor-routed requests always receive the HTTP/1.1 Tor client (never HTTP/2 or HTTP/3).
    /// - Clearnet requests receive the pooled HTTP/2 + HTTP/3 ALPN client.
    /// - `.onion` destinations ALWAYS require Orbot so DNS never leaks.
    pub fn client_for_url(&self, url_str: &str) -> Result<Client, NetworkError> {
        let onion = is_onion_url(url_str);
        if self.orbot_enabled.load(Ordering::Acquire) {
            return Ok(self.orbot_state.read().client.clone());
        }
        if onion {
            return Err(NetworkError::OnionRequiresOrbot);
        }
        Ok(self.direct_client.read().clone())
    }

    /// Returns the dedicated True Multi-Socket HTTP/1.1 Accelerator Client so every concurrent
    /// download worker (1..=32) opens its own independent TCP socket & congestion window.
    /// Routes through the active Orbot proxy whenever Tor/Orbot is enabled.
    pub fn multisocket_http1_client(&self, url_str: &str) -> Result<Client, NetworkError> {
        let onion = is_onion_url(url_str);
        if self.orbot_enabled.load(Ordering::Acquire) {
            return Ok(self.orbot_state.read().multisocket_client.clone());
        }
        if onion {
            return Err(NetworkError::OnionRequiresOrbot);
        }
        Ok(self.multisocket_direct_client.read().clone())
    }

    /// Builds a zero-pooling single-socket HTTP/1.1 client for retrying stalled or tarpitted
    /// segments on a brand-new TCP connection (honoring the active Orbot proxy when enabled).
    pub fn fresh_single_socket_client(&self, url_str: &str) -> Result<Client, NetworkError> {
        let onion = is_onion_url(url_str);
        if self.orbot_enabled.load(Ordering::Acquire) {
            let proxy_uri = self.orbot_state.read().active_proxy_url.clone();
            return build_fresh_single_socket_client_for_proxy(Some(&proxy_uri));
        }
        if onion {
            return Err(NetworkError::OnionRequiresOrbot);
        }
        build_fresh_single_socket_client_for_proxy(None)
    }

    /// Fast async Orbot proxy health probe (`1.5s` TCP timeout):
    /// 1. Prefers configured SOCKS5h endpoint (default `127.0.0.1:9050`).
    /// 2. Automatically falls over to HTTP proxy (`127.0.0.1:8118`) if SOCKS5 is unreachable.
    /// 3. Returns `Unavailable` when both are temporarily down (e.g. Orbot restarting).
    pub async fn check_orbot_proxy_health(&self) -> OrbotProxyHealth {
        let (cfg_host, cfg_socks_port, cfg_http_port) = {
            let state = self.orbot_state.read();
            (state.host.clone(), state.port, state.http_port)
        };
        let host = cfg_host.trim().to_string();
        let socks_port = if cfg_socks_port > 0 {
            cfg_socks_port
        } else {
            ORBOT_DEFAULT_SOCKS_PORT
        };
        let http_port = if cfg_http_port > 0 {
            cfg_http_port
        } else {
            ORBOT_DEFAULT_HTTP_PORT
        };

        if !host.is_empty() && probe_tcp_endpoint(&host, socks_port, ORBOT_PORT_PROBE_TIMEOUT).await {
            return OrbotProxyHealth::Socks5h {
                host,
                port: socks_port,
                supports_auth: !TOR_SOCKS_AUTH_REJECTED.load(Ordering::Acquire),
            };
        }
        if (host != "127.0.0.1" || socks_port != ORBOT_DEFAULT_SOCKS_PORT)
            && probe_tcp_endpoint("127.0.0.1", ORBOT_DEFAULT_SOCKS_PORT, ORBOT_PORT_PROBE_TIMEOUT)
                .await
        {
            return OrbotProxyHealth::Socks5h {
                host: "127.0.0.1".to_string(),
                port: ORBOT_DEFAULT_SOCKS_PORT,
                supports_auth: !TOR_SOCKS_AUTH_REJECTED.load(Ordering::Acquire),
            };
        }
        if !host.is_empty() && probe_tcp_endpoint(&host, http_port, ORBOT_PORT_PROBE_TIMEOUT).await {
            return OrbotProxyHealth::HttpFallback {
                host,
                port: http_port,
            };
        }
        if (host != "127.0.0.1" || http_port != ORBOT_DEFAULT_HTTP_PORT)
            && probe_tcp_endpoint("127.0.0.1", ORBOT_DEFAULT_HTTP_PORT, ORBOT_PORT_PROBE_TIMEOUT)
                .await
        {
            return OrbotProxyHealth::HttpFallback {
                host: "127.0.0.1".to_string(),
                port: ORBOT_DEFAULT_HTTP_PORT,
            };
        }

        OrbotProxyHealth::Unavailable {
            reason: ORBOT_NOT_RUNNING_ERROR.to_string(),
        }
    }

    /// Returns a dedicated Tor HTTP/1.1 client for `(worker_id, circuit_epoch)` using Tor's
    /// native `IsolateSOCKSAuth` (`socks5h://w{worker_id}_{circuit_epoch}:1@127.0.0.1:9050`) so
    /// each parallel `.onion` worker runs on its own Tor circuit and incrementing `circuit_epoch`
    /// forces Orbot to build a brand-new circuit after a stall or error.
    ///
    /// Automatically falls back to:
    /// - unauthenticated `socks5h://host:port` if the proxy rejects SOCKS5 auth,
    /// - `http://127.0.0.1:8118` if port 9050 is closed,
    /// - `Err(NetworkError::OrbotUnavailable(_))` when both ports are temporarily down.
    pub async fn tor_client_for_worker(
        &self,
        worker_id: usize,
        circuit_epoch: u32,
    ) -> Result<(Client, String), NetworkError> {
        let proxy_url = match self.check_orbot_proxy_health().await {
            OrbotProxyHealth::Socks5h {
                host,
                port,
                supports_auth: true,
            } => format!("socks5h://w{worker_id}_{circuit_epoch}:1@{host}:{port}"),
            OrbotProxyHealth::Socks5h {
                host,
                port,
                supports_auth: false,
            } => format!("socks5h://{host}:{port}"),
            OrbotProxyHealth::HttpFallback { host, port } => format!("http://{host}:{port}"),
            OrbotProxyHealth::Unavailable { reason } => {
                return Err(NetworkError::OrbotUnavailable(reason));
            }
        };

        let client = get_or_build_cached_tor_worker_client(&proxy_url)?;
        // Record unauthenticated base proxy endpoint in OrbotConfigState for diagnostics while
        // keeping per-worker credentials strictly inside the worker LRU cache.
        let diag_proxy = match proxy_url.split_once('@') {
            Some((_, rest)) => {
                if let Some((scheme, _)) = proxy_url.split_once("://") {
                    format!("{scheme}://{rest}")
                } else {
                    proxy_url.clone()
                }
            }
            None => proxy_url.clone(),
        };
        let mut state = self.orbot_state.write();
        if state.active_proxy_url != diag_proxy {
            info!(
                "Active Orbot proxy switched from '{}' to '{}'",
                state.active_proxy_url, diag_proxy
            );
            state.active_proxy_url = diag_proxy;
        }
        drop(state);

        Ok((client, proxy_url))
    }

    /// Builds a zero-pooling single-socket HTTP/1.1 client bound to the explicitly resolved Tor
    /// proxy URI (e.g. `socks5h://127.0.0.1:9050` or fallback `http://127.0.0.1:8118`).
    pub fn fresh_tor_single_socket_client(&self, proxy_url: &str) -> Result<Client, NetworkError> {
        build_fresh_single_socket_client_for_proxy(Some(proxy_url))
    }

    /// Builds a fresh, zero-cookie, unpooled client for clean InnerTube `ANDROID_VR`
    /// `visitor_id` + `player` recovery without reusing stale connection state.
    pub fn fresh_zero_cookie_client(&self, url_str: &str) -> Result<Client, NetworkError> {
        let onion = is_onion_url(url_str);
        let mut builder = Client::builder()
            .use_rustls_tls()
            .pool_max_idle_per_host(0)
            .pool_idle_timeout(None::<Duration>)
            .tcp_nodelay(true)
            .gzip(true)
            .brotli(true)
            .redirect(reqwest::redirect::Policy::limited(12));

        if self.orbot_enabled.load(Ordering::Acquire) {
            let proxy_uri = self.orbot_state.read().active_proxy_url.clone();
            let proxy = Proxy::all(&proxy_uri).map_err(|e| {
                NetworkError::InvalidProxy(format!("{proxy_uri}: {}", format_error_chain(&e)))
            })?;
            builder = builder
                .http1_only()
                .proxy(proxy)
                .connect_timeout(Duration::from_secs(45));
        } else if onion {
            return Err(NetworkError::OnionRequiresOrbot);
        } else {
            builder = builder
                .http2_adaptive_window(true)
                .connect_timeout(Duration::from_secs(15));
        }

        Ok(builder.build()?)
    }

    pub fn build_request_headers(
        &self,
        url_str: &str,
        settings: &AppSettings,
        extra_headers: &HashMap<String, String>,
        range_spec: Option<&str>,
    ) -> HeaderMap {
        let mut headers = HeaderMap::new();

        let ua_str = resolve_user_agent_for_url(url_str, settings);
        if let Ok(ua_val) = HeaderValue::from_str(&ua_str) {
            headers.insert(USER_AGENT, ua_val);
        }

        let effective_ua = extra_headers
            .iter()
            .find(|(k, _)| k.trim().eq_ignore_ascii_case("user-agent"))
            .map(|(_, v)| v.trim())
            .filter(|v| !v.is_empty())
            .unwrap_or(ua_str.as_str());
        if let Some(hints) = resolve_client_hints_for_ua(effective_ua) {
            if let Ok(val) = HeaderValue::from_str(hints.sec_ch_ua) {
                headers.insert(HeaderName::from_static("sec-ch-ua"), val);
            }
            if let Ok(val) = HeaderValue::from_str(hints.sec_ch_ua_mobile) {
                headers.insert(HeaderName::from_static("sec-ch-ua-mobile"), val);
            }
            if let Ok(val) = HeaderValue::from_str(hints.sec_ch_ua_platform) {
                headers.insert(HeaderName::from_static("sec-ch-ua-platform"), val);
            }
        }

        for (k, v) in extra_headers {
            let trimmed_key = k.trim().to_ascii_lowercase();
            let trimmed_val = v.trim();
            if trimmed_key.is_empty()
                || trimmed_val.is_empty()
                || is_poisoned_browser_header_name(&trimmed_key)
            {
                continue;
            }
            if let (Ok(name), Ok(val)) = (
                HeaderName::from_bytes(trimmed_key.as_bytes()),
                HeaderValue::from_str(trimmed_val),
            ) {
                headers.insert(name, val);
            }
        }

        if let Some(range) = range_spec {
            if let Ok(range_val) = HeaderValue::from_str(range) {
                headers.insert(RANGE, range_val);
            }
        }

        headers
    }
}

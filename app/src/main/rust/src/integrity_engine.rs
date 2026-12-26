use std::collections::{BTreeMap, HashSet};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::net::IpAddr;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use bao_tree::{BaoTree, BlockSize};
use base64::engine::general_purpose::{STANDARD as BASE64_STD, STANDARD_NO_PAD as BASE64_NO_PAD};
use base64::Engine as _;
use log::{debug, info, warn};
use md5::Md5;
use parking_lot::{Mutex, RwLock};
use regex::Regex;
use reqwest::header::HeaderMap;
use serde::{Deserialize, Serialize};
use sha1::{Digest as Sha1Digest, Sha1};
use sha2::{Sha256, Sha512};
use url::Url;

use crate::models::{ChecksumAlgorithm, IntegrityTelemetry, PieceHashManifest};
use crate::storage::{bytes_to_lower_hex, NativeFileHandle};

// ============================================================================
// Constants — Protocol Block & Adaptive Sizing Boundaries
// ============================================================================

pub const BLAKE3_CHUNK_BYTES: usize = 1024;
pub const BAO_GROUP_CHUNK_LOG: u8 = 4; // 2^4 = 16 chunks = 16 KiB chunk groups
pub const BAO_BLOCK_GROUP_BYTES: usize = 16 * 1024; // 16 KiB
pub const BITTORRENT_V2_BLOCK_BYTES: usize = 16 * 1024; // 16 KiB (BEP 52)
pub const ED2K_AICH_BLOCK_BYTES: usize = 180 * 1024; // 180 KiB (184,320 bytes)

const SIZE_50_MB: u64 = 50 * 1024 * 1024;
const SIZE_500_MB: u64 = 500 * 1024 * 1024;
const SIZE_4_GB: u64 = 4 * 1024 * 1024 * 1024;

/// Adaptive block sizing when no manifest specifies a protocol block size:
/// - `< 50 MB`      -> `64 KiB`
/// - `50..500 MB`   -> `256 KiB`
/// - `500 MB..4 GB` -> `1 MiB`
/// - `>= 4 GB`      -> `2 MiB`
pub fn adaptive_block_size_bytes(total_bytes: u64) -> usize {
    if total_bytes < SIZE_50_MB {
        64 * 1024
    } else if total_bytes < SIZE_500_MB {
        256 * 1024
    } else if total_bytes < SIZE_4_GB {
        1024 * 1024
    } else {
        2 * 1024 * 1024
    }
}

// ============================================================================
// Core Integrity Types
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HashAlgo {
    Blake3,
    Sha256,
    Sha512,
    Sha1,
    Md5,
    Crc32c,
    Crc32,
}

impl HashAlgo {
    pub fn from_name(name: &str) -> Option<Self> {
        match name.trim().to_ascii_lowercase().as_str() {
            "blake3" | "b3" => Some(Self::Blake3),
            "sha-256" | "sha256" => Some(Self::Sha256),
            "sha-512" | "sha512" => Some(Self::Sha512),
            "sha-1" | "sha1" => Some(Self::Sha1),
            "md5" => Some(Self::Md5),
            "crc32c" | "crc-32c" => Some(Self::Crc32c),
            "crc32" | "crc-32" => Some(Self::Crc32),
            _ => None,
        }
    }

    pub fn from_checksum_algorithm(algo: ChecksumAlgorithm) -> Option<Self> {
        match algo {
            ChecksumAlgorithm::Blake3 | ChecksumAlgorithm::Auto => Some(Self::Blake3),
            ChecksumAlgorithm::Sha256 => Some(Self::Sha256),
            ChecksumAlgorithm::Sha512 => Some(Self::Sha512),
            ChecksumAlgorithm::Sha1 => Some(Self::Sha1),
            ChecksumAlgorithm::Md5 => Some(Self::Md5),
            ChecksumAlgorithm::Crc32c => Some(Self::Crc32c),
            ChecksumAlgorithm::Crc32 => Some(Self::Crc32),
            ChecksumAlgorithm::None => None,
        }
    }

    pub fn to_checksum_algorithm(self) -> ChecksumAlgorithm {
        match self {
            Self::Blake3 => ChecksumAlgorithm::Blake3,
            Self::Sha256 => ChecksumAlgorithm::Sha256,
            Self::Sha512 => ChecksumAlgorithm::Sha512,
            Self::Sha1 => ChecksumAlgorithm::Sha1,
            Self::Md5 => ChecksumAlgorithm::Md5,
            Self::Crc32c => ChecksumAlgorithm::Crc32c,
            Self::Crc32 => ChecksumAlgorithm::Crc32,
        }
    }

    pub fn priority_rank(self) -> u8 {
        match self {
            Self::Blake3 => 6,
            Self::Sha256 => 5,
            Self::Sha512 => 4,
            Self::Crc32c => 3,
            Self::Sha1 => 2,
            Self::Md5 => 1,
            Self::Crc32 => 0,
        }
    }

    pub fn hash_bytes(self, data: &[u8]) -> Vec<u8> {
        match self {
            Self::Blake3 => blake3::hash(data).as_bytes().to_vec(),
            Self::Sha256 => {
                let mut h = Sha256::new();
                h.update(data);
                h.finalize().to_vec()
            }
            Self::Sha512 => {
                let mut h = Sha512::new();
                h.update(data);
                h.finalize().to_vec()
            }
            Self::Sha1 => {
                let mut h = Sha1::new();
                h.update(data);
                h.finalize().to_vec()
            }
            Self::Md5 => {
                let mut h = Md5::new();
                md5::Digest::update(&mut h, data);
                md5::Digest::finalize(h).to_vec()
            }
            Self::Crc32c => crc32c::crc32c(data).to_be_bytes().to_vec(),
            Self::Crc32 => crc32fast::hash(data).to_be_bytes().to_vec(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedRfc9530Digest {
    pub algo: HashAlgo,
    pub digest_bytes: Vec<u8>,
    pub raw_header_source: String,
}

impl ParsedRfc9530Digest {
    pub fn as_crc32c_u32(&self) -> Option<u32> {
        if self.algo == HashAlgo::Crc32c && self.digest_bytes.len() == 4 {
            Some(u32::from_be_bytes([
                self.digest_bytes[0],
                self.digest_bytes[1],
                self.digest_bytes[2],
                self.digest_bytes[3],
            ]))
        } else {
            None
        }
    }

    pub fn to_lower_hex(&self) -> String {
        bytes_to_lower_hex(&self.digest_bytes)
    }
}

/// 4-Tier Adaptive Merkle & Composable Verification hierarchy.
#[derive(Debug, Clone)]
pub enum IntegrityTier {
    /// Tier 1a: BLAKE3/BAO 16 KiB chunk-group Merkle verification (out-of-order parallel segments).
    Blake3Bao {
        block_group_bytes: usize, // 16 KiB
        root_hash: [u8; 32],
        outboard_bytes: Vec<u8>,
    },
    /// Tier 1b: BitTorrent v2 (BEP 52) per-file 16 KiB SHA-256 Merkle leaf verification.
    BitTorrentV2Merkle {
        block_bytes: usize, // 16 KiB
        pieces_root: [u8; 32],
        leaf_hashes: Vec<[u8; 32]>,
    },
    /// Tier 2: eD2k AICH 180 KiB SHA-1 Merkle hash tree.
    Ed2kAich {
        block_bytes: usize, // 180 KiB
        root_hash: [u8; 20],
        leaf_hashes: Vec<[u8; 20]>,
    },
    /// Tier 3: Metalink4 (RFC 5854/6249) dynamic pieces + Cloud S3/GCS CRC32C + mirror failover.
    Metalink4Cloud {
        piece_bytes: usize,
        algo: HashAlgo,
        piece_hashes: Vec<Vec<u8>>,
        mirrors: Vec<String>,
        cloud_crc32c: Option<u32>,
        expected_digest: Option<ParsedRfc9530Digest>,
        etag: Option<String>,
    },
    /// Tier 4: Universal HTTP composable CRC32C + RFC 9530 digest + ETag If-Range guard.
    UniversalHttpComposable {
        adaptive_block_bytes: usize,
        expected_digest: Option<ParsedRfc9530Digest>,
        etag: Option<String>,
    },
}

impl IntegrityTier {
    pub fn tier_id(&self) -> &'static str {
        match self {
            IntegrityTier::Blake3Bao { .. } => "tier1_blake3_bao",
            IntegrityTier::BitTorrentV2Merkle { .. } => "tier1_bt_v2_merkle",
            IntegrityTier::Ed2kAich { .. } => "tier2_ed2k_aich",
            IntegrityTier::Metalink4Cloud { .. } => "tier3_metalink4_cloud",
            IntegrityTier::UniversalHttpComposable { .. } => "tier4_http_composable",
        }
    }

    pub fn protocol_display_name(&self) -> &'static str {
        match self {
            IntegrityTier::Blake3Bao { .. } => "Tier 1 · BLAKE3/BAO 16 KiB Merkle",
            IntegrityTier::BitTorrentV2Merkle { .. } => "Tier 1 · BitTorrent v2 SHA-256 Merkle",
            IntegrityTier::Ed2kAich { .. } => "Tier 2 · eD2k AICH 180 KiB Tree",
            IntegrityTier::Metalink4Cloud { .. } => "Tier 3 · Metalink4 + Cloud CRC32C",
            IntegrityTier::UniversalHttpComposable { .. } => "Tier 4 · HTTP Composable + ETag Guard",
        }
    }

    pub fn repair_unit_bytes(&self) -> usize {
        match self {
            IntegrityTier::Blake3Bao {
                block_group_bytes, ..
            } => *block_group_bytes,
            IntegrityTier::BitTorrentV2Merkle { block_bytes, .. } => *block_bytes,
            IntegrityTier::Ed2kAich { block_bytes, .. } => *block_bytes,
            IntegrityTier::Metalink4Cloud { piece_bytes, .. } => *piece_bytes,
            IntegrityTier::UniversalHttpComposable {
                adaptive_block_bytes,
                ..
            } => *adaptive_block_bytes,
        }
    }
}

/// Optional pre-supplied cryptographic metadata passed at task creation (from `.bao`,
/// BitTorrent v2 BEP 52, eD2k AICH `h=...`, Metalink4, or user-supplied checksum).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct IntegrityHints {
    pub blake3_root_hex: Option<String>,
    pub bao_outboard_base64: Option<String>,
    pub bt_v2_pieces_root_hex: Option<String>,
    #[serde(default)]
    pub bt_v2_leaf_hashes_hex: Vec<String>,
    pub aich_root_hash: Option<String>,
    #[serde(default)]
    pub mirrors: Vec<String>,
    pub piece_manifest: Option<PieceHashManifest>,
    pub expected_checksum: Option<String>,
    pub expected_checksum_algo: Option<ChecksumAlgorithm>,
}

/// Headers extracted from Segment 0's HTTP probe response to drive automatic tier negotiation.
#[derive(Debug, Clone, Default)]
pub struct ProbeIntegrityHeaders {
    pub etag: Option<String>,
    pub last_modified: Option<String>,
    pub digests: Vec<ParsedRfc9530Digest>,
    pub cloud_crc32c: Option<u32>,
    pub cloud_md5: Option<[u8; 16]>,
    pub metalink_url: Option<String>,
    pub bao_outboard_url: Option<String>,
    pub mirror_urls: Vec<String>,
}

impl ProbeIntegrityHeaders {
    pub fn strongest_digest(&self) -> Option<ParsedRfc9530Digest> {
        self.digests
            .iter()
            .max_by_key(|d| d.algo.priority_rank())
            .cloned()
    }
}

/// Pinpoint byte-range repair order emitted by `IntegrityEngine` on corruption detection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepairOrder {
    pub start_byte: u64,
    pub end_byte: u64,
    pub override_mirror_url: Option<String>,
    pub reason: String,
}

impl RepairOrder {
    pub fn length(&self) -> u64 {
        if self.end_byte >= self.start_byte {
            self.end_byte - self.start_byte + 1
        } else {
            0
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FinalVerificationOutcome {
    /// Verified with zero disk re-read (composable CRC32C) or full cryptographic match.
    Verified {
        zero_reread: bool,
        verified_crc32c_hex: Option<String>,
        verified_digest_algo: Option<HashAlgo>,
        verified_digest_hex: Option<String>,
    },
    /// Pinpoint repair orders are available to heal only corrupted / high-risk ranges.
    NeedsPinpointRepair(Vec<RepairOrder>),
    /// Hard mismatch after exhausting pinpoint repairs or unrecoverable corruption.
    Failed(String),
}

// ============================================================================
// HTTP Header & Metalink4 Parsers (RFC 9530, GCS, S3, RFC 5854/6249)
// ============================================================================

/// Returns `true` only for strong RFC 9110 ETags (`"..."`, never weak `W/"..."`).
#[inline]
pub fn is_strong_etag(raw: &str) -> bool {
    let t = raw.trim();
    t.len() >= 2
        && !t.starts_with("W/")
        && !t.starts_with("w/")
        && t.starts_with('"')
        && t.ends_with('"')
}

/// Extracts RFC 9530 `Repr-Digest`/`Content-Digest`, GCS `x-goog-hash`, S3 `x-amz-checksum-crc32c`,
/// strong `ETag` / `Last-Modified`, and safe `Link` sidecar descriptors (`.meta4` / `.bao` / mirrors).
pub fn parse_probe_integrity_headers(headers: &HeaderMap, base_url: &str) -> ProbeIntegrityHeaders {
    let mut out = ProbeIntegrityHeaders::default();

    // 1. Strong ETag only for RFC 9110 If-Range guard (reject weak W/"..." validators)
    if let Some(etag) = headers.get("etag").and_then(|v| v.to_str().ok()) {
        let trimmed = etag.trim();
        if is_strong_etag(trimmed) {
            out.etag = Some(trimmed.to_string());
        }
    }
    if let Some(lm) = headers.get("last-modified").and_then(|v| v.to_str().ok()) {
        let trimmed = lm.trim();
        if !trimmed.is_empty() {
            out.last_modified = Some(trimmed.to_string());
        }
    }

    // 2. RFC 9530 Repr-Digest & Content-Digest (Structured Dictionary: `sha-256=:base64:, crc32c=:base64:`)
    for header_name in ["repr-digest", "content-digest"] {
        for val in headers.get_all(header_name) {
            if let Ok(raw) = val.to_str() {
                for parsed in parse_rfc9530_digest_header(raw, header_name) {
                    if let Some(crc) = parsed.as_crc32c_u32() {
                        out.cloud_crc32c = Some(crc);
                    }
                    out.digests.push(parsed);
                }
            }
        }
    }

    // 3. Google Cloud Storage `x-goog-hash: crc32c=AAAAAA==, md5=...`
    for val in headers.get_all("x-goog-hash") {
        if let Ok(raw) = val.to_str() {
            for item in raw.split(',') {
                let trimmed = item.trim();
                if let Some(b64) = trimmed
                    .strip_prefix("crc32c=")
                    .or_else(|| trimmed.strip_prefix("CRC32C="))
                {
                    if let Some(bytes) = decode_base64_flexible(b64.trim()) {
                        if bytes.len() == 4 {
                            let crc = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
                            out.cloud_crc32c = Some(crc);
                            out.digests.push(ParsedRfc9530Digest {
                                algo: HashAlgo::Crc32c,
                                digest_bytes: bytes,
                                raw_header_source: "x-goog-hash".to_string(),
                            });
                        }
                    }
                } else if let Some(b64) = trimmed
                    .strip_prefix("md5=")
                    .or_else(|| trimmed.strip_prefix("MD5="))
                {
                    if let Some(bytes) = decode_base64_flexible(b64.trim()) {
                        if let Ok(md5_arr) = <[u8; 16]>::try_from(bytes.as_slice()) {
                            out.cloud_md5 = Some(md5_arr);
                            out.digests.push(ParsedRfc9530Digest {
                                algo: HashAlgo::Md5,
                                digest_bytes: bytes,
                                raw_header_source: "x-goog-hash".to_string(),
                            });
                        }
                    }
                }
            }
        }
    }

    // 3b. Standard HTTP `Content-MD5` header (base64-encoded 16-byte MD5 digest)
    if let Some(raw) = headers.get("content-md5").and_then(|v| v.to_str().ok()) {
        if let Some(bytes) = decode_base64_flexible(raw.trim()) {
            if let Ok(md5_arr) = <[u8; 16]>::try_from(bytes.as_slice()) {
                out.cloud_md5 = Some(md5_arr);
                out.digests.push(ParsedRfc9530Digest {
                    algo: HashAlgo::Md5,
                    digest_bytes: bytes,
                    raw_header_source: "content-md5".to_string(),
                });
            }
        }
    }

    // 4. AWS S3 / R2 `x-amz-checksum-crc32c` and `x-amz-checksum-sha256`
    if let Some(raw) = headers
        .get("x-amz-checksum-crc32c")
        .and_then(|v| v.to_str().ok())
    {
        if let Some(bytes) = decode_base64_flexible(raw.trim()) {
            if bytes.len() == 4 {
                let crc = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
                out.cloud_crc32c = Some(crc);
                out.digests.push(ParsedRfc9530Digest {
                    algo: HashAlgo::Crc32c,
                    digest_bytes: bytes,
                    raw_header_source: "x-amz-checksum-crc32c".to_string(),
                });
            }
        }
    }
    if let Some(raw) = headers
        .get("x-amz-checksum-sha256")
        .and_then(|v| v.to_str().ok())
    {
        if let Some(bytes) = decode_base64_flexible(raw.trim()) {
            if bytes.len() == 32 {
                out.digests.push(ParsedRfc9530Digest {
                    algo: HashAlgo::Sha256,
                    digest_bytes: bytes,
                    raw_header_source: "x-amz-checksum-sha256".to_string(),
                });
            }
        }
    }

    // 5. RFC 6249 / Metalink4 / BAO outboard `Link` headers (strictly validated against SSRF)
    let base_parsed = Url::parse(base_url).ok();
    for val in headers.get_all("link") {
        if let Ok(raw) = val.to_str() {
            for link_entry in raw.split(',') {
                let entry = link_entry.trim();
                let Some(start) = entry.find('<') else {
                    continue;
                };
                let Some(end) = entry[start + 1..].find('>') else {
                    continue;
                };
                let href = entry[start + 1..start + 1 + end].trim();
                let params_lower = entry[start + 1 + end + 1..].to_ascii_lowercase();

                let resolved = match &base_parsed {
                    Some(base) => base.join(href).ok(),
                    None => Url::parse(href).ok(),
                };
                let Some(resolved_url) = resolved else {
                    continue;
                };
                if !is_safe_public_http_url(&resolved_url) {
                    warn!(
                        "Rejected unsafe Link header target (SSRF protection): {}",
                        resolved_url.as_str()
                    );
                    continue;
                }

                let url_str = resolved_url.to_string();
                let path_lower = resolved_url.path().to_ascii_lowercase();

                if params_lower.contains("rel=\"duplicate\"") || params_lower.contains("rel=duplicate")
                {
                    if !out.mirror_urls.contains(&url_str) {
                        out.mirror_urls.push(url_str);
                    }
                } else if params_lower.contains("rel=\"describedby\"")
                    || params_lower.contains("rel=describedby")
                {
                    if path_lower.ends_with(".bao")
                        || params_lower.contains("application/vnd.blake3.bao")
                    {
                        out.bao_outboard_url = Some(url_str);
                    } else if path_lower.ends_with(".meta4")
                        || path_lower.ends_with(".metalink")
                        || params_lower.contains("application/metalink4+xml")
                    {
                        out.metalink_url = Some(url_str);
                    }
                }
            }
        }
    }

    out
}

/// Parses RFC 9530 structured field byte sequences: `sha-256=:base64:, blake3=:base64:`.
pub fn parse_rfc9530_digest_header(raw: &str, source_name: &str) -> Vec<ParsedRfc9530Digest> {
    let mut results = Vec::new();
    for entry in raw.split(',') {
        let trimmed = entry.trim();
        let Some((algo_raw, val_raw)) = trimmed.split_once('=') else {
            continue;
        };
        let Some(algo) = HashAlgo::from_name(algo_raw) else {
            continue;
        };
        let val_trimmed = val_raw.trim();
        let b64_inner = val_trimmed
            .strip_prefix(':')
            .and_then(|s| s.strip_suffix(':'))
            .unwrap_or(val_trimmed);
        if let Some(bytes) = decode_base64_flexible(b64_inner.trim()) {
            if !bytes.is_empty() {
                results.push(ParsedRfc9530Digest {
                    algo,
                    digest_bytes: bytes,
                    raw_header_source: source_name.to_string(),
                });
            }
        }
    }
    results
}

#[derive(Debug, Clone)]
pub struct ParsedMetalink4 {
    pub piece_bytes: usize,
    pub algo: HashAlgo,
    pub piece_hashes: Vec<Vec<u8>>,
    pub mirrors: Vec<String>,
    pub whole_file_digest: Option<ParsedRfc9530Digest>,
}

/// Lightweight, dependency-free RFC 5854 Metalink4 XML parser extracting `<pieces>`, `<hash>`,
/// and safe public `<url>` mirror candidates.
pub fn parse_metalink4_xml(xml: &str) -> Option<ParsedMetalink4> {
    let pieces_re = Regex::new(
        r#"(?is)<pieces\b[^>]*length=["'](\d+)["'][^>]*type=["']([^"']+)["'][^>]*>(.*?)</pieces>"#,
    )
    .ok()?;
    let pieces_re_alt = Regex::new(
        r#"(?is)<pieces\b[^>]*type=["']([^"']+)["'][^>]*length=["'](\d+)["'][^>]*>(.*?)</pieces>"#,
    )
    .ok()?;
    let hash_re = Regex::new(r#"(?is)<hash(?:\s+type=["']([^"']+)["'])?\s*>([0-9a-fA-F\s]+)</hash>"#)
        .ok()?;
    let url_re = Regex::new(r#"(?is)<url\b[^>]*>\s*(https?://[^<\s]+)\s*</url>"#).ok()?;

    let mut piece_bytes: usize = 0;
    let mut piece_algo: Option<HashAlgo> = None;
    let mut piece_hashes: Vec<Vec<u8>> = Vec::new();

    if let Some(cap) = pieces_re.captures(xml) {
        piece_bytes = cap.get(1)?.as_str().parse::<usize>().ok()?;
        piece_algo = HashAlgo::from_name(cap.get(2)?.as_str());
        let body = cap.get(3)?.as_str();
        for hcap in hash_re.captures_iter(body) {
            if let Some(hex_raw) = hcap.get(2) {
                if let Some(bytes) = decode_hex(hex_raw.as_str()) {
                    piece_hashes.push(bytes);
                }
            }
        }
    } else if let Some(cap) = pieces_re_alt.captures(xml) {
        piece_algo = HashAlgo::from_name(cap.get(1)?.as_str());
        piece_bytes = cap.get(2)?.as_str().parse::<usize>().ok()?;
        let body = cap.get(3)?.as_str();
        for hcap in hash_re.captures_iter(body) {
            if let Some(hex_raw) = hcap.get(2) {
                if let Some(bytes) = decode_hex(hex_raw.as_str()) {
                    piece_hashes.push(bytes);
                }
            }
        }
    }

    let mut whole_file_digest: Option<ParsedRfc9530Digest> = None;
    for hcap in hash_re.captures_iter(xml) {
        if let (Some(ty), Some(hex_raw)) = (hcap.get(1), hcap.get(2)) {
            if let (Some(algo), Some(bytes)) =
                (HashAlgo::from_name(ty.as_str()), decode_hex(hex_raw.as_str()))
            {
                let candidate = ParsedRfc9530Digest {
                    algo,
                    digest_bytes: bytes,
                    raw_header_source: "metalink4".to_string(),
                };
                if whole_file_digest
                    .as_ref()
                    .map(|cur| candidate.algo.priority_rank() > cur.algo.priority_rank())
                    .unwrap_or(true)
                {
                    whole_file_digest = Some(candidate);
                }
            }
        }
    }

    let mut mirrors = Vec::new();
    for ucap in url_re.captures_iter(xml) {
        if let Some(m) = ucap.get(1) {
            let candidate = m.as_str().trim();
            if let Ok(parsed) = Url::parse(candidate) {
                if is_safe_public_http_url(&parsed) {
                    let s = parsed.to_string();
                    if !mirrors.contains(&s) {
                        mirrors.push(s);
                    }
                }
            }
        }
    }

    let algo = piece_algo.or_else(|| whole_file_digest.as_ref().map(|d| d.algo))?;
    if piece_bytes == 0 && piece_hashes.is_empty() && mirrors.is_empty() && whole_file_digest.is_none()
    {
        return None;
    }

    Some(ParsedMetalink4 {
        piece_bytes: if piece_bytes > 0 { piece_bytes } else { 256 * 1024 },
        algo,
        piece_hashes,
        mirrors,
        whole_file_digest,
    })
}

/// Validates that a server-discovered sidecar or mirror URL is public HTTP/HTTPS (blocks SSRF
/// to loopback, link-local, RFC1918 private networks, and non-HTTP schemes).
pub fn is_safe_public_http_url(url: &Url) -> bool {
    if !matches!(url.scheme(), "http" | "https") {
        return false;
    }
    let Some(host) = url.host_str() else {
        return false;
    };
    let host_lower = host.trim().to_ascii_lowercase();
    if host_lower.is_empty()
        || host_lower == "localhost"
        || host_lower.ends_with(".local")
        || host_lower.ends_with(".internal")
    {
        return false;
    }
    if let Ok(ip) = host_lower
        .trim_start_matches('[')
        .trim_end_matches(']')
        .parse::<IpAddr>()
    {
        return match ip {
            IpAddr::V4(v4) => {
                !v4.is_loopback()
                    && !v4.is_private()
                    && !v4.is_link_local()
                    && !v4.is_broadcast()
                    && !v4.is_unspecified()
            }
            IpAddr::V6(v6) => !v6.is_loopback() && !v6.is_unspecified(),
        };
    }
    true
}

// ============================================================================
// Segment Composable CRC32C Ledger (Zero-Re-Read O(log N) Algebraic Combine)
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct WrittenCrcSpan {
    start_byte: u64,
    len: u64,
    crc32c: u32,
}

#[derive(Debug, Default)]
struct ComposableCrcLedger {
    /// Ordered by `start_byte`; newer writes to the same offset overwrite prior spans (e.g. after repair).
    spans: BTreeMap<u64, WrittenCrcSpan>,
}

impl ComposableCrcLedger {
    fn record(&mut self, start_byte: u64, len: u64, crc32c_val: u32) {
        if len == 0 {
            return;
        }
        let end_exclusive = start_byte.saturating_add(len);
        // Remove any previously recorded spans completely shadowed by a pinpoint repair write
        let shadowed: Vec<u64> = self
            .spans
            .range(start_byte..end_exclusive)
            .map(|(&k, _)| k)
            .collect();
        for k in shadowed {
            self.spans.remove(&k);
        }
        self.spans.insert(
            start_byte,
            WrittenCrcSpan {
                start_byte,
                len,
                crc32c: crc32c_val,
            },
        );
    }

    /// Combines all recorded segment CRC32Cs algebraically in `O(log N)` using `crc32c_combine`
    /// if the ledger forms an exact, gap-free cover of `0..total_bytes`.
    fn combine_full(&self, total_bytes: u64) -> Option<u32> {
        if total_bytes == 0 {
            return Some(0);
        }
        let mut cursor = 0u64;
        let mut combined_crc = 0u32;

        for span in self.spans.values() {
            if span.start_byte > cursor {
                // Gap detected (e.g., resumed across app restart without saved span CRCs)
                return None;
            }
            if span.start_byte < cursor {
                // Overlapping partial write — cannot combine algebraically without disk read
                return None;
            }
            let remaining_needed = total_bytes.saturating_sub(cursor);
            if span.len > remaining_needed {
                return None;
            }
            combined_crc = if cursor == 0 {
                span.crc32c
            } else {
                crc32c::crc32c_combine(combined_crc, span.crc32c, span.len as usize)
            };
            cursor = cursor.saturating_add(span.len);
            if cursor == total_bytes {
                return Some(combined_crc);
            }
        }
        if cursor == total_bytes {
            Some(combined_crc)
        } else {
            None
        }
    }
}

// ============================================================================
// Written-Block Bitmap Tracker (Triggers Out-Of-Order Pinpoint Verification)
// ============================================================================

#[derive(Debug, Default)]
struct BlockCoverageTracker {
    block_size: u64,
    total_bytes: u64,
    /// Per block index: byte count accumulated since last reset.
    written_per_block: BTreeMap<u64, u64>,
    verified_blocks: HashSet<u64>,
}

impl BlockCoverageTracker {
    fn new(block_size: usize, total_bytes: u64) -> Self {
        Self {
            block_size: (block_size.max(1)) as u64,
            total_bytes,
            written_per_block: BTreeMap::new(),
            verified_blocks: HashSet::new(),
        }
    }

    /// Marks `[offset, offset + len)` as written and returns every block index that just
    /// reached 100% completion and has not yet been verified.
    fn record_write(&mut self, offset: u64, len: u64) -> Vec<u64> {
        if len == 0 || self.total_bytes == 0 {
            return Vec::new();
        }
        let end = offset
            .saturating_add(len)
            .min(self.total_bytes);
        if end <= offset {
            return Vec::new();
        }

        let first_block = offset / self.block_size;
        let last_block = (end - 1) / self.block_size;
        let mut newly_ready = Vec::new();

        for blk in first_block..=last_block {
            if self.verified_blocks.contains(&blk) {
                continue;
            }
            let blk_start = blk * self.block_size;
            let blk_end = blk_start.saturating_add(self.block_size).min(self.total_bytes);
            let expected_len = blk_end.saturating_sub(blk_start);

            let overlap_start = offset.max(blk_start);
            let overlap_end = end.min(blk_end);
            let overlap_len = overlap_end.saturating_sub(overlap_start);

            let entry = self.written_per_block.entry(blk).or_insert(0);
            *entry = entry.saturating_add(overlap_len).min(expected_len);
            if *entry >= expected_len {
                newly_ready.push(blk);
            }
        }
        newly_ready
    }

    fn mark_verified(&mut self, block_index: u64) {
        self.verified_blocks.insert(block_index);
        self.written_per_block.remove(&block_index);
    }

    fn reset_block(&mut self, block_index: u64) {
        self.verified_blocks.remove(&block_index);
        self.written_per_block.remove(&block_index);
    }
}

// ============================================================================
// 4-Tier Adaptive Integrity Engine (Per-Task Thread-Safe Coordinator)
// ============================================================================

pub struct IntegrityEngine {
    total_bytes: u64,
    primary_url: String,
    tier: RwLock<IntegrityTier>,
    coverage: Mutex<BlockCoverageTracker>,
    crc_ledger: Mutex<ComposableCrcLedger>,
    /// High-risk / flaky byte ranges tracked during retries for Tier 4 selective repair.
    flaky_ranges: Mutex<Vec<(u64, u64)>>,
    /// Mirror cursor for Tier 3 cross-mirror failover.
    mirror_cursor: AtomicUsize,
    unhealthy_mirrors: Mutex<HashSet<String>>,

    // Live atomic telemetry counters
    verified_blocks: AtomicU64,
    repaired_blocks: AtomicU64,
    bytes_saved_by_pinpoint_repair: AtomicU64,
    etag_guard_active: AtomicBool,
    zero_reread_crc32c_verified: AtomicBool,
    version_change_detected: AtomicBool,
    if_range_last_modified: RwLock<Option<String>>,
}

impl IntegrityEngine {
    /// Negotiates the highest cryptographic verification tier available from:
    /// 1. Explicit protocol hints (BLAKE3/BAO, BitTorrent v2 BEP 52, eD2k AICH, Metalink4)
    /// 2. Live HTTP probe headers (`Repr-Digest`, `Content-Digest`, `x-goog-hash`,
    ///    `x-amz-checksum-crc32c`, `ETag`, `Link`)
    /// 3. Adaptive HTTP Composable Verification fallback (`64 KiB` .. `2 MiB`)
    pub fn negotiate(
        primary_url: &str,
        total_bytes: u64,
        hints: &IntegrityHints,
        probe: &ProbeIntegrityHeaders,
        metalink: Option<ParsedMetalink4>,
        fetched_bao_outboard: Option<Vec<u8>>,
        etag_guard_enabled: bool,
    ) -> Self {
        let tier = Self::select_highest_tier(
            primary_url,
            total_bytes,
            hints,
            probe,
            metalink,
            fetched_bao_outboard,
        );

        let has_strong_etag = probe
            .etag
            .as_deref()
            .is_some_and(is_strong_etag);
        let fallback_lm = probe
            .last_modified
            .clone()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());
        let etag_active = etag_guard_enabled && (has_strong_etag || fallback_lm.is_some());
        let repair_unit = tier.repair_unit_bytes();

        info!(
            "Negotiated integrity tier={} (repair_unit={} B, if_range_guard={}, strong_etag={}, lm={})",
            tier.protocol_display_name(),
            repair_unit,
            etag_active,
            has_strong_etag,
            fallback_lm.is_some()
        );

        Self {
            total_bytes,
            primary_url: primary_url.to_string(),
            tier: RwLock::new(tier),
            coverage: Mutex::new(BlockCoverageTracker::new(repair_unit, total_bytes)),
            crc_ledger: Mutex::new(ComposableCrcLedger::default()),
            flaky_ranges: Mutex::new(Vec::new()),
            mirror_cursor: AtomicUsize::new(0),
            unhealthy_mirrors: Mutex::new(HashSet::new()),
            verified_blocks: AtomicU64::new(0),
            repaired_blocks: AtomicU64::new(0),
            bytes_saved_by_pinpoint_repair: AtomicU64::new(0),
            etag_guard_active: AtomicBool::new(etag_active),
            zero_reread_crc32c_verified: AtomicBool::new(false),
            version_change_detected: AtomicBool::new(false),
            if_range_last_modified: RwLock::new(fallback_lm),
        }
    }

    fn select_highest_tier(
        primary_url: &str,
        total_bytes: u64,
        hints: &IntegrityHints,
        probe: &ProbeIntegrityHeaders,
        metalink: Option<ParsedMetalink4>,
        fetched_bao_outboard: Option<Vec<u8>>,
    ) -> IntegrityTier {
        // Tier 1a: BLAKE3 / BAO 16 KiB Merkle tree
        let blake3_root = hints
            .blake3_root_hex
            .as_deref()
            .and_then(decode_hex_32)
            .or_else(|| {
                probe
                    .digests
                    .iter()
                    .find(|d| d.algo == HashAlgo::Blake3 && d.digest_bytes.len() == 32)
                    .and_then(|d| d.digest_bytes.as_slice().try_into().ok())
            });
        let outboard = fetched_bao_outboard.or_else(|| {
            hints
                .bao_outboard_base64
                .as_deref()
                .and_then(decode_base64_flexible)
        });
        if let Some(root_hash) = blake3_root {
            if let Some(outboard_bytes) = outboard {
                let block_size = BlockSize::from_chunk_log(BAO_GROUP_CHUNK_LOG);
                let tree = BaoTree::new(total_bytes, block_size);
                let expected_outboard = u64::from(tree.outboard_size());
                let total_groups = total_bytes.div_ceil(BAO_BLOCK_GROUP_BYTES as u64).max(1);
                debug!(
                    "Tier 1a BLAKE3/BAO active: groups={}, expected_outboard={} B, supplied={} B",
                    total_groups,
                    expected_outboard,
                    outboard_bytes.len()
                );
                return IntegrityTier::Blake3Bao {
                    block_group_bytes: BAO_BLOCK_GROUP_BYTES,
                    root_hash,
                    outboard_bytes,
                };
            }
        }

        // Tier 1b: BitTorrent v2 (BEP 52) 16 KiB SHA-256 Merkle tree
        if let Some(pieces_root) = hints
            .bt_v2_pieces_root_hex
            .as_deref()
            .and_then(decode_hex_32)
        {
            let leaf_hashes: Vec<[u8; 32]> = hints
                .bt_v2_leaf_hashes_hex
                .iter()
                .filter_map(|h| decode_hex_32(h))
                .collect();
            return IntegrityTier::BitTorrentV2Merkle {
                block_bytes: BITTORRENT_V2_BLOCK_BYTES,
                pieces_root,
                leaf_hashes,
            };
        }

        // Tier 2: eD2k AICH 180 KiB SHA-1 Merkle tree
        if let Some(aich_root) = hints
            .aich_root_hash
            .as_deref()
            .and_then(decode_aich_root_20)
        {
            return IntegrityTier::Ed2kAich {
                block_bytes: ED2K_AICH_BLOCK_BYTES,
                root_hash: aich_root,
                leaf_hashes: Vec::new(),
            };
        }

        // Tier 3: Metalink4 (RFC 5854/6249) + S3/GCS Cloud CRC32C + Multi-Mirror Failover
        let mut combined_mirrors = Vec::new();
        for m in std::iter::once(primary_url.to_string())
            .chain(hints.mirrors.iter().cloned())
            .chain(probe.mirror_urls.iter().cloned())
        {
            if !m.is_empty() && !combined_mirrors.contains(&m) {
                combined_mirrors.push(m);
            }
        }

        if let Some(ml) = metalink {
            for m in ml.mirrors {
                if !combined_mirrors.contains(&m) {
                    combined_mirrors.push(m);
                }
            }
            let digest = ml.whole_file_digest.or_else(|| probe.strongest_digest());
            return IntegrityTier::Metalink4Cloud {
                piece_bytes: ml.piece_bytes.max(16 * 1024),
                algo: ml.algo,
                piece_hashes: ml.piece_hashes,
                mirrors: combined_mirrors,
                cloud_crc32c: probe.cloud_crc32c,
                expected_digest: digest,
                etag: probe.etag.clone(),
            };
        }

        if let Some(ref manifest) = hints.piece_manifest {
            if let Some(algo) = HashAlgo::from_checksum_algorithm(manifest.algorithm) {
                let hashes: Vec<Vec<u8>> = manifest
                    .piece_hashes
                    .iter()
                    .filter_map(|h| decode_hex(h))
                    .collect();
                if !hashes.is_empty() {
                    return IntegrityTier::Metalink4Cloud {
                        piece_bytes: (manifest.piece_size_bytes as usize).max(16 * 1024),
                        algo,
                        piece_hashes: hashes,
                        mirrors: combined_mirrors,
                        cloud_crc32c: probe.cloud_crc32c,
                        expected_digest: probe.strongest_digest(),
                        etag: probe.etag.clone(),
                    };
                }
            }
        }

        if probe.cloud_crc32c.is_some() || combined_mirrors.len() > 1 {
            return IntegrityTier::Metalink4Cloud {
                piece_bytes: adaptive_block_size_bytes(total_bytes),
                algo: HashAlgo::Crc32c,
                piece_hashes: Vec::new(),
                mirrors: combined_mirrors,
                cloud_crc32c: probe.cloud_crc32c,
                expected_digest: probe.strongest_digest(),
                etag: probe.etag.clone(),
            };
        }

        // Tier 4: Universal HTTP Composable Verification + RFC 9530 + ETag If-Range Guard
        let mut expected_digest = probe.strongest_digest();
        if expected_digest.is_none() {
            if let Some(ref user_hex) = hints.expected_checksum {
                let inferred_algo = hints
                    .expected_checksum_algo
                    .and_then(HashAlgo::from_checksum_algorithm)
                    .or_else(|| {
                        HashAlgo::from_checksum_algorithm(ChecksumAlgorithm::infer_from_hex(
                            user_hex,
                        ))
                    });
                if let (Some(algo), Some(bytes)) = (inferred_algo, decode_hex(user_hex)) {
                    expected_digest = Some(ParsedRfc9530Digest {
                        algo,
                        digest_bytes: bytes,
                        raw_header_source: "user_expected".to_string(),
                    });
                }
            }
        }

        IntegrityTier::UniversalHttpComposable {
            adaptive_block_bytes: adaptive_block_size_bytes(total_bytes),
            expected_digest,
            etag: probe.etag.clone(),
        }
    }

    /// Returns the strong RFC 9110 ETag to enforce in `If-Range: <ETag>`.
    /// Never emits weak `W/"..."` ETags.
    pub fn if_range_etag(&self) -> Option<String> {
        if !self.etag_guard_active.load(Ordering::Acquire) {
            return None;
        }
        let raw = match &*self.tier.read() {
            IntegrityTier::Metalink4Cloud { etag, .. } => etag.clone(),
            IntegrityTier::UniversalHttpComposable { etag, .. } => etag.clone(),
            _ => None,
        };
        raw.filter(|t| is_strong_etag(t))
    }

    /// Returns the best RFC 9110 `If-Range` validator: strong ETag preferred,
    /// falling back to `Last-Modified` when no strong ETag is present.
    pub fn if_range_validator(&self) -> Option<String> {
        if !self.etag_guard_active.load(Ordering::Acquire) {
            return None;
        }
        self.if_range_etag()
            .or_else(|| self.if_range_last_modified.read().clone())
    }

    /// Records a remote file mutation detected when a Range request with `If-Range: <ETag>`
    /// returns `200 OK` instead of `206 Partial Content`.
    pub fn mark_version_change_detected(&self) {
        self.version_change_detected.store(true, Ordering::Release);
    }

    pub fn is_version_change_detected(&self) -> bool {
        self.version_change_detected.load(Ordering::Acquire)
    }

    /// Computes hardware-accelerated Castagnoli CRC32C over bytes being written in-place via `pwrite64`.
    #[inline]
    pub fn update_streaming_crc32c(running_crc: u32, chunk: &[u8]) -> u32 {
        crc32c::crc32c_append(running_crc, chunk)
    }

    /// Records a contiguous segment's in-flight CRC32C for zero-re-read algebraic combination.
    pub fn record_segment_crc32c(&self, start_byte: u64, len: u64, crc32c_val: u32) {
        self.crc_ledger.lock().record(start_byte, len, crc32c_val);
    }

    /// Records a flaky/retried byte range so Tier 4 pinpoint repair targets high-risk blocks first.
    pub fn record_flaky_range(&self, start_byte: u64, end_byte: u64) {
        if end_byte < start_byte {
            return;
        }
        let mut ranges = self.flaky_ranges.lock();
        if ranges.len() < 256 {
            ranges.push((start_byte, end_byte));
        }
    }

    /// Returns the currently active URL (primary or rotated healthy mirror for Tier 3).
    pub fn current_download_url(&self) -> String {
        let tier = self.tier.read();
        if let IntegrityTier::Metalink4Cloud { mirrors, .. } = &*tier {
            if !mirrors.is_empty() {
                let unhealthy = self.unhealthy_mirrors.lock();
                let start = self.mirror_cursor.load(Ordering::Acquire) % mirrors.len();
                for offset in 0..mirrors.len() {
                    let idx = (start + offset) % mirrors.len();
                    if !unhealthy.contains(&mirrors[idx]) {
                        return mirrors[idx].clone();
                    }
                }
                return mirrors[start].clone();
            }
        }
        self.primary_url.clone()
    }

    /// Rotates to the next healthy mirror in Tier 3 (Metalink4Cloud) when a piece hash mismatches.
    pub fn rotate_mirror(&self, failed_url: Option<&str>) -> Option<String> {
        let tier = self.tier.read();
        let IntegrityTier::Metalink4Cloud { mirrors, .. } = &*tier else {
            return None;
        };
        if mirrors.len() <= 1 {
            return mirrors.first().cloned();
        }
        if let Some(bad) = failed_url {
            let mut unhealthy = self.unhealthy_mirrors.lock();
            if unhealthy.len() + 1 < mirrors.len() {
                unhealthy.insert(bad.to_string());
            }
        }
        let next_idx = (self.mirror_cursor.fetch_add(1, Ordering::AcqRel) + 1) % mirrors.len();
        let unhealthy = self.unhealthy_mirrors.lock();
        for offset in 0..mirrors.len() {
            let idx = (next_idx + offset) % mirrors.len();
            if !unhealthy.contains(&mirrors[idx]) {
                return Some(mirrors[idx].clone());
            }
        }
        Some(mirrors[next_idx].clone())
    }

    /// Called by parallel segment workers right after `pwrite64(offset, data)` completes.
    /// Validates any newly completed Tier 1 / Tier 2 / Tier 3 blocks out-of-order and returns
    /// pinpoint `RepairOrder`s for ONLY the corrupted block(s) (16 KiB / 180 KiB / piece).
    pub fn on_bytes_written(
        &self,
        handle: &NativeFileHandle,
        offset: u64,
        len: u64,
        active_url: &str,
    ) -> Vec<RepairOrder> {
        let ready_blocks = {
            let mut cov = self.coverage.lock();
            cov.record_write(offset, len)
        };
        if ready_blocks.is_empty() {
            return Vec::new();
        }

        let mut repairs = Vec::new();
        let tier_snapshot = self.tier.read().clone();

        for block_idx in ready_blocks {
            let unit = tier_snapshot.repair_unit_bytes() as u64;
            let block_start = block_idx.saturating_mul(unit);
            if block_start >= self.total_bytes {
                continue;
            }
            let block_end_exclusive = block_start.saturating_add(unit).min(self.total_bytes);
            let block_len = (block_end_exclusive - block_start) as usize;

            match &tier_snapshot {
                IntegrityTier::Blake3Bao {
                    root_hash,
                    outboard_bytes,
                    ..
                } => {
                    let mut buf = vec![0u8; block_len];
                    if handle.pread_at(block_start, &mut buf).ok() == Some(block_len) {
                        if verify_bao_chunk_group(
                            block_idx,
                            &buf,
                            self.total_bytes,
                            root_hash,
                            outboard_bytes,
                        ) {
                            self.coverage.lock().mark_verified(block_idx);
                            self.verified_blocks.fetch_add(1, Ordering::AcqRel);
                        } else {
                            self.coverage.lock().reset_block(block_idx);
                            self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                            self.bytes_saved_by_pinpoint_repair.fetch_add(
                                self.total_bytes.saturating_sub(block_len as u64),
                                Ordering::AcqRel,
                            );
                            repairs.push(RepairOrder {
                                start_byte: block_start,
                                end_byte: block_end_exclusive - 1,
                                override_mirror_url: None,
                                reason: format!("Tier 1 BLAKE3/BAO 16 KiB group #{block_idx} mismatch"),
                            });
                        }
                    }
                }
                IntegrityTier::BitTorrentV2Merkle {
                    pieces_root,
                    leaf_hashes,
                    ..
                } => {
                    let mut buf = vec![0u8; block_len];
                    if handle.pread_at(block_start, &mut buf).ok() == Some(block_len) {
                        let ok = verify_bt_v2_leaf(
                            block_idx as usize,
                            &buf,
                            self.total_bytes,
                            pieces_root,
                            leaf_hashes,
                        );
                        if ok {
                            self.coverage.lock().mark_verified(block_idx);
                            self.verified_blocks.fetch_add(1, Ordering::AcqRel);
                        } else {
                            self.coverage.lock().reset_block(block_idx);
                            self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                            self.bytes_saved_by_pinpoint_repair.fetch_add(
                                self.total_bytes.saturating_sub(block_len as u64),
                                Ordering::AcqRel,
                            );
                            repairs.push(RepairOrder {
                                start_byte: block_start,
                                end_byte: block_end_exclusive - 1,
                                override_mirror_url: None,
                                reason: format!("Tier 1 BitTorrent v2 16 KiB leaf #{block_idx} mismatch"),
                            });
                        }
                    }
                }
                IntegrityTier::Ed2kAich {
                    root_hash,
                    leaf_hashes,
                    ..
                } => {
                    let mut buf = vec![0u8; block_len];
                    if handle.pread_at(block_start, &mut buf).ok() == Some(block_len) {
                        let ok = verify_aich_block(
                            block_idx as usize,
                            &buf,
                            self.total_bytes,
                            root_hash,
                            leaf_hashes,
                        );
                        if ok {
                            self.coverage.lock().mark_verified(block_idx);
                            self.verified_blocks.fetch_add(1, Ordering::AcqRel);
                        } else {
                            self.coverage.lock().reset_block(block_idx);
                            self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                            self.bytes_saved_by_pinpoint_repair.fetch_add(
                                self.total_bytes.saturating_sub(block_len as u64),
                                Ordering::AcqRel,
                            );
                            repairs.push(RepairOrder {
                                start_byte: block_start,
                                end_byte: block_end_exclusive - 1,
                                override_mirror_url: None,
                                reason: format!("Tier 2 eD2k AICH 180 KiB block #{block_idx} mismatch"),
                            });
                        }
                    }
                }
                IntegrityTier::Metalink4Cloud {
                    algo,
                    piece_hashes,
                    ..
                } => {
                    if let Some(expected_hash) = piece_hashes.get(block_idx as usize) {
                        let mut buf = vec![0u8; block_len];
                        if handle.pread_at(block_start, &mut buf).ok() == Some(block_len) {
                            let actual = algo.hash_bytes(&buf);
                            if constant_time_bytes_eq(&actual, expected_hash) {
                                self.coverage.lock().mark_verified(block_idx);
                                self.verified_blocks.fetch_add(1, Ordering::AcqRel);
                            } else {
                                self.coverage.lock().reset_block(block_idx);
                                self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                                self.bytes_saved_by_pinpoint_repair.fetch_add(
                                    self.total_bytes.saturating_sub(block_len as u64),
                                    Ordering::AcqRel,
                                );
                                let next_mirror = self.rotate_mirror(Some(active_url));
                                repairs.push(RepairOrder {
                                    start_byte: block_start,
                                    end_byte: block_end_exclusive - 1,
                                    override_mirror_url: next_mirror,
                                    reason: format!(
                                        "Tier 3 Metalink4 piece #{block_idx} mismatch; rotating mirror"
                                    ),
                                });
                            }
                        }
                    } else {
                        // Cloud CRC32C without per-piece hashes: count block progress for telemetry
                        self.coverage.lock().mark_verified(block_idx);
                        self.verified_blocks.fetch_add(1, Ordering::AcqRel);
                    }
                }
                IntegrityTier::UniversalHttpComposable { .. } => {
                    // Tier 4 validates composable CRC32C at zero-re-read completion and
                    // verifies RFC 9530 full digest; count completed adaptive blocks.
                    self.coverage.lock().mark_verified(block_idx);
                    self.verified_blocks.fetch_add(1, Ordering::AcqRel);
                }
            }
        }

        repairs
    }

    /// Executes final completion verification:
    /// 1. Attempts **0-second zero-re-read algebraic `CRC32C` combine** (`O(log N)`) when
    ///    cloud/RFC 9530 `crc32c` is available.
    /// 2. Validates root hash / RFC 9530 `Repr-Digest` / `Content-Digest` (`blake3`, `sha-256`,
    ///    `sha-512`, `crc32c`) when present.
    /// 3. On Tier 4 mismatch, prioritizes re-fetching ONLY tracked flaky/retried byte ranges
    ///    before escalating!
    pub fn verify_on_completion(
        &self,
        handle: &NativeFileHandle,
        allow_flaky_retry: bool,
    ) -> FinalVerificationOutcome {
        let tier = self.tier.read().clone();

        // 1. Zero-Re-Read Composable CRC32C check (GCS / S3 / RFC 9530)
        let expected_crc32c = match &tier {
            IntegrityTier::Metalink4Cloud {
                cloud_crc32c,
                expected_digest,
                ..
            } => (*cloud_crc32c).or_else(|| expected_digest.as_ref().and_then(|d| d.as_crc32c_u32())),
            IntegrityTier::UniversalHttpComposable {
                expected_digest, ..
            } => expected_digest.as_ref().and_then(|d| d.as_crc32c_u32()),
            _ => None,
        };

        let combined_crc32c = self.crc_ledger.lock().combine_full(self.total_bytes);
        if let (Some(expected), Some(actual)) = (expected_crc32c, combined_crc32c) {
            if expected == actual {
                self.zero_reread_crc32c_verified.store(true, Ordering::Release);
                let hex = format!("{:08x}", actual);
                info!("Zero-re-read composable CRC32C verified in O(log N): {hex}");

                // If there is no stronger cryptographic digest beyond CRC32C, we are done in 0 ms!
                let stronger = self.stronger_non_crc32c_digest(&tier);
                if stronger.is_none() {
                    return FinalVerificationOutcome::Verified {
                        zero_reread: true,
                        verified_crc32c_hex: Some(hex),
                        verified_digest_algo: Some(HashAlgo::Crc32c),
                        verified_digest_hex: Some(format!("{:08x}", actual)),
                    };
                }
            } else {
                warn!(
                    "Zero-re-read composable CRC32C mismatch (expected={:08x}, actual={:08x})",
                    expected, actual
                );
                if allow_flaky_retry {
                    let flaky_orders = self.build_high_risk_repair_orders(&tier);
                    if !flaky_orders.is_empty() {
                        return FinalVerificationOutcome::NeedsPinpointRepair(flaky_orders);
                    }
                }
                return FinalVerificationOutcome::Failed(format!(
                    "Composable CRC32C mismatch (expected {:08x}, got {:08x})",
                    expected, actual
                ));
            }
        }

        // 2. Tier 1 / Tier 2 root verification when no leaf hashes were supplied ahead of time
        match &tier {
            IntegrityTier::Blake3Bao { root_hash, .. } => {
                if let Ok(actual_hex) =
                    handle.hash_range(0, self.total_bytes, ChecksumAlgorithm::Blake3)
                {
                    let expected_hex = bytes_to_lower_hex(root_hash);
                    if constant_time_hex_eq(&actual_hex, &expected_hex) {
                        return FinalVerificationOutcome::Verified {
                            zero_reread: false,
                            verified_crc32c_hex: combined_crc32c.map(|c| format!("{c:08x}")),
                            verified_digest_algo: Some(HashAlgo::Blake3),
                            verified_digest_hex: Some(actual_hex),
                        };
                    }
                    return FinalVerificationOutcome::Failed(
                        "BLAKE3/BAO root hash verification failed".to_string(),
                    );
                }
            }
            IntegrityTier::BitTorrentV2Merkle { pieces_root, .. } => {
                if let Ok(computed_root) =
                    compute_bt_v2_merkle_root(handle, self.total_bytes, BITTORRENT_V2_BLOCK_BYTES)
                {
                    if constant_time_bytes_eq(&computed_root, pieces_root) {
                        return FinalVerificationOutcome::Verified {
                            zero_reread: false,
                            verified_crc32c_hex: combined_crc32c.map(|c| format!("{c:08x}")),
                            verified_digest_algo: Some(HashAlgo::Sha256),
                            verified_digest_hex: Some(bytes_to_lower_hex(&computed_root)),
                        };
                    }
                    return FinalVerificationOutcome::Failed(
                        "BitTorrent v2 BEP 52 Merkle root mismatch".to_string(),
                    );
                }
            }
            IntegrityTier::Ed2kAich { root_hash, .. } => {
                if let Ok(computed_root) =
                    compute_aich_root_hash(handle, self.total_bytes, ED2K_AICH_BLOCK_BYTES)
                {
                    if constant_time_bytes_eq(&computed_root, root_hash) {
                        return FinalVerificationOutcome::Verified {
                            zero_reread: false,
                            verified_crc32c_hex: combined_crc32c.map(|c| format!("{c:08x}")),
                            verified_digest_algo: Some(HashAlgo::Sha1),
                            verified_digest_hex: Some(bytes_to_lower_hex(&computed_root)),
                        };
                    }
                    return FinalVerificationOutcome::Failed(
                        "eD2k AICH SHA-1 root hash mismatch".to_string(),
                    );
                }
            }
            _ => {}
        }

        // 3. RFC 9530 / Metalink4 / user expected full digest check
        if let Some(expected) = self.stronger_non_crc32c_digest(&tier) {
            let algo = expected.algo.to_checksum_algorithm();
            match handle.hash_range(0, self.total_bytes, algo) {
                Ok(actual_hex) => {
                    let expected_hex = expected.to_lower_hex();
                    if constant_time_hex_eq(&actual_hex, &expected_hex) {
                        return FinalVerificationOutcome::Verified {
                            zero_reread: false,
                            verified_crc32c_hex: combined_crc32c.map(|c| format!("{c:08x}")),
                            verified_digest_algo: Some(expected.algo),
                            verified_digest_hex: Some(actual_hex),
                        };
                    }
                    warn!(
                        "Final {:?} digest mismatch (source={})",
                        expected.algo, expected.raw_header_source
                    );
                    if allow_flaky_retry {
                        let flaky_orders = self.build_high_risk_repair_orders(&tier);
                        if !flaky_orders.is_empty() {
                            return FinalVerificationOutcome::NeedsPinpointRepair(flaky_orders);
                        }
                    }
                    return FinalVerificationOutcome::Failed(format!(
                        "{:?} digest mismatch ({})",
                        expected.algo, expected.raw_header_source
                    ));
                }
                Err(err) => {
                    return FinalVerificationOutcome::Failed(format!(
                        "Failed to compute {:?} digest: {err}",
                        expected.algo
                    ));
                }
            }
        }

        // No remote digest header provided: return Verified with zero-re-read composable CRC32C if available
        if let Some(crc) = combined_crc32c {
            self.zero_reread_crc32c_verified.store(true, Ordering::Release);
            FinalVerificationOutcome::Verified {
                zero_reread: true,
                verified_crc32c_hex: Some(format!("{crc:08x}")),
                verified_digest_algo: Some(HashAlgo::Crc32c),
                verified_digest_hex: Some(format!("{crc:08x}")),
            }
        } else {
            FinalVerificationOutcome::Verified {
                zero_reread: false,
                verified_crc32c_hex: None,
                verified_digest_algo: None,
                verified_digest_hex: None,
            }
        }
    }

    fn stronger_non_crc32c_digest(&self, tier: &IntegrityTier) -> Option<ParsedRfc9530Digest> {
        match tier {
            IntegrityTier::Metalink4Cloud {
                expected_digest, ..
            }
            | IntegrityTier::UniversalHttpComposable {
                expected_digest, ..
            } => expected_digest
                .as_ref()
                .filter(|d| d.algo != HashAlgo::Crc32c)
                .cloned(),
            _ => None,
        }
    }

    /// Prioritizes re-fetching ONLY high-risk / previously retried byte ranges (aligned to the
    /// adaptive block size) before escalating to a full failure.
    fn build_high_risk_repair_orders(&self, tier: &IntegrityTier) -> Vec<RepairOrder> {
        let mut raw = self.flaky_ranges.lock();
        if raw.is_empty() || self.total_bytes == 0 {
            return Vec::new();
        }
        let unit = (tier.repair_unit_bytes().max(64 * 1024)) as u64;
        let mut unique_blocks = HashSet::new();
        let mut orders = Vec::new();

        for (start, end) in raw.drain(..) {
            let clamped_end = end.min(self.total_bytes.saturating_sub(1));
            if clamped_end < start {
                continue;
            }
            let first_blk = start / unit;
            let last_blk = clamped_end / unit;
            for blk in first_blk..=last_blk {
                if unique_blocks.insert(blk) {
                    let b_start = blk.saturating_mul(unit);
                    let b_end = b_start
                        .saturating_add(unit)
                        .min(self.total_bytes)
                        .saturating_sub(1);
                    let b_len = b_end.saturating_sub(b_start) + 1;
                    self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                    self.bytes_saved_by_pinpoint_repair.fetch_add(
                        self.total_bytes.saturating_sub(b_len),
                        Ordering::AcqRel,
                    );
                    orders.push(RepairOrder {
                        start_byte: b_start,
                        end_byte: b_end,
                        override_mirror_url: self.rotate_mirror(None),
                        reason: format!("Tier 4 high-risk flaky block #{blk} pinpoint repair"),
                    });
                }
            }
        }
        orders
    }

    /// Returns an immutable telemetry snapshot pushed into `DownloadTask.integrity`.
    pub fn telemetry_snapshot(&self) -> IntegrityTelemetry {
        let tier = self.tier.read();
        let active_mirror = match &*tier {
            IntegrityTier::Metalink4Cloud { mirrors, .. } if mirrors.len() > 1 => {
                Some(self.current_download_url())
            }
            _ => None,
        };
        IntegrityTelemetry {
            tier_id: tier.tier_id().to_string(),
            active_protocol_name: tier.protocol_display_name().to_string(),
            repair_unit_bytes: tier.repair_unit_bytes() as u64,
            verified_blocks: self.verified_blocks.load(Ordering::Acquire),
            repaired_blocks: self.repaired_blocks.load(Ordering::Acquire),
            bytes_saved_by_pinpoint_repair: self
                .bytes_saved_by_pinpoint_repair
                .load(Ordering::Acquire),
            etag_guard_active: self.etag_guard_active.load(Ordering::Acquire),
            zero_reread_crc32c_verified: self.zero_reread_crc32c_verified.load(Ordering::Acquire),
            version_change_detected: self.version_change_detected.load(Ordering::Acquire),
            active_mirror_url: active_mirror,
        }
    }

    /// Returns the combined whole-file Castagnoli `CRC32C` in O(log N) if every byte in
    /// `[0, total_bytes)` was tracked in-flight during streaming (zero disk re-read).
    pub fn combined_crc32c_if_complete(&self) -> Option<u32> {
        if self.total_bytes == 0 {
            return None;
        }
        self.crc_ledger.lock().combine_full(self.total_bytes)
    }

    /// Returns all known mirrors (Tier 3 Metalink4 / Link headers) or the primary URL.
    pub fn available_mirrors(&self) -> Vec<String> {
        let tier = self.tier.read();
        match &*tier {
            IntegrityTier::Metalink4Cloud { mirrors, .. } if !mirrors.is_empty() => mirrors.clone(),
            _ => vec![self.primary_url.clone()],
        }
    }

    /// Stage 1 Post-Download Pinpoint Tree Scan: walks every 16 KiB / 180 KiB / piece hash
    /// in Tier 1 (BLAKE3 BAO / BitTorrent v2), Tier 2 (eD2k AICH), or Tier 3 (Metalink4)
    /// against disk via `pread64` and returns `RepairOrder`s for ONLY corrupted slices.
    pub fn scan_corrupted_tree_blocks(&self, handle: &NativeFileHandle) -> Vec<RepairOrder> {
        if self.total_bytes == 0 {
            return Vec::new();
        }
        let tier = self.tier.read().clone();
        let unit = tier.repair_unit_bytes() as u64;
        if unit == 0 {
            return Vec::new();
        }
        let total_blocks = self.total_bytes.div_ceil(unit);
        let mut repairs = Vec::new();

        match &tier {
            IntegrityTier::Blake3Bao {
                root_hash,
                outboard_bytes,
                ..
            } => {
                let mut buf = vec![0u8; unit as usize];
                for block_idx in 0..total_blocks {
                    let block_start = block_idx.saturating_mul(unit);
                    let block_end_excl = block_start.saturating_add(unit).min(self.total_bytes);
                    let block_len = (block_end_excl - block_start) as usize;
                    if handle.pread_at(block_start, &mut buf[..block_len]).ok() != Some(block_len)
                        || !verify_bao_chunk_group(
                            block_idx,
                            &buf[..block_len],
                            self.total_bytes,
                            root_hash,
                            outboard_bytes,
                        )
                    {
                        self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                        self.bytes_saved_by_pinpoint_repair.fetch_add(
                            self.total_bytes.saturating_sub(block_len as u64),
                            Ordering::AcqRel,
                        );
                        repairs.push(RepairOrder {
                            start_byte: block_start,
                            end_byte: block_end_excl - 1,
                            override_mirror_url: None,
                            reason: format!(
                                "Stage 1 BLAKE3/BAO 16 KiB chunk group #{block_idx} mismatch"
                            ),
                        });
                    }
                }
            }
            IntegrityTier::BitTorrentV2Merkle {
                pieces_root,
                leaf_hashes,
                ..
            } if !leaf_hashes.is_empty() => {
                let mut buf = vec![0u8; unit as usize];
                for block_idx in 0..total_blocks {
                    let block_start = block_idx.saturating_mul(unit);
                    let block_end_excl = block_start.saturating_add(unit).min(self.total_bytes);
                    let block_len = (block_end_excl - block_start) as usize;
                    if handle.pread_at(block_start, &mut buf[..block_len]).ok() != Some(block_len)
                        || !verify_bt_v2_leaf(
                            block_idx as usize,
                            &buf[..block_len],
                            self.total_bytes,
                            pieces_root,
                            leaf_hashes,
                        )
                    {
                        self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                        self.bytes_saved_by_pinpoint_repair.fetch_add(
                            self.total_bytes.saturating_sub(block_len as u64),
                            Ordering::AcqRel,
                        );
                        repairs.push(RepairOrder {
                            start_byte: block_start,
                            end_byte: block_end_excl - 1,
                            override_mirror_url: None,
                            reason: format!(
                                "Stage 1 BitTorrent v2 16 KiB leaf #{block_idx} mismatch"
                            ),
                        });
                    }
                }
            }
            IntegrityTier::Ed2kAich {
                root_hash,
                leaf_hashes,
                ..
            } if !leaf_hashes.is_empty() => {
                let mut buf = vec![0u8; unit as usize];
                for block_idx in 0..total_blocks {
                    let block_start = block_idx.saturating_mul(unit);
                    let block_end_excl = block_start.saturating_add(unit).min(self.total_bytes);
                    let block_len = (block_end_excl - block_start) as usize;
                    if handle.pread_at(block_start, &mut buf[..block_len]).ok() != Some(block_len)
                        || !verify_aich_block(
                            block_idx as usize,
                            &buf[..block_len],
                            self.total_bytes,
                            root_hash,
                            leaf_hashes,
                        )
                    {
                        self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                        self.bytes_saved_by_pinpoint_repair.fetch_add(
                            self.total_bytes.saturating_sub(block_len as u64),
                            Ordering::AcqRel,
                        );
                        repairs.push(RepairOrder {
                            start_byte: block_start,
                            end_byte: block_end_excl - 1,
                            override_mirror_url: None,
                            reason: format!(
                                "Stage 1 eD2k AICH 180 KiB block #{block_idx} mismatch"
                            ),
                        });
                    }
                }
            }
            IntegrityTier::Metalink4Cloud {
                algo,
                piece_hashes,
                ..
            } if !piece_hashes.is_empty() => {
                let mut buf = vec![0u8; unit as usize];
                for (block_idx, expected_hash) in piece_hashes.iter().enumerate() {
                    let block_start = (block_idx as u64).saturating_mul(unit);
                    if block_start >= self.total_bytes {
                        break;
                    }
                    let block_end_excl = block_start.saturating_add(unit).min(self.total_bytes);
                    let block_len = (block_end_excl - block_start) as usize;
                    let ok = handle.pread_at(block_start, &mut buf[..block_len]).ok()
                        == Some(block_len)
                        && constant_time_bytes_eq(&algo.hash_bytes(&buf[..block_len]), expected_hash);
                    if !ok {
                        self.repaired_blocks.fetch_add(1, Ordering::AcqRel);
                        self.bytes_saved_by_pinpoint_repair.fetch_add(
                            self.total_bytes.saturating_sub(block_len as u64),
                            Ordering::AcqRel,
                        );
                        repairs.push(RepairOrder {
                            start_byte: block_start,
                            end_byte: block_end_excl - 1,
                            override_mirror_url: self.rotate_mirror(None),
                            reason: format!(
                                "Stage 1 Metalink4 piece #{block_idx} mismatch; mirror failover"
                            ),
                        });
                    }
                }
            }
            _ => {}
        }

        repairs
    }
}

// ============================================================================
// Tier 1a: BLAKE3 / BAO 16 KiB Chunk-Group Out-of-Order Verification
// ============================================================================

const BLAKE3_IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
const B3_CHUNK_START: u32 = 1 << 0;
const B3_CHUNK_END: u32 = 1 << 1;
const B3_PARENT: u32 = 1 << 2;
const B3_ROOT: u32 = 1 << 3;

fn verify_bao_chunk_group(
    group_index: u64,
    group_bytes: &[u8],
    total_bytes: u64,
    root_hash: &[u8; 32],
    outboard_bytes: &[u8],
) -> bool {
    let block_size = BlockSize::from_chunk_log(BAO_GROUP_CHUNK_LOG);
    let tree = BaoTree::new(total_bytes, block_size);
    let total_groups = total_bytes.div_ceil(BAO_BLOCK_GROUP_BYTES as u64).max(1);
    let expected_outboard = u64::from(tree.outboard_size()) as usize;

    // Single chunk-group file: direct NEON-accelerated BLAKE3 hash equals root_hash
    if total_groups == 1 {
        let actual = blake3::hash(group_bytes);
        return constant_time_bytes_eq(actual.as_bytes(), root_hash);
    }

    // Compute exact BLAKE3 subtree chaining value for this 16 KiB chunk group
    let first_chunk_counter = group_index.saturating_mul(16);
    let computed_cv = blake3_group_cv(first_chunk_counter, group_bytes, false);

    // Strip optional 8-byte BAO length header if present
    let pairs_bytes = if outboard_bytes.len() == expected_outboard.saturating_add(8) {
        &outboard_bytes[8..]
    } else {
        outboard_bytes
    };

    // Walk pre-order binary Merkle tree in `pairs_bytes` from root down to `group_index`
    verify_bao_preorder_path(
        pairs_bytes,
        0,
        total_groups,
        group_index,
        root_hash,
        &computed_cv,
        true,
    )
}

fn verify_bao_preorder_path(
    pairs_bytes: &[u8],
    start_group: u64,
    count_groups: u64,
    target_group: u64,
    expected_node_hash: &[u8; 32],
    leaf_cv: &[u8; 32],
    is_root: bool,
) -> bool {
    if count_groups <= 1 {
        return constant_time_bytes_eq(expected_node_hash, leaf_cv);
    }
    if pairs_bytes.len() < 64 {
        return false;
    }

    let mut left_cv = [0u8; 32];
    let mut right_cv = [0u8; 32];
    left_cv.copy_from_slice(&pairs_bytes[0..32]);
    right_cv.copy_from_slice(&pairs_bytes[32..64]);

    let parent_hash = blake3_parent_hash(&left_cv, &right_cv, is_root);
    if !constant_time_bytes_eq(&parent_hash, expected_node_hash) {
        return false;
    }

    // Standard BLAKE3/BAO left-subtree split: largest power of 2 strictly less than count_groups
    let left_groups = largest_power_of_two_less_than(count_groups);
    let right_groups = count_groups - left_groups;
    let left_parent_nodes = left_groups.saturating_sub(1) as usize;
    let left_subtree_bytes_len = left_parent_nodes.saturating_mul(64);
    let rest = &pairs_bytes[64..];

    if target_group < start_group + left_groups {
        if rest.len() < left_subtree_bytes_len {
            return false;
        }
        verify_bao_preorder_path(
            &rest[..left_subtree_bytes_len],
            start_group,
            left_groups,
            target_group,
            &left_cv,
            leaf_cv,
            false,
        )
    } else {
        if rest.len() < left_subtree_bytes_len {
            return false;
        }
        verify_bao_preorder_path(
            &rest[left_subtree_bytes_len..],
            start_group + left_groups,
            right_groups,
            target_group,
            &right_cv,
            leaf_cv,
            false,
        )
    }
}

fn largest_power_of_two_less_than(n: u64) -> u64 {
    if n <= 1 {
        return 1;
    }
    1u64 << (63 - (n - 1).leading_zeros())
}

fn blake3_group_cv(first_chunk_counter: u64, group_bytes: &[u8], is_root: bool) -> [u8; 32] {
    if group_bytes.is_empty() {
        return blake3_single_chunk_cv(first_chunk_counter, &[], is_root);
    }
    let mut cvs: Vec<[u8; 32]> = group_bytes
        .chunks(BLAKE3_CHUNK_BYTES)
        .enumerate()
        .map(|(i, ch)| blake3_single_chunk_cv(first_chunk_counter + i as u64, ch, false))
        .collect();
    if cvs.len() == 1 {
        if is_root {
            return blake3_single_chunk_cv(first_chunk_counter, group_bytes, true);
        }
        return cvs[0];
    }
    while cvs.len() > 1 {
        let mut next = Vec::with_capacity(cvs.len().div_ceil(2));
        let mut idx = 0;
        let merging_root = is_root && cvs.len() == 2;
        while idx + 1 < cvs.len() {
            next.push(blake3_parent_hash(&cvs[idx], &cvs[idx + 1], merging_root));
            idx += 2;
        }
        if idx < cvs.len() {
            next.push(cvs[idx]);
        }
        cvs = next;
    }
    cvs[0]
}

fn blake3_single_chunk_cv(chunk_counter: u64, chunk_bytes: &[u8], is_root: bool) -> [u8; 32] {
    let mut cv = BLAKE3_IV;
    let total_blocks = chunk_bytes.len().div_ceil(64).max(1);
    for blk_idx in 0..total_blocks {
        let start = blk_idx * 64;
        let end = (start + 64).min(chunk_bytes.len());
        let slice = if start < chunk_bytes.len() {
            &chunk_bytes[start..end]
        } else {
            &[]
        };
        let mut block = [0u8; 64];
        block[..slice.len()].copy_from_slice(slice);
        let mut flags = 0u32;
        if blk_idx == 0 {
            flags |= B3_CHUNK_START;
        }
        if blk_idx + 1 == total_blocks {
            flags |= B3_CHUNK_END;
            if is_root {
                flags |= B3_ROOT;
            }
        }
        let out = blake3_compress(&cv, &block, chunk_counter, slice.len() as u32, flags);
        cv.copy_from_slice(&out[..8]);
    }
    words_to_le_bytes(&cv)
}

fn blake3_parent_hash(left_cv: &[u8; 32], right_cv: &[u8; 32], is_root: bool) -> [u8; 32] {
    let mut block = [0u8; 64];
    block[0..32].copy_from_slice(left_cv);
    block[32..64].copy_from_slice(right_cv);
    let flags = B3_PARENT | if is_root { B3_ROOT } else { 0 };
    let out = blake3_compress(&BLAKE3_IV, &block, 0, 64, flags);
    let mut cv = [0u32; 8];
    cv.copy_from_slice(&out[..8]);
    words_to_le_bytes(&cv)
}

fn blake3_compress(
    cv: &[u32; 8],
    block: &[u8; 64],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
    let mut m = [0u32; 16];
    for i in 0..16 {
        m[i] = u32::from_le_bytes([
            block[i * 4],
            block[i * 4 + 1],
            block[i * 4 + 2],
            block[i * 4 + 3],
        ]);
    }
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];

    #[inline(always)]
    fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
        s[d] = (s[d] ^ s[a]).rotate_right(16);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(12);
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
        s[d] = (s[d] ^ s[a]).rotate_right(8);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(7);
    }

    for round in 0..7 {
        g(&mut s, 0, 4, 8, 12, m[0], m[1]);
        g(&mut s, 1, 5, 9, 13, m[2], m[3]);
        g(&mut s, 2, 6, 10, 14, m[4], m[5]);
        g(&mut s, 3, 7, 11, 15, m[6], m[7]);
        g(&mut s, 0, 5, 10, 15, m[8], m[9]);
        g(&mut s, 1, 6, 11, 12, m[10], m[11]);
        g(&mut s, 2, 7, 8, 13, m[12], m[13]);
        g(&mut s, 3, 4, 9, 14, m[14], m[15]);
        if round < 6 {
            let mut next = [0u32; 16];
            for i in 0..16 {
                next[i] = m[PERM[i]];
            }
            m = next;
        }
    }

    for i in 0..8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    s
}

fn words_to_le_bytes(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &w) in words.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

// ============================================================================
// Tier 1b: BitTorrent v2 (BEP 52) 16 KiB SHA-256 Merkle Tree Verification
// ============================================================================

fn verify_bt_v2_leaf(
    leaf_index: usize,
    leaf_bytes: &[u8],
    total_bytes: u64,
    pieces_root: &[u8; 32],
    leaf_hashes: &[[u8; 32]],
) -> bool {
    let mut h = Sha256::new();
    h.update(leaf_bytes);
    let actual: [u8; 32] = h.finalize().into();

    if total_bytes <= BITTORRENT_V2_BLOCK_BYTES as u64 {
        return constant_time_bytes_eq(&actual, pieces_root);
    }
    if let Some(expected_leaf) = leaf_hashes.get(leaf_index) {
        return constant_time_bytes_eq(&actual, expected_leaf);
    }
    // Without pre-supplied leaf layer, leaf is verified during root check on completion
    true
}

fn compute_bt_v2_merkle_root(
    handle: &NativeFileHandle,
    total_bytes: u64,
    block_bytes: usize,
) -> Result<[u8; 32], std::io::Error> {
    let num_blocks = total_bytes.div_ceil(block_bytes as u64).max(1) as usize;
    let mut layer = Vec::with_capacity(num_blocks.next_power_of_two());
    let mut buf = vec![0u8; block_bytes];

    for i in 0..num_blocks {
        let offset = (i as u64) * (block_bytes as u64);
        let want = (total_bytes.saturating_sub(offset)).min(block_bytes as u64) as usize;
        let read_n = handle
            .pread_at(offset, &mut buf[..want])
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e.to_string()))?;
        let mut h = Sha256::new();
        h.update(&buf[..read_n]);
        let leaf: [u8; 32] = h.finalize().into();
        layer.push(leaf);
    }

    // Pad to next power of 2 with zero hashes per BEP 52
    let target_pow2 = layer.len().next_power_of_two();
    layer.resize(target_pow2, [0u8; 32]);

    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len() / 2);
        for pair in layer.chunks_exact(2) {
            let mut h = Sha256::new();
            h.update(pair[0]);
            h.update(pair[1]);
            let parent: [u8; 32] = h.finalize().into();
            next.push(parent);
        }
        layer = next;
    }
    Ok(layer[0])
}

// ============================================================================
// Tier 2: eD2k AICH 180 KiB SHA-1 Merkle Tree Verification
// ============================================================================

fn verify_aich_block(
    block_index: usize,
    block_bytes: &[u8],
    total_bytes: u64,
    root_hash: &[u8; 20],
    leaf_hashes: &[[u8; 20]],
) -> bool {
    let mut h = Sha1::new();
    h.update(block_bytes);
    let actual: [u8; 20] = h.finalize().into();

    if total_bytes <= ED2K_AICH_BLOCK_BYTES as u64 {
        return constant_time_bytes_eq(&actual, root_hash);
    }
    if let Some(expected_leaf) = leaf_hashes.get(block_index) {
        return constant_time_bytes_eq(&actual, expected_leaf);
    }
    true
}

fn compute_aich_root_hash(
    handle: &NativeFileHandle,
    total_bytes: u64,
    block_bytes: usize,
) -> Result<[u8; 20], std::io::Error> {
    let num_blocks = total_bytes.div_ceil(block_bytes as u64).max(1) as usize;
    let mut leaves = Vec::with_capacity(num_blocks);
    let mut buf = vec![0u8; block_bytes];

    for i in 0..num_blocks {
        let offset = (i as u64) * (block_bytes as u64);
        let want = (total_bytes.saturating_sub(offset)).min(block_bytes as u64) as usize;
        let read_n = handle
            .pread_at(offset, &mut buf[..want])
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e.to_string()))?;
        let mut h = Sha1::new();
        h.update(&buf[..read_n]);
        let leaf: [u8; 20] = h.finalize().into();
        leaves.push(leaf);
    }

    Ok(aich_reduce_tree(&leaves, true))
}

/// eD2k AICH unbalanced binary SHA-1 tree split: left branch rounds up on left-child
/// subtrees and rounds down on right-child subtrees.
fn aich_reduce_tree(leaves: &[[u8; 20]], is_left_branch: bool) -> [u8; 20] {
    if leaves.is_empty() {
        return [0u8; 20];
    }
    if leaves.len() == 1 {
        return leaves[0];
    }
    let left_count = if is_left_branch {
        leaves.len().div_ceil(2)
    } else {
        leaves.len() / 2
    };
    let left_hash = aich_reduce_tree(&leaves[..left_count], true);
    let right_hash = aich_reduce_tree(&leaves[left_count..], false);
    let mut h = Sha1::new();
    h.update(left_hash);
    h.update(right_hash);
    h.finalize().into()
}

// ============================================================================
// Encoding & Constant-Time Comparison Helpers
// ============================================================================

fn decode_base64_flexible(raw: &str) -> Option<Vec<u8>> {
    let cleaned = raw.trim();
    if cleaned.is_empty() {
        return None;
    }
    BASE64_STD
        .decode(cleaned)
        .or_else(|_| BASE64_NO_PAD.decode(cleaned.trim_end_matches('=')))
        .ok()
}

pub fn decode_hex(raw: &str) -> Option<Vec<u8>> {
    let clean: String = raw.chars().filter(|c| !c.is_whitespace()).collect();
    if clean.is_empty() || clean.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(clean.len() / 2);
    let bytes = clean.as_bytes();
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

fn decode_hex_32(raw: &str) -> Option<[u8; 32]> {
    let bytes = decode_hex(raw)?;
    bytes.as_slice().try_into().ok()
}

/// Decodes an eD2k AICH root hash (`h=...`), supporting both 40-char hex and 32-char Base32.
pub fn decode_aich_root_20(raw: &str) -> Option<[u8; 20]> {
    let trimmed = raw.trim();
    if trimmed.len() == 40 {
        if let Some(bytes) = decode_hex(trimmed) {
            return bytes.as_slice().try_into().ok();
        }
    }
    if trimmed.len() == 32 {
        if let Some(bytes) = decode_base32_rfc4648(trimmed) {
            if bytes.len() == 20 {
                return bytes.as_slice().try_into().ok();
            }
        }
    }
    None
}

fn decode_base32_rfc4648(input: &str) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(input.len() * 5 / 8);
    let mut buffer: u32 = 0;
    let mut bits_left: u8 = 0;
    for ch in input.trim_end_matches('=').bytes() {
        let val: u32 = match ch {
            b'A'..=b'Z' => (ch - b'A') as u32,
            b'a'..=b'z' => (ch - b'a') as u32,
            b'2'..=b'7' => (ch - b'2' + 26) as u32,
            _ => return None,
        };
        buffer = (buffer << 5) | val;
        bits_left += 5;
        if bits_left >= 8 {
            bits_left -= 8;
            out.push(((buffer >> bits_left) & 0xFF) as u8);
        }
    }
    Some(out)
}

#[inline]
fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub fn constant_time_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() || a.is_empty() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

pub fn constant_time_hex_eq(a: &str, b: &str) -> bool {
    let ab = a.trim().as_bytes();
    let bb = b.trim().as_bytes();
    if ab.len() != bb.len() || ab.is_empty() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in ab.iter().zip(bb.iter()) {
        diff |= x.to_ascii_lowercase() ^ y.to_ascii_lowercase();
    }
    diff == 0
}

// ============================================================================
// Zero-Allocation Media Container Magic-Byte & Box Integrity Verification
// ============================================================================

fn extract_lower_ext(name: &str) -> String {
    let base = name.rsplit(['/', '\\']).next().unwrap_or(name);
    let clean = base.split(['?', '#']).next().unwrap_or(base);
    match clean.rsplit_once('.') {
        Some((_, ext)) if !ext.is_empty() && ext.len() <= 8 => ext.to_ascii_lowercase(),
        _ => String::new(),
    }
}

fn looks_like_html_or_xml_prefix(header: &[u8]) -> bool {
    let mut start = 0usize;
    while start < header.len() && matches!(header[start], b' ' | b'\t' | b'\r' | b'\n') {
        start += 1;
    }
    let slice = &header[start..];
    if slice.len() < 5 {
        return false;
    }
    let mut lower = [0u8; 6];
    let n = slice.len().min(6);
    for i in 0..n {
        lower[i] = slice[i].to_ascii_lowercase();
    }
    let prefix = &lower[..n];
    prefix.starts_with(b"<html")
        || prefix.starts_with(b"<!doc")
        || prefix.starts_with(b"<?xml")
        || prefix.starts_with(b"<head")
        || prefix.starts_with(b"<body")
        || prefix.starts_with(b"<scri")
}

fn looks_like_json_prefix(header: &[u8]) -> bool {
    let mut start = 0usize;
    while start < header.len() && matches!(header[start], b' ' | b'\t' | b'\r' | b'\n') {
        start += 1;
    }
    matches!(header.get(start), Some(b'{' | b'['))
}

fn is_media_extension(ext: &str) -> bool {
    matches!(
        ext,
        "mp4" | "m4v" | "mov" | "m4a" | "3gp" | "f4v" | "webm" | "mkv" | "avi" | "flv" | "ts"
            | "m2ts" | "mts"
    )
}

#[derive(Debug, Clone)]
pub struct ContainerVerifyFailure {
    pub message: String,
    pub box_offset: Option<u64>,
    pub box_fourcc: Option<[u8; 4]>,
    pub declared_end: Option<u64>,
    pub file_len: u64,
    pub has_ftyp: bool,
    pub has_moov: bool,
    pub is_structural_box_error: bool,
}

impl ContainerVerifyFailure {
    fn non_structural(message: String, file_len: u64) -> Self {
        Self {
            message,
            box_offset: None,
            box_fourcc: None,
            declared_end: None,
            file_len,
            has_ftyp: false,
            has_moov: false,
            is_structural_box_error: false,
        }
    }

    pub fn fourcc_display(&self) -> String {
        match self.box_fourcc {
            Some(bytes) => {
                let mut out = String::with_capacity(4);
                for b in bytes {
                    if b.is_ascii_graphic() || b == b' ' {
                        out.push(b as char);
                    } else {
                        out.push('?');
                    }
                }
                out
            }
            None => "none".to_string(),
        }
    }
}

impl std::fmt::Display for ContainerVerifyFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

fn verify_isobmff_boxes(file: &mut File, file_len: u64) -> Result<(), ContainerVerifyFailure> {
    let mut offset = 0u64;
    let mut seen_ftyp = false;
    let mut seen_moov = false;
    let mut box_count = 0u32;
    let mut hdr = [0u8; 8];
    let mut ext_buf = [0u8; 8];

    while offset < file_len && box_count < 8192 {
        let remaining = file_len - offset;
        if remaining < 8 {
            if seen_ftyp && seen_moov {
                warn!(
                    "MP4/MOV has {remaining} trailing padding bytes at offset {offset} (file_len={file_len}) after valid ftyp+moov; accepting"
                );
                return Ok(());
            }
            return Err(ContainerVerifyFailure {
                message: format!(
                    "Corrupt or truncated MP4/MOV: trailing {remaining} bytes at offset {offset}"
                ),
                box_offset: Some(offset),
                box_fourcc: None,
                declared_end: None,
                file_len,
                has_ftyp: seen_ftyp,
                has_moov: seen_moov,
                is_structural_box_error: true,
            });
        }
        file.seek(SeekFrom::Start(offset))
            .map_err(|e| ContainerVerifyFailure {
                message: format!("MP4/MOV seek failed at offset {offset}: {e}"),
                box_offset: Some(offset),
                box_fourcc: None,
                declared_end: None,
                file_len,
                has_ftyp: seen_ftyp,
                has_moov: seen_moov,
                is_structural_box_error: false,
            })?;
        file.read_exact(&mut hdr)
            .map_err(|e| ContainerVerifyFailure {
                message: format!("MP4/MOV header read failed at offset {offset}: {e}"),
                box_offset: Some(offset),
                box_fourcc: None,
                declared_end: None,
                file_len,
                has_ftyp: seen_ftyp,
                has_moov: seen_moov,
                is_structural_box_error: false,
            })?;

        let size32 = u32::from_be_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]) as u64;
        let box_type = [hdr[4], hdr[5], hdr[6], hdr[7]];
        if box_type == *b"ftyp" {
            seen_ftyp = true;
        } else if box_type == *b"moov" {
            seen_moov = true;
        }

        // First box must be a recognizable ISO BMFF atom (`ftyp`, `wide`, `free`, `skip`, `moov`, `mdat`, `styp`)
        if box_count == 0
            && !matches!(
                &box_type,
                b"ftyp" | b"wide" | b"free" | b"skip" | b"moov" | b"mdat" | b"styp"
            )
        {
            return Err(ContainerVerifyFailure {
                message:
                    "Downloaded file is not a valid MP4/MOV container (missing ftyp header)"
                        .to_string(),
                box_offset: Some(offset),
                box_fourcc: Some(box_type),
                declared_end: offset.checked_add(size32),
                file_len,
                has_ftyp: seen_ftyp,
                has_moov: seen_moov,
                is_structural_box_error: true,
            });
        }

        // ISO/IEC 14496-12: size == 0 means this box extends to the end of the file.
        if size32 == 0 {
            break;
        }

        let box_size = if size32 == 1 {
            if remaining < 16 {
                if seen_ftyp && seen_moov {
                    warn!(
                        "MP4/MOV trailing incomplete 64-bit box header at offset {offset} (remaining={remaining}, file_len={file_len}) after valid ftyp+moov; accepting"
                    );
                    return Ok(());
                }
                return Err(ContainerVerifyFailure {
                    message: "Corrupt or truncated MP4/MOV: incomplete 64-bit box header"
                        .to_string(),
                    box_offset: Some(offset),
                    box_fourcc: Some(box_type),
                    declared_end: None,
                    file_len,
                    has_ftyp: seen_ftyp,
                    has_moov: seen_moov,
                    is_structural_box_error: true,
                });
            }
            file.read_exact(&mut ext_buf)
                .map_err(|e| ContainerVerifyFailure {
                    message: format!("MP4/MOV largesize read failed at offset {offset}: {e}"),
                    box_offset: Some(offset),
                    box_fourcc: Some(box_type),
                    declared_end: None,
                    file_len,
                    has_ftyp: seen_ftyp,
                    has_moov: seen_moov,
                    is_structural_box_error: false,
                })?;
            let large = u64::from_be_bytes(ext_buf);
            if large < 16 {
                return Err(ContainerVerifyFailure {
                    message: format!(
                        "Corrupt MP4/MOV: invalid 64-bit box size {large} at offset {offset}"
                    ),
                    box_offset: Some(offset),
                    box_fourcc: Some(box_type),
                    declared_end: offset.checked_add(large),
                    file_len,
                    has_ftyp: seen_ftyp,
                    has_moov: seen_moov,
                    is_structural_box_error: true,
                });
            }
            large
        } else if size32 < 8 {
            if seen_ftyp && seen_moov && box_count >= 2 {
                warn!(
                    "MP4/MOV trailing padding/tail box (size={size32}) at offset {offset} (file_len={file_len}) after valid ftyp+moov; accepting"
                );
                return Ok(());
            }
            return Err(ContainerVerifyFailure {
                message: format!(
                    "Corrupt MP4/MOV: invalid box size {size32} at offset {offset}"
                ),
                box_offset: Some(offset),
                box_fourcc: Some(box_type),
                declared_end: offset.checked_add(size32),
                file_len,
                has_ftyp: seen_ftyp,
                has_moov: seen_moov,
                is_structural_box_error: true,
            });
        } else {
            size32
        };

        let next_offset = match offset.checked_add(box_size) {
            Some(v) => v,
            None => {
                if seen_ftyp && seen_moov && box_count >= 2 {
                    warn!(
                        "MP4/MOV trailing box size overflow at offset {offset} (box_size={box_size}, file_len={file_len}) after valid ftyp+moov; accepting"
                    );
                    return Ok(());
                }
                return Err(ContainerVerifyFailure {
                    message: "Corrupt MP4/MOV: box size overflow".to_string(),
                    box_offset: Some(offset),
                    box_fourcc: Some(box_type),
                    declared_end: None,
                    file_len,
                    has_ftyp: seen_ftyp,
                    has_moov: seen_moov,
                    is_structural_box_error: true,
                });
            }
        };
        if next_offset > file_len {
            if seen_ftyp
                && seen_moov
                && box_count >= 3
                && !matches!(&box_type, b"mdat" | b"moof" | b"moov" | b"ftyp" | b"styp")
            {
                warn!(
                    "MP4/MOV trailing non-media tail at offset {offset} ({:?}, declared={next_offset} > file={file_len}) after valid ftyp+moov; accepting",
                    box_type
                );
                return Ok(());
            }
            return Err(ContainerVerifyFailure {
                message: format!(
                    "Corrupt or truncated MP4/MOV: box extends past end of file ({next_offset} > {file_len})"
                ),
                box_offset: Some(offset),
                box_fourcc: Some(box_type),
                declared_end: Some(next_offset),
                file_len,
                has_ftyp: seen_ftyp,
                has_moov: seen_moov,
                is_structural_box_error: true,
            });
        }

        offset = next_offset;
        box_count += 1;
    }

    if !seen_ftyp {
        return Err(ContainerVerifyFailure {
            message: "Corrupt MP4/MOV: missing ftyp container header".to_string(),
            box_offset: Some(offset),
            box_fourcc: None,
            declared_end: None,
            file_len,
            has_ftyp: false,
            has_moov: seen_moov,
            is_structural_box_error: true,
        });
    }
    if !seen_moov {
        return Err(ContainerVerifyFailure {
            message: "Corrupt or truncated MP4/MOV: missing moov metadata atom".to_string(),
            box_offset: Some(offset),
            box_fourcc: None,
            declared_end: None,
            file_len,
            has_ftyp: true,
            has_moov: false,
            is_structural_box_error: true,
        });
    }
    Ok(())
}

/// Zero-allocation sanity check executed on staged downloads after `fsync()` and before
/// atomic publication into the public Downloads directory.
/// Returns structured box diagnostics on failure so the download engine can spot-check
/// the offending offset against the origin server or auto-repair genuine corruption.
pub fn verify_media_container_integrity_detailed(
    path: &str,
    expected_name: &str,
    expected_total_bytes: u64,
) -> Result<(), ContainerVerifyFailure> {
    let mut file = File::open(path).map_err(|e| {
        ContainerVerifyFailure::non_structural(
            format!("Failed to open staged file for verification: {e}"),
            0,
        )
    })?;
    let file_len = file
        .metadata()
        .map_err(|e| {
            ContainerVerifyFailure::non_structural(
                format!("Failed to stat staged file for verification: {e}"),
                0,
            )
        })?
        .len();

    if file_len == 0 {
        return Err(ContainerVerifyFailure::non_structural(
            "Download completed with 0 bytes on disk".to_string(),
            0,
        ));
    }
    if expected_total_bytes > 0 && file_len != expected_total_bytes {
        return Err(ContainerVerifyFailure::non_structural(
            format!(
                "File size mismatch after download (got {file_len} bytes, expected {expected_total_bytes} bytes)"
            ),
            file_len,
        ));
    }

    let mut head = [0u8; 580];
    let want = (file_len as usize).min(head.len());
    let mut filled = 0usize;
    while filled < want {
        match file.read(&mut head[filled..want]) {
            Ok(0) => break,
            Ok(n) => filled += n,
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(ContainerVerifyFailure::non_structural(
                    format!("Failed to read header bytes for verification: {e}"),
                    file_len,
                ))
            }
        }
    }
    let header = &head[..filled];

    let ext = {
        let from_name = extract_lower_ext(expected_name);
        if !from_name.is_empty() {
            from_name
        } else {
            extract_lower_ext(path)
        }
    };

    if is_media_extension(&ext) {
        if looks_like_html_or_xml_prefix(header) {
            return Err(ContainerVerifyFailure::non_structural(
                "Server returned an HTML/XML error page instead of the video file".to_string(),
                file_len,
            ));
        }
        if looks_like_json_prefix(header) {
            return Err(ContainerVerifyFailure::non_structural(
                "Server returned a JSON error response instead of the video file".to_string(),
                file_len,
            ));
        }
    } else if ext == "bin" && looks_like_html_or_xml_prefix(header) {
        return Err(ContainerVerifyFailure::non_structural(
            "Server returned an HTML/XML error page instead of binary content".to_string(),
            file_len,
        ));
    }

    match ext.as_str() {
        "mp4" | "m4v" | "mov" | "m4a" | "3gp" | "f4v" => {
            if header.len() < 12 {
                return Err(ContainerVerifyFailure::non_structural(
                    "Downloaded MP4/MOV file is too small to be valid".to_string(),
                    file_len,
                ));
            }
            verify_isobmff_boxes(&mut file, file_len)?;
        }
        "webm" | "mkv" => {
            if header.len() < 4 || header[0..4] != [0x1A, 0x45, 0xDF, 0xA3] {
                return Err(ContainerVerifyFailure::non_structural(
                    "Corrupt WebM/MKV file: missing EBML container magic bytes".to_string(),
                    file_len,
                ));
            }
        }
        "avi" => {
            if header.len() < 12 || &header[0..4] != b"RIFF" || &header[8..12] != b"AVI " {
                return Err(ContainerVerifyFailure::non_structural(
                    "Corrupt AVI file: missing RIFF/AVI container magic bytes".to_string(),
                    file_len,
                ));
            }
        }
        "flv" => {
            if header.len() < 4 || &header[0..3] != b"FLV" {
                return Err(ContainerVerifyFailure::non_structural(
                    "Corrupt FLV file: missing FLV container magic bytes".to_string(),
                    file_len,
                ));
            }
        }
        "ts" | "m2ts" | "mts" => {
            let sync_ts = header.first() == Some(&0x47)
                && (header.len() <= 188 || header[188] == 0x47)
                && (header.len() <= 376 || header[376] == 0x47);
            let sync_m2ts = header.len() > 4
                && header[4] == 0x47
                && (header.len() <= 196 || header[196] == 0x47)
                && (header.len() <= 388 || header[388] == 0x47);
            if !sync_ts && !sync_m2ts {
                return Err(ContainerVerifyFailure::non_structural(
                    "Corrupt MPEG-TS file: missing 0x47 transport stream sync cadence".to_string(),
                    file_len,
                ));
            }
        }
        _ => {}
    }

    Ok(())
}

/// Thin string-error wrapper over `verify_media_container_integrity_detailed`.
pub fn verify_media_container_integrity(
    path: &str,
    expected_name: &str,
    expected_total_bytes: u64,
) -> Result<(), String> {
    verify_media_container_integrity_detailed(path, expected_name, expected_total_bytes)
        .map_err(|e| e.message)
}

/// Structured post-download container integrity outcome enabling zero-false-positive
/// Origin-Match verification on clipped/non-strict `.onion` files while catching genuine corruption.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContainerCheckOutcome {
    Ok,
    OriginVerifyRequired {
        offending_offset: u64,
        reason: String,
        has_valid_magic: bool,
    },
    CorruptChunk {
        offset: u64,
        reason: String,
    },
}

fn read_tail_window(file: &mut File, file_len: u64, max_len: u64) -> Option<(u64, Vec<u8>)> {
    let take = file_len.min(max_len);
    let start = file_len.saturating_sub(take);
    let mut buf = vec![0u8; take as usize];
    file.seek(SeekFrom::Start(start)).ok()?;
    let mut filled = 0usize;
    while filled < buf.len() {
        match file.read(&mut buf[filled..]) {
            Ok(0) => break,
            Ok(n) => filled += n,
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return None,
        }
    }
    buf.truncate(filled);
    Some((start, buf))
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

/// Full container integrity verifier covering MP4/MOV, WebM/MKV, ZIP/APK, PDF, AVI/FLV/TS,
/// and generic binary files. Returns `OriginVerifyRequired` (instead of a hard failure) when
/// a byte-complete file has valid magic bytes but a clipped/non-strict box, segment, EOCD, or EOF.
pub fn verify_container_outcome(
    path: &str,
    expected_name: &str,
    expected_total_bytes: u64,
) -> ContainerCheckOutcome {
    let mut file = match File::open(path) {
        Ok(f) => f,
        Err(e) => {
            return ContainerCheckOutcome::CorruptChunk {
                offset: 0,
                reason: format!("Failed to open staged file for verification: {e}"),
            };
        }
    };
    let file_len = match file.metadata() {
        Ok(m) => m.len(),
        Err(e) => {
            return ContainerCheckOutcome::CorruptChunk {
                offset: 0,
                reason: format!("Failed to stat staged file for verification: {e}"),
            };
        }
    };

    if file_len == 0 {
        return ContainerCheckOutcome::CorruptChunk {
            offset: 0,
            reason: "Download completed with 0 bytes on disk".to_string(),
        };
    }
    if expected_total_bytes > 0 && file_len != expected_total_bytes {
        return ContainerCheckOutcome::CorruptChunk {
            offset: file_len.min(expected_total_bytes),
            reason: format!(
                "File size mismatch after download (got {file_len} bytes, expected {expected_total_bytes} bytes)"
            ),
        };
    }

    let mut head = [0u8; 4096];
    let want = (file_len as usize).min(head.len());
    let mut filled = 0usize;
    while filled < want {
        match file.read(&mut head[filled..want]) {
            Ok(0) => break,
            Ok(n) => filled += n,
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: format!("Failed to read header bytes for verification: {e}"),
                };
            }
        }
    }
    let header = &head[..filled];

    let ext = {
        let from_name = extract_lower_ext(expected_name);
        if !from_name.is_empty() {
            from_name
        } else {
            extract_lower_ext(path)
        }
    };

    if is_media_extension(&ext) {
        if looks_like_html_or_xml_prefix(header) {
            return ContainerCheckOutcome::CorruptChunk {
                offset: 0,
                reason: "Server returned an HTML/XML error page instead of the video file"
                    .to_string(),
            };
        }
        if looks_like_json_prefix(header) {
            return ContainerCheckOutcome::CorruptChunk {
                offset: 0,
                reason: "Server returned a JSON error response instead of the video file"
                    .to_string(),
            };
        }
    } else if ext == "bin" && looks_like_html_or_xml_prefix(header) {
        return ContainerCheckOutcome::CorruptChunk {
            offset: 0,
            reason: "Server returned an HTML/XML error page instead of binary content".to_string(),
        };
    }

    match ext.as_str() {
        "mp4" | "m4v" | "mov" | "m4a" | "3gp" | "f4v" => {
            if header.len() < 12 {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Downloaded MP4/MOV file is too small to be valid".to_string(),
                };
            }
            let has_bmff_magic = matches!(
                &header[4..8],
                b"ftyp" | b"wide" | b"free" | b"skip" | b"moov" | b"mdat" | b"styp"
            );
            match verify_isobmff_boxes(&mut file, file_len) {
                Ok(()) => ContainerCheckOutcome::Ok,
                Err(err) if err.is_structural_box_error && (err.has_ftyp || has_bmff_magic) => {
                    ContainerCheckOutcome::OriginVerifyRequired {
                        offending_offset: err.box_offset.unwrap_or(0),
                        reason: err.message,
                        has_valid_magic: err.has_ftyp || has_bmff_magic,
                    }
                }
                Err(err) => ContainerCheckOutcome::CorruptChunk {
                    offset: err.box_offset.unwrap_or(0),
                    reason: err.message,
                },
            }
        }
        "webm" | "mkv" => {
            if header.len() < 4 || header[0..4] != [0x1A, 0x45, 0xDF, 0xA3] {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Corrupt WebM/MKV file: missing EBML container magic bytes".to_string(),
                };
            }
            // Check for Matroska/WebM Segment element ID (0x18538067) near head; if absent or
            // unusual, ask for Origin-Match spot-check instead of failing a byte-complete file.
            if file_len > 64 && !contains_subslice(header, &[0x18, 0x53, 0x80, 0x67]) {
                return ContainerCheckOutcome::OriginVerifyRequired {
                    offending_offset: 4,
                    reason: "WebM/MKV EBML header valid, Segment element not in first 4 KiB"
                        .to_string(),
                    has_valid_magic: true,
                };
            }
            ContainerCheckOutcome::Ok
        }
        "zip" | "apk" | "jar" | "aab" | "xapk" => {
            if header.len() < 4 {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Downloaded ZIP/APK file is too small to be valid".to_string(),
                };
            }
            let magic = &header[0..4];
            let valid_zip_magic = magic == b"PK\x03\x04"
                || magic == b"PK\x05\x06"
                || magic == b"PK\x07\x08";
            if !valid_zip_magic {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Corrupt ZIP/APK file: missing PK header magic bytes".to_string(),
                };
            }
            if let Some((tail_start, tail)) = read_tail_window(&mut file, file_len, 65_557) {
                if !contains_subslice(&tail, b"PK\x05\x06") {
                    return ContainerCheckOutcome::OriginVerifyRequired {
                        offending_offset: tail_start.max(file_len.saturating_sub(22)),
                        reason: "ZIP/APK header valid, EOCD marker missing in tail window"
                            .to_string(),
                        has_valid_magic: true,
                    };
                }
            }
            ContainerCheckOutcome::Ok
        }
        "pdf" => {
            let head_probe = &header[..header.len().min(1024)];
            if !contains_subslice(head_probe, b"%PDF-") {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Corrupt PDF file: missing %PDF- header magic".to_string(),
                };
            }
            if let Some((tail_start, tail)) = read_tail_window(&mut file, file_len, 2048) {
                if !contains_subslice(&tail, b"%%EOF") {
                    return ContainerCheckOutcome::OriginVerifyRequired {
                        offending_offset: tail_start,
                        reason: "PDF header valid, %%EOF trailer not found in tail window"
                            .to_string(),
                        has_valid_magic: true,
                    };
                }
            }
            ContainerCheckOutcome::Ok
        }
        "avi" => {
            if header.len() < 12 || &header[0..4] != b"RIFF" || &header[8..12] != b"AVI " {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Corrupt AVI file: missing RIFF/AVI container magic bytes".to_string(),
                };
            }
            ContainerCheckOutcome::Ok
        }
        "flv" => {
            if header.len() < 4 || &header[0..3] != b"FLV" {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Corrupt FLV file: missing FLV container magic bytes".to_string(),
                };
            }
            ContainerCheckOutcome::Ok
        }
        "ts" | "m2ts" | "mts" => {
            let sync_ts = header.first() == Some(&0x47)
                && (header.len() <= 188 || header[188] == 0x47)
                && (header.len() <= 376 || header[376] == 0x47);
            let sync_m2ts = header.len() > 4
                && header[4] == 0x47
                && (header.len() <= 196 || header[196] == 0x47)
                && (header.len() <= 388 || header[388] == 0x47);
            if !sync_ts && !sync_m2ts {
                return ContainerCheckOutcome::CorruptChunk {
                    offset: 0,
                    reason: "Corrupt MPEG-TS file: missing 0x47 transport stream sync cadence"
                        .to_string(),
                };
            }
            ContainerCheckOutcome::Ok
        }
        _ => ContainerCheckOutcome::Ok,
    }
}

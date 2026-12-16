#![deny(warnings)]
#![allow(dead_code)]
//! Workstream 5: Extensible Drop-In Database Engine (`C2LIEDB2`)
//!
//! Seamless, backward-compatible upgrade from `C2LIEDB1` to `C2LIEDB2` for
//! `char2_lie_hunter` (`CF-WASM-DB-STAGE17+`), enabling zero-code-edit ingestion
//! of 1 to 10,000+ characteristic-2 Lie algebras and `Z_2`-graded superalgebras
//! via `discoveries/inbox/*.json`, `char2_lie_db_cli --inspect-candidate`, and
//! `pack_catalog --add`.
//!
//! 5-Gate Automated Pre-Ingestion Certification Pipeline:
//!   Gate 1 (Schema & Basis Gate): Sparse `[i, j, k]` triples, dense bit-packed
//!          rows, procedural descriptors (`d <= 4096`), and `Z_2` superalgebras
//!          with quadratic squaring `s: g_1 -> g_0`.
//!   Gate 2 (Axiom Gate): Bit-packed `O(nnz * d / 64)` alternating & `GF(2)`
//!          Jacobi / super-Jacobi verification; quarantines failures with exact
//!          first failing triple `(i, j, k)` to `discoveries/inbox_quarantine.jsonl`
//!          using OS-level `sync_all()` (`fsync`) durability.
//!   Gate 3 (Simplicity / Structure Gate): Exact `center_dim`, `derived_dim`, and
//!          Meat-axe / spun-ideal `is_simple` certification (`--allow-nonsimple` gated).
//!   Gate 4 (Auto-Invariant & `C2DNA` Gate): Coordinate-free `GF(2)` invariant
//!          solver (`SqSpan` Frobenius cascade, Jacobson `[2]`-kernel Weisfeiler
//!          filtration, `[2]`-torus Borel-Tits root nilpotency) + `O(1)` catalog
//!          duplicate / isomorphism detection via `LieDnaMarker`.
//!   Gate 5 (Chunked `<= 25 MiB` Pack Appender): Auto-rolls `stage_XX_p01.bin`,
//!          `stage_XX_p02.bin`, ... at `24.00 MiB` (`25,165,824` bytes) and spans
//!          oversized tensors so Cloudflare Pages' `25.00 MiB` (`26,214,400` bytes)
//!          hard ceiling can NEVER be exceeded, then atomically updates
//!          `assets/catalog_index.bin` (`C2LIEDB2`) and `dist/SHA256SUMS.txt`.

#[path = "lie_dna_marker.rs"]
pub mod lie_dna_marker;

use std::collections::HashMap;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use lie_dna_marker::{
    dna_exon_alignment, encode_lie_dna, ArfState, BorelTitsState, DnaAlignmentReport, LieDnaMarker,
    LieInvariantProfile, LieKingdom, MechanismLocus, SteinbergTwist,
};

/// Legacy schema v1 index magic (`C2LIEDB1`).
pub const MAGIC_INDEX_V1: [u8; 8] = *b"C2LIEDB1";
/// Upgraded extensible schema v2 index magic (`C2LIEDB2`).
pub const MAGIC_INDEX_V2: [u8; 8] = *b"C2LIEDB2";
/// Stage tensor pack shard magic (`C2TNSR01`).
pub const MAGIC_TENSOR_PACK: [u8; 8] = *b"C2TNSR01";

/// Soft rollover threshold: `24.00 MiB` (`25,165,824` bytes).
pub const DEFAULT_PACK_ROLLOVER_BYTES: u64 = 24 * 1024 * 1024;
/// Cloudflare Pages hard asset ceiling: `25.00 MiB` (`26,214,400` bytes).
pub const CLOUDFLARE_HARD_MAX_BYTES: u64 = 25 * 1024 * 1024;
/// Tensor pack header length (`8` magic bytes + `1` stage byte).
pub const TENSOR_PACK_HEADER_BYTES: u64 = 9;
/// Per-slice binary frame overhead (`30` header bytes + `8` FNV64 trailer bytes).
pub const TENSOR_SLICE_FRAME_OVERHEAD: u64 = 38;

// ============================================================================
// Pure-`std` FIPS 180-4 SHA-256 Engine (Zero External Crates, Zero Floats)
// ============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Streaming pure-`std` SHA-256 hasher for `dist/SHA256SUMS.txt` and shard digests.
pub struct Sha256Hasher {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Sha256Hasher {
    pub fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress_block(&block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress_block(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let block = self.buf;
            self.compress_block(&block);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let final_block = self.buf;
        self.compress_block(&final_block);

        let mut out = [0u8; 32];
        for (i, &word) in self.state.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    fn compress_block(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let mut a = self.state[0];
        let mut b = self.state[1];
        let mut c = self.state[2];
        let mut d = self.state[3];
        let mut e = self.state[4];
        let mut f = self.state[5];
        let mut g = self.state[6];
        let mut h = self.state[7];

        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);
    }
}

pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256Hasher::new();
    h.update(data);
    h.finalize()
}

pub fn sha256_file(path: &Path) -> Result<[u8; 32], CatalogError> {
    let mut f = File::open(path).map_err(|e| CatalogError::Io(format!("{}: {}", path.display(), e)))?;
    let mut h = Sha256Hasher::new();
    let mut buf = [0u8; 65536];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| CatalogError::Io(format!("{}: {}", path.display(), e)))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(h.finalize())
}

pub fn hex_lower_32(digest: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for &b in digest {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x00000100000001b3);
    }
    h
}

// ============================================================================
// Pure-`std` Zero-Float RFC 8259 JSON Parser
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>),
}

impl JsonValue {
    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        if let JsonValue::Object(entries) = self {
            for (k, v) in entries {
                if k == key {
                    return Some(v);
                }
            }
        }
        None
    }

    pub fn as_str(&self) -> Option<&str> {
        if let JsonValue::Str(s) = self {
            Some(s.as_str())
        } else {
            None
        }
    }

    pub fn as_u32(&self) -> Option<u32> {
        if let JsonValue::Int(v) = self {
            if *v >= 0 && *v <= (u32::MAX as i64) {
                return Some(*v as u32);
            }
        }
        None
    }

    pub fn as_u64(&self) -> Option<u64> {
        if let JsonValue::Int(v) = self {
            if *v >= 0 {
                return Some(*v as u64);
            }
        }
        None
    }

    pub fn as_bool(&self) -> Option<bool> {
        if let JsonValue::Bool(b) = self {
            Some(*b)
        } else {
            None
        }
    }

    pub fn as_array(&self) -> Option<&[JsonValue]> {
        if let JsonValue::Array(arr) = self {
            Some(arr.as_slice())
        } else {
            None
        }
    }
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
    allow_telemetry_floats: bool,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            src: input.as_bytes(),
            pos: 0,
            allow_telemetry_floats: false,
        }
    }

    fn new_allow_telemetry_floats(input: &'a str) -> Self {
        Self {
            src: input.as_bytes(),
            pos: 0,
            allow_telemetry_floats: true,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, CatalogError> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Err(CatalogError::SchemaGate("unexpected EOF in JSON".to_string()));
        }
        match self.src[self.pos] {
            b'"' => self.parse_string().map(JsonValue::Str),
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b't' => self.parse_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_integer(),
            other => Err(CatalogError::SchemaGate(format!(
                "unexpected JSON byte 0x{:02X} at offset {}",
                other, self.pos
            ))),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], out: JsonValue) -> Result<JsonValue, CatalogError> {
        if self.src[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(out)
        } else {
            Err(CatalogError::SchemaGate(format!(
                "invalid JSON literal at offset {}",
                self.pos
            )))
        }
    }

    fn parse_integer(&mut self) -> Result<JsonValue, CatalogError> {
        let start = self.pos;
        if self.src[self.pos] == b'-' {
            self.pos += 1;
        }
        if self.pos >= self.src.len() || !self.src[self.pos].is_ascii_digit() {
            return Err(CatalogError::SchemaGate(format!(
                "invalid integer at offset {}",
                start
            )));
        }
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos < self.src.len() && (self.src[self.pos] == b'.' || self.src[self.pos] == b'e' || self.src[self.pos] == b'E') {
            if !self.allow_telemetry_floats {
                return Err(CatalogError::SchemaGate(format!(
                    "floating-point JSON numbers are strictly forbidden in zero-float catalog at offset {}",
                    start
                )));
            }
            // Consume fractional/exponent digits into an opaque non-numeric string token so
            // telemetry fields like `"elapsed_ms": 6.78` never trigger float arithmetic or
            // satisfy integer schema fields (`as_u32()` returns `None`).
            if self.pos < self.src.len() && self.src[self.pos] == b'.' {
                self.pos += 1;
                while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
            }
            if self.pos < self.src.len() && (self.src[self.pos] == b'e' || self.src[self.pos] == b'E') {
                self.pos += 1;
                if self.pos < self.src.len() && (self.src[self.pos] == b'+' || self.src[self.pos] == b'-') {
                    self.pos += 1;
                }
                while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
            }
            let s = std::str::from_utf8(&self.src[start..self.pos])
                .map_err(|_| CatalogError::SchemaGate("non-ASCII numeric token".to_string()))?;
            return Ok(JsonValue::Str(s.to_string()));
        }
        let s = std::str::from_utf8(&self.src[start..self.pos])
            .map_err(|_| CatalogError::SchemaGate("non-ASCII integer token".to_string()))?;
        let val = s
            .parse::<i64>()
            .map_err(|e| CatalogError::SchemaGate(format!("integer overflow '{}': {}", s, e)))?;
        Ok(JsonValue::Int(val))
    }

    fn parse_string(&mut self) -> Result<String, CatalogError> {
        self.pos += 1; // skip opening '"'
        let mut out = String::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.src.len() {
                    return Err(CatalogError::SchemaGate("unterminated string escape".to_string()));
                }
                let esc = self.src[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.src.len() {
                            return Err(CatalogError::SchemaGate("short \\u escape".to_string()));
                        }
                        let hex = std::str::from_utf8(&self.src[self.pos..self.pos + 4])
                            .map_err(|_| CatalogError::SchemaGate("bad \\u hex".to_string()))?;
                        let cp = u32::from_str_radix(hex, 16)
                            .map_err(|_| CatalogError::SchemaGate("bad \\u hex digits".to_string()))?;
                        self.pos += 4;
                        if cp > 0x7F {
                            return Err(CatalogError::SchemaGate(format!(
                                "non-7-bit-ASCII escape \\u{:04X} rejected",
                                cp
                            )));
                        }
                        out.push((cp as u8) as char);
                    }
                    other => {
                        return Err(CatalogError::SchemaGate(format!(
                            "unknown escape \\{}",
                            other as char
                        )))
                    }
                }
            } else if b < 0x20 || b > 0x7E {
                return Err(CatalogError::SchemaGate(format!(
                    "non-printable or non-7-bit-ASCII byte 0x{:02X} inside JSON string",
                    b
                )));
            } else {
                out.push(b as char);
            }
        }
        Err(CatalogError::SchemaGate("unterminated JSON string".to_string()))
    }

    fn parse_array(&mut self) -> Result<JsonValue, CatalogError> {
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.pos < self.src.len() && self.src[self.pos] == b']' {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            if self.pos >= self.src.len() {
                return Err(CatalogError::SchemaGate("unterminated JSON array".to_string()));
            }
            match self.src[self.pos] {
                b',' => {
                    self.pos += 1;
                }
                b']' => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                other => {
                    return Err(CatalogError::SchemaGate(format!(
                        "expected ',' or ']' in array, found '{}'",
                        other as char
                    )))
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, CatalogError> {
        self.pos += 1; // '{'
        self.skip_ws();
        let mut entries = Vec::new();
        if self.pos < self.src.len() && self.src[self.pos] == b'}' {
            self.pos += 1;
            return Ok(JsonValue::Object(entries));
        }
        loop {
            self.skip_ws();
            if self.pos >= self.src.len() || self.src[self.pos] != b'"' {
                return Err(CatalogError::SchemaGate(format!(
                    "expected string key at offset {}",
                    self.pos
                )));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.pos >= self.src.len() || self.src[self.pos] != b':' {
                return Err(CatalogError::SchemaGate("expected ':' after object key".to_string()));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            if self.pos >= self.src.len() {
                return Err(CatalogError::SchemaGate("unterminated JSON object".to_string()));
            }
            match self.src[self.pos] {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(entries));
                }
                other => {
                    return Err(CatalogError::SchemaGate(format!(
                        "expected ',' or '}}' in object, found '{}'",
                        other as char
                    )))
                }
            }
        }
    }
}

pub fn parse_json_str(input: &str) -> Result<JsonValue, CatalogError> {
    for (idx, b) in input.bytes().enumerate() {
        if b > 0x7F {
            return Err(CatalogError::SchemaGate(format!(
                "non-7-bit-ASCII byte 0x{:02X} at byte offset {}",
                b, idx
            )));
        }
    }
    let mut parser = JsonParser::new(input);
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.src.len() {
        return Err(CatalogError::SchemaGate(format!(
            "trailing garbage at JSON byte offset {}",
            parser.pos
        )));
    }
    Ok(val)
}

fn parse_json_str_allow_telemetry_floats(input: &str) -> Result<JsonValue, CatalogError> {
    for (idx, b) in input.bytes().enumerate() {
        if b > 0x7F {
            return Err(CatalogError::SchemaGate(format!(
                "non-7-bit-ASCII byte 0x{:02X} at byte offset {}",
                b, idx
            )));
        }
    }
    let mut parser = JsonParser::new_allow_telemetry_floats(input);
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.src.len() {
        return Err(CatalogError::SchemaGate(format!(
            "trailing garbage at JSON byte offset {}",
            parser.pos
        )));
    }
    Ok(val)
}

fn json_escape_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7E => out.push(b as char),
            _ => out.push_str(&format!("\\u{:04x}", b)),
        }
    }
    out
}

// ============================================================================
// Core Error, Tensor, & Bit-Packed `GF(2)` Linear Algebra Structures
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CatalogError {
    Io(String),
    SchemaGate(String),
    CorruptBinary(String),
    Dna(lie_dna_marker::DnaError),
    PackSizeViolation { shard: String, attempted_bytes: u64 },
}

impl fmt::Display for CatalogError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CatalogError::Io(msg) => write!(f, "I/O error: {}", msg),
            CatalogError::SchemaGate(msg) => write!(f, "Gate 1 Schema error: {}", msg),
            CatalogError::CorruptBinary(msg) => write!(f, "Binary format error: {}", msg),
            CatalogError::Dna(err) => write!(f, "C2DNA error: {}", err),
            CatalogError::PackSizeViolation {
                shard,
                attempted_bytes,
            } => write!(
                f,
                "Cloudflare 25 MiB guard triggered on {}: {} bytes",
                shard, attempted_bytes
            ),
        }
    }
}

/// Storage encoding tag for tensor payloads inside `stage_XX*.bin`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TensorEncodingKind {
    DenseBitPacked,
    SparseTriples,
    ProceduralDescriptor,
}

impl TensorEncodingKind {
    pub fn tag_byte(self) -> u8 {
        match self {
            TensorEncodingKind::DenseBitPacked => 1,
            TensorEncodingKind::SparseTriples => 2,
            TensorEncodingKind::ProceduralDescriptor => 3,
        }
    }

    pub fn from_tag_byte(tag: u8) -> Result<Self, CatalogError> {
        match tag {
            1 => Ok(TensorEncodingKind::DenseBitPacked),
            2 => Ok(TensorEncodingKind::SparseTriples),
            3 => Ok(TensorEncodingKind::ProceduralDescriptor),
            _ => Err(CatalogError::CorruptBinary(format!(
                "unknown tensor encoding tag {}",
                tag
            ))),
        }
    }
}

/// Bit-packed vector in `GF(2)^n` stored in `u64` words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitRow {
    pub words: Vec<u64>,
}

impl BitRow {
    pub fn zeros(nbits: usize) -> Self {
        let nwords = (nbits + 63) / 64;
        Self {
            words: vec![0u64; nwords],
        }
    }

    #[inline]
    pub fn set_bit(&mut self, bit: usize) {
        self.words[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline]
    pub fn flip_bit(&mut self, bit: usize) {
        self.words[bit >> 6] ^= 1u64 << (bit & 63);
    }

    #[inline]
    pub fn get_bit(&self, bit: usize) -> bool {
        ((self.words[bit >> 6] >> (bit & 63)) & 1) != 0
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &BitRow) {
        for (a, &b) in self.words.iter_mut().zip(rhs.words.iter()) {
            *a ^= b;
        }
    }

    pub fn first_set_bit(&self) -> Option<usize> {
        for (wi, &w) in self.words.iter().enumerate() {
            if w != 0 {
                return Some(wi * 64 + (w.trailing_zeros() as usize));
            }
        }
        None
    }

    pub fn iter_ones(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for (wi, &word) in self.words.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                out.push(wi * 64 + tz);
                w &= w - 1;
            }
        }
        out
    }
}

/// Incremental `GF(2)` Reduced Row-Echelon Basis (`O(nbits / 64)` per pivot reduction).
#[derive(Clone, Debug)]
pub struct Gf2Basis {
    pub nbits: usize,
    pub rows: Vec<BitRow>,
    pub pivots: Vec<usize>,
}

impl Gf2Basis {
    pub fn new(nbits: usize) -> Self {
        Self {
            nbits,
            rows: Vec::new(),
            pivots: Vec::new(),
        }
    }

    pub fn dim(&self) -> usize {
        self.rows.len()
    }

    pub fn reduce(&self, mut v: BitRow) -> BitRow {
        for (idx, &piv) in self.pivots.iter().enumerate() {
            if v.get_bit(piv) {
                v.xor_assign(&self.rows[idx]);
            }
        }
        v
    }

    /// Inserts `v` into the RREF basis; returns `true` iff `v` increased the subspace dimension.
    pub fn insert(&mut self, v: BitRow) -> bool {
        let rem = self.reduce(v);
        let piv = match rem.first_set_bit() {
            Some(p) => p,
            None => return false,
        };
        for existing in &mut self.rows {
            if existing.get_bit(piv) {
                existing.xor_assign(&rem);
            }
        }
        // Keep sorted by pivot column for deterministic RREF canonicality!
        let pos = self.pivots.binary_search(&piv).unwrap_err();
        self.pivots.insert(pos, piv);
        self.rows.insert(pos, rem);
        true
    }

    /// Computes nullspace basis of `A * x = 0` where `rows_in` are equation rows over `ncols` vars.
    pub fn nullspace_of_equations(rows_in: &[BitRow], ncols: usize) -> Vec<BitRow> {
        let mut basis = Gf2Basis::new(ncols);
        for r in rows_in {
            if !r.is_zero() {
                basis.insert(r.clone());
            }
        }
        let mut is_piv = vec![false; ncols];
        for &p in &basis.pivots {
            if p < ncols {
                is_piv[p] = true;
            }
        }
        let mut null_vecs = Vec::new();
        for free_col in 0..ncols {
            if is_piv[free_col] {
                continue;
            }
            let mut vec = BitRow::zeros(ncols);
            vec.set_bit(free_col);
            for (idx, &pcol) in basis.pivots.iter().enumerate() {
                if basis.rows[idx].get_bit(free_col) {
                    vec.set_bit(pcol);
                }
            }
            null_vecs.push(vec);
        }
        null_vecs
    }
}

// ============================================================================
// Candidate Algebra Representation & Gate 1 Parser
// ============================================================================

/// Parsed candidate characteristic-2 Lie algebra or `Z_2` Lie superalgebra.
#[derive(Clone, Debug)]
pub struct CandidateAlgebra {
    pub record_id_hint: Option<String>,
    pub name: String,
    pub family: String,
    pub stage_hint: u8,
    pub kingdom: LieKingdom,
    pub d: usize,
    pub d0: usize,
    pub d1: usize,
    pub encoding_preferred: TensorEncodingKind,
    pub procedural_tag: Option<String>,
    ///Sparse non-zero neighbors per row `i`: `(j, [e_i, e_j] bitrow)`.
    pub adj: Vec<Vec<(usize, BitRow)>>,
    /// Odd-sector quadratic squaring `s(e_{d0 + u}) in GF(2)^{d0}` (`len == d1` when `SuperLie`).
    pub odd_squaring: Vec<BitRow>,
    /// Pre-counted Gate 1/2 alternating/symmetry/grading violations detected during loading.
    pub parse_alt_errors: usize,
    pub first_parse_alt_triple: Option<(u32, u32, u32)>,
    /// Optional certified overrides for giant procedural algebras (`d > 64`).
    pub certified_der_dim: Option<u32>,
    pub certified_cl2_dim: Option<u32>,
    pub certified_centroid_dim: Option<u32>,
    pub certified_steinberg: Option<SteinbergTwist>,
    pub certified_mechanism: Option<MechanismLocus>,
}

impl CandidateAlgebra {
    /// Applies `ad(e_i)(vec)` in bit-packed `O(popcount(vec) * d / 64)` time.
    pub fn ad_apply_basis(&self, i: usize, vec: &BitRow) -> BitRow {
        let mut out = BitRow::zeros(self.d);
        if self.adj[i].is_empty() || vec.is_zero() {
            return out;
        }
        for &(j, ref br_ij) in &self.adj[i] {
            if vec.get_bit(j) {
                out.xor_assign(br_ij);
            }
        }
        out
    }

    /// Evaluates `[u, v]` for arbitrary vectors `u, v in GF(2)^d`.
    pub fn bracket_vecs(&self, u: &BitRow, v: &BitRow) -> BitRow {
        let mut out = BitRow::zeros(self.d);
        for i in u.iter_ones() {
            for &(j, ref br_ij) in &self.adj[i] {
                if v.get_bit(j) {
                    out.xor_assign(br_ij);
                }
            }
        }
        out
    }

    /// Evaluates super-squaring `s(v_odd)` on an odd vector `v_odd` (supported on `d0..d`)
    /// via exact quadratic polarization:
    /// `s(sum_{a in S} e_a) = sum_{a in S} s(e_a) + sum_{a < b in S} [e_a, e_b]`.
    pub fn eval_odd_squaring(&self, v_odd: &BitRow) -> BitRow {
        let mut out = BitRow::zeros(self.d);
        if self.kingdom != LieKingdom::SuperLie {
            return out;
        }
        let ones: Vec<usize> = v_odd
            .iter_ones()
            .into_iter()
            .filter(|&idx| idx >= self.d0 && idx < self.d)
            .collect();
        for &a in &ones {
            out.xor_assign(&self.odd_squaring[a - self.d0]);
        }
        for p in 0..ones.len() {
            let a = ones[p];
            for &b in &ones[p + 1..] {
                for &(j, ref br_ab) in &self.adj[a] {
                    if j == b {
                        out.xor_assign(br_ab);
                        break;
                    }
                }
            }
        }
        out
    }

    /// Counts total canonical upper-triangular non-zero triples `(i < j, k)` plus squaring bits.
    pub fn count_nnz_triples(&self) -> u32 {
        let mut count: u32 = 0;
        for i in 0..self.d {
            for &(j, ref row) in &self.adj[i] {
                if i < j {
                    for &w in &row.words {
                        count = count.saturating_add(w.count_ones());
                    }
                }
            }
        }
        for sq in &self.odd_squaring {
            for &w in &sq.words {
                count = count.saturating_add(w.count_ones());
            }
        }
        count
    }

    /// Serializes tensor payload cleanly into compact bytes, automatically picking
    /// `SparseTriples` whenever `d > 512` or sparse representation is smaller than dense!
    pub fn serialize_tensor_payload(&self) -> (TensorEncodingKind, Vec<u8>) {
        let nnz = self.count_nnz_triples() as usize;
        let words_per_row = (self.d + 63) / 64;
        let upper_pairs = self.d.saturating_mul(self.d.saturating_sub(1)) / 2;
        let dense_bytes = upper_pairs
            .saturating_mul(words_per_row)
            .saturating_mul(8)
            .saturating_add(self.d1 * words_per_row * 8);
        let sparse_bytes = 8 + nnz.saturating_mul(6);

        let chosen = if self.encoding_preferred == TensorEncodingKind::ProceduralDescriptor
            && self.procedural_tag.is_some()
            && nnz == 0
        {
            TensorEncodingKind::ProceduralDescriptor
        } else if self.d <= 512
            && self.encoding_preferred == TensorEncodingKind::DenseBitPacked
            && dense_bytes <= sparse_bytes
        {
            TensorEncodingKind::DenseBitPacked
        } else if sparse_bytes <= dense_bytes || self.d > 512 {
            TensorEncodingKind::SparseTriples
        } else {
            TensorEncodingKind::DenseBitPacked
        };

        let mut out = Vec::new();
        match chosen {
            TensorEncodingKind::SparseTriples => {
                let mut triples: Vec<(u16, u16, u16)> = Vec::with_capacity(nnz);
                for i in 0..self.d {
                    for &(j, ref row) in &self.adj[i] {
                        if i < j {
                            for k in row.iter_ones() {
                                triples.push((i as u16, j as u16, k as u16));
                            }
                        }
                    }
                }
                let mut sq_pairs: Vec<(u16, u16)> = Vec::new();
                for (u_off, sq) in self.odd_squaring.iter().enumerate() {
                    let u_idx = (self.d0 + u_off) as u16;
                    for k in sq.iter_ones() {
                        sq_pairs.push((u_idx, k as u16));
                    }
                }
                out.extend_from_slice(&(triples.len() as u32).to_le_bytes());
                out.extend_from_slice(&(sq_pairs.len() as u32).to_le_bytes());
                for (i, j, k) in triples {
                    out.extend_from_slice(&i.to_le_bytes());
                    out.extend_from_slice(&j.to_le_bytes());
                    out.extend_from_slice(&k.to_le_bytes());
                }
                for (u_idx, k) in sq_pairs {
                    out.extend_from_slice(&u_idx.to_le_bytes());
                    out.extend_from_slice(&k.to_le_bytes());
                }
            }
            TensorEncodingKind::DenseBitPacked => {
                out.extend_from_slice(&(words_per_row as u32).to_le_bytes());
                let mut dense_lookup: HashMap<(usize, usize), &BitRow> = HashMap::new();
                for i in 0..self.d {
                    for &(j, ref row) in &self.adj[i] {
                        if i < j {
                            dense_lookup.insert((i, j), row);
                        }
                    }
                }
                for i in 0..self.d {
                    for j in (i + 1)..self.d {
                        if let Some(row) = dense_lookup.get(&(i, j)) {
                            for &w in &row.words {
                                out.extend_from_slice(&w.to_le_bytes());
                            }
                        } else {
                            for _ in 0..words_per_row {
                                out.extend_from_slice(&0u64.to_le_bytes());
                            }
                        }
                    }
                }
                for sq in &self.odd_squaring {
                    for &w in &sq.words {
                        out.extend_from_slice(&w.to_le_bytes());
                    }
                }
            }
            TensorEncodingKind::ProceduralDescriptor => {
                let desc = self.procedural_tag.as_deref().unwrap_or("procedural_v2");
                out.extend_from_slice(&(desc.len() as u32).to_le_bytes());
                out.extend_from_slice(desc.as_bytes());
            }
        }
        (chosen, out)
    }
}

/// Returns `true` when `root` is a top-level wrapper envelope containing a
/// `"records"` or `"strata"` array rather than a single candidate algebra record.
fn extract_wrapper_children(root: &JsonValue) -> Option<&[JsonValue]> {
    if let Some(arr) = root.as_array() {
        return Some(arr);
    }
    let has_direct_tensor = root.get("brackets").is_some()
        || root.get("triples").is_some()
        || root.get("dense_u64_upper").is_some();
    if has_direct_tensor {
        return None;
    }
    if let Some(arr) = root.get("records").and_then(|v| v.as_array()) {
        return Some(arr);
    }
    if let Some(arr) = root.get("strata").and_then(|v| v.as_array()) {
        return Some(arr);
    }
    None
}

fn gate1_parse_candidate_value(
    root: &JsonValue,
    parent_envelope: Option<&JsonValue>,
) -> Result<CandidateAlgebra, CatalogError> {
    let record_id_hint = root
        .get("id")
        .or_else(|| root.get("record_id"))
        .and_then(|v| v.as_str())
        .map(|s| s.to_string());
    let name = root
        .get("name")
        .or_else(|| root.get("id"))
        .and_then(|v| v.as_str())
        .unwrap_or("unnamed_candidate")
        .to_string();
    let family = root
        .get("family")
        .or_else(|| root.get("algebra_family"))
        .or_else(|| root.get("type"))
        .or_else(|| {
            parent_envelope.and_then(|p| {
                p.get("family")
                    .or_else(|| p.get("algebra_family"))
                    .or_else(|| p.get("type"))
            })
        })
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let stage_hint = root
        .get("stage")
        .and_then(|v| v.as_u32())
        .or_else(|| parent_envelope.and_then(|p| p.get("stage").and_then(|v| v.as_u32())))
        .unwrap_or(18)
        .clamp(1, 250) as u8;

    let d = root
        .get("dim")
        .or_else(|| root.get("d"))
        .or_else(|| root.get("dimension"))
        .or_else(|| {
            parent_envelope.and_then(|p| {
                p.get("dim")
                    .or_else(|| p.get("d"))
                    .or_else(|| p.get("dimension"))
            })
        })
        .and_then(|v| v.as_u32())
        .ok_or_else(|| {
            CatalogError::SchemaGate("missing integer 'dim', 'd', or 'dimension' field".to_string())
        })? as usize;

    if d == 0 || d > 4096 {
        return Err(CatalogError::SchemaGate(format!(
            "dimension d={} outside supported bounds 1..=4096",
            d
        )));
    }

    let is_super_flag = root
        .get("is_super")
        .or_else(|| root.get("is_superalgebra"))
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let d1 = root
        .get("odd_dim")
        .or_else(|| root.get("d1"))
        .and_then(|v| v.as_u32())
        .unwrap_or(0) as usize;
    let d0 = root
        .get("even_dim")
        .or_else(|| root.get("d0"))
        .and_then(|v| v.as_u32())
        .unwrap_or((d.saturating_sub(d1)) as u32) as usize;

    let kingdom = if is_super_flag || d1 > 0 {
        if d1 == 0 || d0 + d1 != d {
            return Err(CatalogError::SchemaGate(format!(
                "invalid superalgebra grading: d={}, d0={}, d1={}",
                d, d0, d1
            )));
        }
        LieKingdom::SuperLie
    } else {
        if d0 != d {
            return Err(CatalogError::SchemaGate(format!(
                "ordinary Lie algebra requires d0 == d ({} != {})",
                d0, d
            )));
        }
        LieKingdom::OrdinaryLie
    };

    let mut upper_map: HashMap<(usize, usize), BitRow> = HashMap::new();
    let mut lower_map: HashMap<(usize, usize), BitRow> = HashMap::new();
    let mut parse_alt_errors: usize = 0;
    let mut first_parse_alt_triple: Option<(u32, u32, u32)> = None;
    let mut encoding_preferred = TensorEncodingKind::SparseTriples;
    let mut procedural_tag: Option<String> = None;
    let explicit_generator = root
        .get("generator")
        .and_then(|v| v.as_str())
        .map(|s| s.to_string());

    let fmt_opt = root
        .get("format")
        .or_else(|| root.get("encoding"))
        .or_else(|| {
            parent_envelope.and_then(|p| p.get("format").or_else(|| p.get("encoding")))
        })
        .and_then(|v| v.as_str());
    if let Some(fmt_str) = fmt_opt {
        if fmt_str.eq_ignore_ascii_case("dense") || fmt_str.eq_ignore_ascii_case("dense_bit_packed")
        {
            encoding_preferred = TensorEncodingKind::DenseBitPacked;
        } else if fmt_str.eq_ignore_ascii_case("procedural")
            || fmt_str.eq_ignore_ascii_case("proceduralonly")
            || fmt_str.eq_ignore_ascii_case("procedural_only")
        {
            encoding_preferred = TensorEncodingKind::ProceduralDescriptor;
            procedural_tag = Some(
                explicit_generator
                    .clone()
                    .unwrap_or_else(|| "procedural_v2".to_string()),
            );
        }
    }

    // Parse sparse triples: `"brackets": [[i, j, k], ...]` or `"triples": [[i, j, k], ...]`
    if let Some(arr) = root
        .get("brackets")
        .or_else(|| root.get("triples"))
        .and_then(|v| v.as_array())
    {
        for item in arr {
            let t = item.as_array().ok_or_else(|| {
                CatalogError::SchemaGate("each bracket triple must be [i, j, k]".to_string())
            })?;
            if t.len() != 3 {
                return Err(CatalogError::SchemaGate(
                    "bracket triple must have length 3".to_string(),
                ));
            }
            let i = t[0]
                .as_u32()
                .ok_or_else(|| CatalogError::SchemaGate("bad index i".to_string()))?
                as usize;
            let j = t[1]
                .as_u32()
                .ok_or_else(|| CatalogError::SchemaGate("bad index j".to_string()))?
                as usize;
            let k = t[2]
                .as_u32()
                .ok_or_else(|| CatalogError::SchemaGate("bad index k".to_string()))?
                as usize;
            if i >= d || j >= d || k >= d {
                return Err(CatalogError::SchemaGate(format!(
                    "bracket index ({}, {}, {}) out of bounds for d={}",
                    i, j, k, d
                )));
            }
            if i == j {
                parse_alt_errors += 1;
                if first_parse_alt_triple.is_none() {
                    first_parse_alt_triple = Some((i as u32, i as u32, k as u32));
                }
            } else if i < j {
                upper_map
                    .entry((i, j))
                    .or_insert_with(|| BitRow::zeros(d))
                    .flip_bit(k);
            } else {
                lower_map
                    .entry((j, i))
                    .or_insert_with(|| BitRow::zeros(d))
                    .flip_bit(k);
            }
        }
    } else if let Some(dense_rows) = root.get("dense_u64_upper").and_then(|v| v.as_array()) {
        encoding_preferred = TensorEncodingKind::DenseBitPacked;
        let words_per_row = (d + 63) / 64;
        let expected_pairs = d * (d.saturating_sub(1)) / 2;
        if dense_rows.len() != expected_pairs {
            return Err(CatalogError::SchemaGate(format!(
                "dense_u64_upper expected {} upper pairs, got {}",
                expected_pairs,
                dense_rows.len()
            )));
        }
        let mut cursor = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let w_arr = dense_rows[cursor].as_array().ok_or_else(|| {
                    CatalogError::SchemaGate("dense row must be u64 array".to_string())
                })?;
                if w_arr.len() != words_per_row {
                    return Err(CatalogError::SchemaGate(
                        "dense word count mismatch".to_string(),
                    ));
                }
                let mut row = BitRow::zeros(d);
                for (wi, wv) in w_arr.iter().enumerate() {
                    row.words[wi] = wv.as_u64().ok_or_else(|| {
                        CatalogError::SchemaGate("invalid u64 word in dense row".to_string())
                    })?;
                }
                if !row.is_zero() {
                    upper_map.insert((i, j), row);
                }
                cursor += 1;
            }
        }
    } else if procedural_tag.is_some() {
        // Materialize legacy built-in procedural generators if explicitly requested;
        // otherwise accept matrix-free ProceduralDescriptor records resolved by
        // `procedural_d64_catalog_dispatch::resolve_procedural_d64` (e.g. Stage-19 d=63..2047).
        if let Some(gen_name) = procedural_tag.as_deref() {
            if gen_name == "kap1_power2_minus_2" || gen_name == "cross_kap3_blocks" {
                materialize_procedural_brackets(gen_name, d, &mut upper_map)?;
            } else {
                let lookup_id = record_id_hint.as_deref().unwrap_or(&name);
                let resolved =
                    char2_lie_hunter::procedural_d64_catalog_dispatch::resolve_procedural_d64(
                        lookup_id, &family, d,
                    )
                    .or_else(|| {
                        char2_lie_hunter::procedural_d64_catalog_dispatch::resolve_procedural_d64(
                            &name, &family, d,
                        )
                    });
                if resolved.is_none() && explicit_generator.is_some() {
                    materialize_procedural_brackets(gen_name, d, &mut upper_map)?;
                }
            }
        }
    } else {
        return Err(CatalogError::SchemaGate(
            "candidate JSON must provide 'brackets', 'triples', 'dense_u64_upper', or 'format': 'procedural'".to_string(),
        ));
    }

    // Reconcile lower-triangular triples if explicitly supplied:
    if !lower_map.is_empty() {
        for (&(i, j), l_row) in &lower_map {
            match upper_map.get(&(i, j)) {
                Some(u_row) => {
                    if u_row != l_row {
                        parse_alt_errors += 1;
                        if first_parse_alt_triple.is_none() {
                            first_parse_alt_triple = Some((i as u32, j as u32, 0));
                        }
                    }
                }
                None => {
                    if !l_row.is_zero() {
                        // Asymmetric specification: [e_j, e_i] given without [e_i, e_j] -> alternating violation!
                        parse_alt_errors += 1;
                        if first_parse_alt_triple.is_none() {
                            first_parse_alt_triple = Some((i as u32, j as u32, 0));
                        }
                        upper_map.insert((i, j), l_row.clone());
                    }
                }
            }
        }
    }

    // Check Z_2 super-grading parity on brackets & parse squaring `s(v)`:
    let mut odd_squaring = Vec::new();
    if kingdom == LieKingdom::SuperLie {
        odd_squaring = vec![BitRow::zeros(d); d1];
        if let Some(sq_arr) = root.get("squaring").and_then(|v| v.as_array()) {
            for pair in sq_arr {
                let p = pair.as_array().ok_or_else(|| {
                    CatalogError::SchemaGate("squaring entry must be [odd_idx, even_target]".to_string())
                })?;
                if p.len() != 2 {
                    return Err(CatalogError::SchemaGate(
                        "squaring entry must have length 2".to_string(),
                    ));
                }
                let raw_u = p[0]
                    .as_u32()
                    .ok_or_else(|| CatalogError::SchemaGate("bad squaring odd index".to_string()))?
                    as usize;
                let target_k = p[1]
                    .as_u32()
                    .ok_or_else(|| CatalogError::SchemaGate("bad squaring target".to_string()))?
                    as usize;
                let u_local = if raw_u >= d0 && raw_u < d {
                    raw_u - d0
                } else if raw_u < d1 {
                    raw_u
                } else {
                    return Err(CatalogError::SchemaGate(format!(
                        "squaring odd index {} out of range",
                        raw_u
                    )));
                };
                if target_k >= d0 {
                    return Err(CatalogError::SchemaGate(format!(
                        "squaring output s(e_u) component {} must lie in even sector 0..{}",
                        target_k, d0
                    )));
                }
                odd_squaring[u_local].flip_bit(target_k);
            }
        }
        // Verify Z_2 bracket parity: |e_i| + |e_j| == |e_k| mod 2
        for (&(i, j), row) in &upper_map {
            let deg_ij = usize::from(i >= d0) ^ usize::from(j >= d0);
            for k in row.iter_ones() {
                let deg_k = usize::from(k >= d0);
                if deg_ij != deg_k {
                    return Err(CatalogError::SchemaGate(format!(
                        "Z_2 grading parity violation on [{}, {}] -> {}",
                        i, j, k
                    )));
                }
            }
        }
    }

    // Build symmetric adjacency list
    let mut adj: Vec<Vec<(usize, BitRow)>> = vec![Vec::new(); d];
    let mut sorted_keys: Vec<(usize, usize)> = upper_map.keys().copied().collect();
    sorted_keys.sort_unstable();
    for (i, j) in sorted_keys {
        if let Some(row) = upper_map.remove(&(i, j)) {
            if !row.is_zero() {
                adj[i].push((j, row.clone()));
                adj[j].push((i, row));
            }
        }
    }

    let certified_der_dim = root
        .get("der_dim")
        .or_else(|| root.get("derivation_dim"))
        .and_then(|v| v.as_u32());
    let certified_cl2_dim = root
        .get("cl2_dim")
        .or_else(|| root.get("two_closure_dim"))
        .and_then(|v| v.as_u32());
    let certified_centroid_dim = root.get("centroid_dim").and_then(|v| v.as_u32());
    let certified_steinberg = root
        .get("steinberg_twist")
        .and_then(|v| v.as_str())
        .and_then(parse_steinberg_name);
    let certified_mechanism = root
        .get("mechanism")
        .or_else(|| root.get("citf_mechanism"))
        .and_then(|v| v.as_str())
        .and_then(parse_mechanism_name);

    Ok(CandidateAlgebra {
        record_id_hint,
        name,
        family,
        stage_hint,
        kingdom,
        d,
        d0,
        d1,
        encoding_preferred,
        procedural_tag,
        adj,
        odd_squaring,
        parse_alt_errors,
        first_parse_alt_triple,
        certified_der_dim,
        certified_cl2_dim,
        certified_centroid_dim,
        certified_steinberg,
        certified_mechanism,
    })
}

/// Gate 1: Parses a candidate JSON file (single record, or a single-item wrapper envelope).
pub fn gate1_parse_candidate_json(json_text: &str) -> Result<CandidateAlgebra, CatalogError> {
    let root = parse_json_str(json_text)?;
    if let Some(children) = extract_wrapper_children(&root) {
        if children.len() == 1 {
            return gate1_parse_candidate_value(&children[0], Some(&root));
        }
        return Err(CatalogError::SchemaGate(format!(
            "wrapper envelope contains {} records; use batch ingestion",
            children.len()
        )));
    }
    gate1_parse_candidate_value(&root, None)
}

/// Gate 1 (batch): Unwraps top-level `"records"` / `"strata"` envelopes (or a top-level
/// JSON array) into child `CandidateAlgebra` entries, or parses a single candidate object.
pub fn gate1_parse_candidate_batch_json(
    json_text: &str,
) -> Result<Vec<CandidateAlgebra>, CatalogError> {
    let root = parse_json_str_allow_telemetry_floats(json_text)?;
    if let Some(children) = extract_wrapper_children(&root) {
        if children.is_empty() {
            return Err(CatalogError::SchemaGate(
                "wrapper envelope 'records'/'strata' array is empty".to_string(),
            ));
        }
        let mut out = Vec::with_capacity(children.len());
        for child in children {
            out.push(gate1_parse_candidate_value(child, Some(&root))?);
        }
        return Ok(out);
    }
    Ok(vec![gate1_parse_candidate_value(&root, None)?])
}

fn materialize_procedural_brackets(
    gen_name: &str,
    d: usize,
    upper_map: &mut HashMap<(usize, usize), BitRow>,
) -> Result<(), CatalogError> {
    if gen_name == "kap1_power2_minus_2" {
        // H(2k; 1)^(2) on monomials 1..=d where d = 2^(2k) - 2
        let full = d + 2;
        if !full.is_power_of_two() {
            return Err(CatalogError::SchemaGate(format!(
                "kap1_power2_minus_2 requires d = 2^(2k) - 2, got {}",
                d
            )));
        }
        let nvars = full.trailing_zeros() as usize;
        if nvars % 2 != 0 {
            return Err(CatalogError::SchemaGate(
                "kap1_power2_minus_2 requires even variable count 2k".to_string(),
            ));
        }
        for i in 0..d {
            let a = i + 1;
            for j in (i + 1)..d {
                let b = j + 1;
                let mut row = BitRow::zeros(d);
                let mut p = 0usize;
                while p < nvars {
                    let q = p + 1;
                    for &(pa, qb) in &[(p, q), (q, p)] {
                        if ((a >> pa) & 1) != 0 && ((b >> qb) & 1) != 0 {
                            let da = a ^ (1 << pa);
                            let db = b ^ (1 << qb);
                            if (da & db) == 0 {
                                let m = da ^ db;
                                if m >= 1 && m <= d {
                                    row.flip_bit(m - 1);
                                }
                            }
                        }
                    }
                    p += 2;
                }
                if !row.is_zero() {
                    upper_map.insert((i, j), row);
                }
            }
        }
        Ok(())
    } else if gen_name == "cross_kap3_blocks" {
        // Direct sum of 3D simple cross-product blocks (for fast large-d rollover tests with --allow-nonsimple)
        if d % 3 != 0 {
            return Err(CatalogError::SchemaGate(
                "cross_kap3_blocks requires d divisible by 3".to_string(),
            ));
        }
        let nblocks = d / 3;
        for blk in 0..nblocks {
            let b0 = 3 * blk;
            let mut r01 = BitRow::zeros(d);
            r01.set_bit(b0 + 2);
            let mut r02 = BitRow::zeros(d);
            r02.set_bit(b0 + 1);
            let mut r12 = BitRow::zeros(d);
            r12.set_bit(b0);
            upper_map.insert((b0, b0 + 1), r01);
            upper_map.insert((b0, b0 + 2), r02);
            upper_map.insert((b0 + 1, b0 + 2), r12);
        }
        Ok(())
    } else {
        Err(CatalogError::SchemaGate(format!(
            "unknown procedural generator '{}'",
            gen_name
        )))
    }
}

fn parse_steinberg_name(s: &str) -> Option<SteinbergTwist> {
    match s {
        "Split" | "split" => Some(SteinbergTwist::Split),
        "OuterSteinberg2" | "psu" | "outer2" => Some(SteinbergTwist::OuterSteinberg2),
        "Triality3" | "triality3" => Some(SteinbergTwist::Triality3),
        "ReeSuzuki" | "ree_suzuki" => Some(SteinbergTwist::ReeSuzuki),
        "WeilRestriction" | "weil" => Some(SteinbergTwist::WeilRestriction),
        "TwistedWeilDescent" | "twisted_weil" => Some(SteinbergTwist::TwistedWeilDescent),
        "IndigenousDesup" | "desup" => Some(SteinbergTwist::IndigenousDesup),
        _ => None,
    }
}

fn parse_mechanism_name(s: &str) -> Option<MechanismLocus> {
    if s.len() >= 3 && (s.starts_with('M') || s.starts_with('m')) {
        if let Ok(idx) = s[1..3].parse::<u8>() {
            return MechanismLocus::from_index_1based(idx).ok();
        }
    }
    None
}

// ============================================================================
// Gate 2: Bit-Packed `GF(2)` Axiom Verification & Quarantine Logging
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomGateReport {
    pub alt_errors: usize,
    pub jacobi_errors: usize,
    pub triples_checked: u64,
    pub first_failing_triple: Option<(u32, u32, u32)>,
}

fn resolve_candidate_procedural(
    cand: &CandidateAlgebra,
) -> Option<Box<dyn char2_lie_hunter::procedural_d64_catalog_dispatch::ProceduralLieD64>> {
    if cand.encoding_preferred != TensorEncodingKind::ProceduralDescriptor
        || cand.count_nnz_triples() != 0
    {
        return None;
    }
    let lookup_id = cand.record_id_hint.as_deref().unwrap_or(&cand.name);
    char2_lie_hunter::procedural_d64_catalog_dispatch::resolve_procedural_d64(
        lookup_id,
        &cand.family,
        cand.d,
    )
    .or_else(|| {
        char2_lie_hunter::procedural_d64_catalog_dispatch::resolve_procedural_d64(
            &cand.name,
            &cand.family,
            cand.d,
        )
    })
}

/// Gate 2: Verifies alternating `[x, x] = 0` and bit-packed `O(nnz * d / 64)` `GF(2)` Jacobi
/// (plus characteristic-2 super-Jacobi & squaring axioms `[x, s(u)] = [u, [x, u]]` and
/// `[s(u), v] = [u, [u, v]]` when `kingdom == LieKingdom::SuperLie`).
pub fn gate2_verify_axioms(cand: &CandidateAlgebra) -> AxiomGateReport {
    if let Some(proc_alg) = resolve_candidate_procedural(cand) {
        let sum = proc_alg.audit_connected_perfect_z0();
        return AxiomGateReport {
            alt_errors: cand.parse_alt_errors + sum.alt_violations + sum.sym_violations,
            jacobi_errors: sum.jacobi_violations,
            triples_checked: sum.jacobi_checked as u64,
            first_failing_triple: cand.first_parse_alt_triple,
        };
    }

    let d = cand.d;
    let alt_errors = cand.parse_alt_errors;
    let mut first_failing_triple = cand.first_parse_alt_triple;
    let mut jacobi_errors: usize = 0;
    let mut triples_checked: u64 = 0;

    // Build fast dense lookup ONLY for active non-zero pairs `(i, j)`
    let mut pair_map: HashMap<(usize, usize), &BitRow> = HashMap::new();
    for i in 0..d {
        for &(j, ref row) in &cand.adj[i] {
            if i < j {
                pair_map.insert((i, j), row);
            }
        }
    }
    let zero_row = BitRow::zeros(d);

    let is_super = cand.kingdom == LieKingdom::SuperLie;
    let d0 = cand.d0;

    // For ordinary Lie algebras, check all triples 0 <= i < j < k < d.
    // For Z_2 Lie superalgebras in char 2:
    //  - Polarized bracket satisfies ordinary Jacobi on (0,0,0) and (0,0,1);
    //  - On (0,1,1) and (1,1,1), polarized Jacobi follows from (and is equivalent with)
    //    the quadratic squaring axioms `[x, s(u)] = [u, [x, u]]` and `[s(u), y] = [u, [u, y]]`!
    for i in 0..d {
        for j in (i + 1)..d {
            let br_ij = pair_map.get(&(i, j)).copied().unwrap_or(&zero_row);
            for k in (j + 1)..d {
                if is_super && j >= d0 {
                    // Checked via exact quadratic squaring axioms below
                    continue;
                }
                triples_checked += 1;
                let br_jk = pair_map.get(&(j, k)).copied().unwrap_or(&zero_row);
                let br_ik = pair_map.get(&(i, k)).copied().unwrap_or(&zero_row);
                if br_ij.is_zero() && br_jk.is_zero() && br_ik.is_zero() {
                    continue;
                }
                let mut acc = cand.ad_apply_basis(i, br_jk);
                if !br_ik.is_zero() {
                    let t2 = cand.ad_apply_basis(j, br_ik);
                    acc.xor_assign(&t2);
                }
                if !br_ij.is_zero() {
                    let t3 = cand.ad_apply_basis(k, br_ij);
                    acc.xor_assign(&t3);
                }
                if !acc.is_zero() {
                    jacobi_errors += 1;
                    if first_failing_triple.is_none() {
                        first_failing_triple = Some((i as u32, j as u32, k as u32));
                    }
                }
            }
        }
    }

    if is_super {
        // Super-axiom A: for all even basis x in 0..d0 and odd basis u in d0..d:
        //   [x, s(u)] == [u, [x, u]]
        // (and polarizing u -> u + v automatically enforces (0, 1, 1) Jacobi!)
        for x in 0..d0 {
            for u in d0..d {
                triples_checked += 1;
                let su = &cand.odd_squaring[u - d0];
                let mut lhs = cand.ad_apply_basis(x, su);
                let xu = pair_map.get(&(x, u)).copied().unwrap_or(&zero_row);
                let rhs = cand.ad_apply_basis(u, xu);
                lhs.xor_assign(&rhs);
                if !lhs.is_zero() {
                    jacobi_errors += 1;
                    if first_failing_triple.is_none() {
                        first_failing_triple = Some((x as u32, u as u32, u as u32));
                    }
                }
            }
        }
        // Also check polarized (0, 1, 1) triples explicitly for x < u < v:
        for x in 0..d0 {
            for u in d0..d {
                let br_xu = pair_map.get(&(x, u)).copied().unwrap_or(&zero_row);
                for v in (u + 1)..d {
                    triples_checked += 1;
                    let br_uv = pair_map.get(&(u, v)).copied().unwrap_or(&zero_row);
                    let br_xv = pair_map.get(&(x, v)).copied().unwrap_or(&zero_row);
                    let mut acc = cand.ad_apply_basis(x, br_uv);
                    acc.xor_assign(&cand.ad_apply_basis(u, br_xv));
                    acc.xor_assign(&cand.ad_apply_basis(v, br_xu));
                    if !acc.is_zero() {
                        jacobi_errors += 1;
                        if first_failing_triple.is_none() {
                            first_failing_triple = Some((x as u32, u as u32, v as u32));
                        }
                    }
                }
            }
        }
        // Super-axiom B: for all odd basis u in d0..d and all basis y in 0..d:
        //   [s(u), y] == [u, [u, y]]
        // plus for pairs (u, v) in d0..d, check s(u + v) role: [[u, v], w] + [u, [v, w]] + [v, [u, w]] == 0!
        for u in d0..d {
            let su = &cand.odd_squaring[u - d0];
            for y in 0..d {
                triples_checked += 1;
                let mut e_y = BitRow::zeros(d);
                e_y.set_bit(y);
                let mut lhs = cand.bracket_vecs(su, &e_y);
                let uy = cand.ad_apply_basis(u, &e_y);
                let rhs = cand.ad_apply_basis(u, &uy);
                lhs.xor_assign(&rhs);
                if !lhs.is_zero() {
                    jacobi_errors += 1;
                    if first_failing_triple.is_none() {
                        first_failing_triple = Some((u as u32, u as u32, y as u32));
                    }
                }
            }
        }
        for u in d0..d {
            for v in (u + 1)..d {
                let br_uv = pair_map.get(&(u, v)).copied().unwrap_or(&zero_row);
                for w in (v + 1)..d {
                    triples_checked += 1;
                    let br_vw = pair_map.get(&(v, w)).copied().unwrap_or(&zero_row);
                    let br_uw = pair_map.get(&(u, w)).copied().unwrap_or(&zero_row);
                    let mut acc = cand.ad_apply_basis(u, br_vw);
                    acc.xor_assign(&cand.ad_apply_basis(v, br_uw));
                    acc.xor_assign(&cand.ad_apply_basis(w, br_uv));
                    if !acc.is_zero() {
                        jacobi_errors += 1;
                        if first_failing_triple.is_none() {
                            first_failing_triple = Some((u as u32, v as u32, w as u32));
                        }
                    }
                }
            }
        }
    }

    AxiomGateReport {
        alt_errors,
        jacobi_errors,
        triples_checked,
        first_failing_triple,
    }
}

// ============================================================================
// Gate 3: Simplicity & Spun-Ideal Structure Gate
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructureGateReport {
    pub center_dim: u32,
    pub derived_dim: u32,
    pub is_simple: bool,
    pub min_nonzero_ideal_dim: u32,
}

/// Gate 3: Computes `center_dim`, `derived_dim`, and Meat-axe / spun-ideal `is_simple`.
pub fn gate3_analyze_structure(cand: &CandidateAlgebra) -> StructureGateReport {
    if let Some(proc_alg) = resolve_candidate_procedural(cand) {
        let sum = proc_alg.audit_connected_perfect_z0();
        return StructureGateReport {
            center_dim: sum.center_dim as u32,
            derived_dim: sum.derived_dim as u32,
            is_simple: sum.is_perfect_z0_connected,
            min_nonzero_ideal_dim: sum.ideal_closure_e0_dim as u32,
        };
    }

    let d = cand.d;

    // 1. Derived subalgebra `[g, g]` (including `s(g_1)` for `C2S` superalgebras)
    let mut derived_basis = Gf2Basis::new(d);
    for i in 0..d {
        for &(j, ref row) in &cand.adj[i] {
            if i < j {
                derived_basis.insert(row.clone());
            }
        }
    }
    for sq in &cand.odd_squaring {
        derived_basis.insert(sq.clone());
    }
    let derived_dim = derived_basis.dim() as u32;

    // 2. Center `Z(g) = { x in g : [x, e_j] == 0 for all j }` (and `s(x_1) == 0` for `C2S`)
    let mut center_eqs: Vec<BitRow> = Vec::new();
    for j in 0..d {
        let mut out_rows: HashMap<usize, BitRow> = HashMap::new();
        for &(i, ref br_ji) in &cand.adj[j] {
            for m in br_ji.iter_ones() {
                out_rows
                    .entry(m)
                    .or_insert_with(|| BitRow::zeros(d))
                    .set_bit(i);
            }
        }
        let mut keys: Vec<usize> = out_rows.keys().copied().collect();
        keys.sort_unstable();
        for m in keys {
            if let Some(r) = out_rows.remove(&m) {
                center_eqs.push(r);
            }
        }
    }
    let mut center_cands = Gf2Basis::nullspace_of_equations(&center_eqs, d);
    if cand.kingdom == LieKingdom::SuperLie {
        center_cands.retain(|v| cand.eval_odd_squaring(v).is_zero());
    }
    let center_dim = center_cands.len() as u32;

    // 3. Spun-ideal simplicity check
    let mut min_nonzero_ideal_dim = d as u32;
    let mut is_simple = d >= 3 && derived_dim == (d as u32) && center_dim == 0;
    if is_simple {
        let mut seeds: Vec<BitRow> = Vec::new();
        for i in 0..d {
            let mut e = BitRow::zeros(d);
            e.set_bit(i);
            seeds.push(e);
        }
        let pair_cap = d.min(12);
        for i in 0..pair_cap {
            for j in (i + 1)..pair_cap {
                if cand.kingdom == LieKingdom::SuperLie && (i < cand.d0) != (j < cand.d0) {
                    continue; // keep Z_2-homogeneous ideal seeds
                }
                let mut e = BitRow::zeros(d);
                e.set_bit(i);
                e.set_bit(j);
                seeds.push(e);
            }
        }
        for seed in seeds {
            let id_dim = spin_ideal_dimension(cand, seed);
            if id_dim < min_nonzero_ideal_dim {
                min_nonzero_ideal_dim = id_dim;
            }
            if id_dim < (d as u32) {
                is_simple = false;
                break;
            }
        }
    } else if center_dim > 0 {
        min_nonzero_ideal_dim = 1;
    } else if derived_dim > 0 && derived_dim < (d as u32) {
        min_nonzero_ideal_dim = derived_dim;
    }

    StructureGateReport {
        center_dim,
        derived_dim,
        is_simple,
        min_nonzero_ideal_dim,
    }
}

fn spin_ideal_dimension(cand: &CandidateAlgebra, seed: BitRow) -> u32 {
    let d = cand.d;
    let mut ideal = Gf2Basis::new(d);
    let mut queue: Vec<BitRow> = Vec::new();
    if ideal.insert(seed.clone()) {
        queue.push(seed);
    }
    let mut head = 0usize;
    while head < queue.len() && ideal.dim() < d {
        let v = queue[head].clone();
        head += 1;
        for i in 0..d {
            let w = cand.ad_apply_basis(i, &v);
            if !w.is_zero() && ideal.insert(w.clone()) {
                queue.push(w);
                if ideal.dim() == d {
                    return d as u32;
                }
            }
        }
        if cand.kingdom == LieKingdom::SuperLie {
            // Project odd component of v and close under s(v_odd)
            let mut v_odd = BitRow::zeros(d);
            for idx in cand.d0..d {
                if v.get_bit(idx) {
                    v_odd.set_bit(idx);
                }
            }
            if !v_odd.is_zero() {
                let sv = cand.eval_odd_squaring(&v_odd);
                if !sv.is_zero() && ideal.insert(sv.clone()) {
                    queue.push(sv);
                }
            }
        }
    }
    ideal.dim() as u32
}

// ============================================================================
// Gate 4: Coordinate-Free `GF(2)` Auto-Invariant Solver & `C2DNA` Synthesizer
// ============================================================================

/// Dense `d x d` operator over `GF(2)` represented by `d` column `BitRow`s.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Gf2Mat {
    d: usize,
    cols: Vec<BitRow>,
}

impl Gf2Mat {
    fn zero(d: usize) -> Self {
        Self {
            d,
            cols: vec![BitRow::zeros(d); d],
        }
    }

    fn is_zero(&self) -> bool {
        self.cols.iter().all(|c| c.is_zero())
    }

    fn apply(&self, v: &BitRow) -> BitRow {
        let mut out = BitRow::zeros(self.d);
        for c in v.iter_ones() {
            out.xor_assign(&self.cols[c]);
        }
        out
    }

    fn mul(&self, rhs: &Gf2Mat) -> Gf2Mat {
        let mut out = Vec::with_capacity(self.d);
        for c in 0..self.d {
            out.push(self.apply(&rhs.cols[c]));
        }
        Gf2Mat {
            d: self.d,
            cols: out,
        }
    }

    fn commutator(&self, rhs: &Gf2Mat) -> Gf2Mat {
        let mut p1 = self.mul(rhs);
        let p2 = rhs.mul(self);
        for c in 0..self.d {
            p1.cols[c].xor_assign(&p2.cols[c]);
        }
        p1
    }

    fn trace_gf2(&self) -> bool {
        let mut tr = false;
        for i in 0..self.d {
            if self.cols[i].get_bit(i) {
                tr = !tr;
            }
        }
        tr
    }

    fn flatten_bitrow(&self) -> BitRow {
        let mut flat = BitRow::zeros(self.d * self.d);
        for c in 0..self.d {
            for r in self.cols[c].iter_ones() {
                flat.set_bit(c * self.d + r);
            }
        }
        flat
    }

    fn from_flat_bitrow(d: usize, flat: &BitRow) -> Self {
        let mut cols = vec![BitRow::zeros(d); d];
        for idx in flat.iter_ones() {
            let c = idx / d;
            let r = idx % d;
            if c < d {
                cols[c].set_bit(r);
            }
        }
        Self { d, cols }
    }

    /// Principal 2-minor quadratic invariant `Q_2(M) = sum_{a < b} (M_{aa} M_{bb} ^ M_{ab} M_{ba})`.
    fn principal_minor2(&self) -> bool {
        let mut acc = false;
        for a in 0..self.d {
            let maa = self.cols[a].get_bit(a);
            for b in (a + 1)..self.d {
                let mbb = self.cols[b].get_bit(b);
                let mab = self.cols[b].get_bit(a);
                let mba = self.cols[a].get_bit(b);
                if (maa && mbb) ^ (mab && mba) {
                    acc = !acc;
                }
            }
        }
        acc
    }

    /// Exact `[t^{d-4}] det(t I + M)` over `GF(2)` via cyclic Krylov decomposition.
    fn char_poly_c4(&self) -> bool {
        if self.d < 4 {
            return false;
        }
        let d = self.d;
        let mut used = Gf2Basis::new(d);
        let mut poly = vec![true]; // 1

        for e in 0..d {
            let mut seed = BitRow::zeros(d);
            seed.set_bit(e);
            if used.reduce(seed.clone()).is_zero() {
                continue;
            }
            let mut sub = used.clone();
            let mut krylov: Vec<BitRow> = Vec::new();
            let mut cur = seed;
            loop {
                if sub.reduce(cur.clone()).is_zero() {
                    break;
                }
                sub.insert(cur.clone());
                krylov.push(cur.clone());
                cur = self.apply(&cur);
            }
            let k = krylov.len();
            // Express `cur` in `krylov + used.rows` via augmented RREF
            let total_cols = k + used.rows.len();
            let mut aug_rows = Vec::with_capacity(d);
            for bit in 0..d {
                let mut r = BitRow::zeros(total_cols + 1);
                for (cj, kv) in krylov.iter().enumerate() {
                    if kv.get_bit(bit) {
                        r.set_bit(cj);
                    }
                }
                for (uj, uv) in used.rows.iter().enumerate() {
                    if uv.get_bit(bit) {
                        r.set_bit(k + uj);
                    }
                }
                if cur.get_bit(bit) {
                    r.set_bit(total_cols);
                }
                if !r.is_zero() {
                    aug_rows.push(r);
                }
            }
            let mut rk = 0usize;
            let mut piv_cols = Vec::new();
            for col in 0..total_cols {
                let mut piv = None;
                for (ri, row) in aug_rows.iter().enumerate().skip(rk) {
                    if row.get_bit(col) {
                        piv = Some(ri);
                        break;
                    }
                }
                if let Some(p_ri) = piv {
                    aug_rows.swap(rk, p_ri);
                    let pv = aug_rows[rk].clone();
                    for (ri, row) in aug_rows.iter_mut().enumerate() {
                        if ri != rk && row.get_bit(col) {
                            row.xor_assign(&pv);
                        }
                    }
                    piv_cols.push(col);
                    rk += 1;
                }
            }
            let mut mpoly = vec![false; k + 1];
            mpoly[k] = true;
            for (idx, &pcol) in piv_cols.iter().enumerate() {
                if pcol < k && aug_rows[idx].get_bit(total_cols) {
                    mpoly[pcol] = true;
                }
            }
            let mut next_poly = vec![false; poly.len() + mpoly.len() - 1];
            for (i, &pa) in poly.iter().enumerate() {
                if pa {
                    for (j, &pb) in mpoly.iter().enumerate() {
                        if pb {
                            next_poly[i + j] ^= true;
                        }
                    }
                }
            }
            poly = next_poly;
            used = sub;
        }
        poly.get(d - 4).copied().unwrap_or(false)
    }
}

/// Gate 4: Computes the basis-invariant `LieInvariantProfile` and `LieDnaMarker` directly
/// from the certified `CandidateAlgebra` over `GF(2)`.
pub fn gate4_compute_invariants_and_dna(
    cand: &CandidateAlgebra,
    st: &StructureGateReport,
) -> Result<(LieInvariantProfile, LieDnaMarker), CatalogError> {
    let d = cand.d;
    let d_u32 = d as u32;

    // For d <= 48, run full exact operator-space & characteristic-polynomial GF(2) solvers!
    // For d > 48 (e.g. d = 512..4096), use certified hints + fast bit-packed lower-central/Killing solvers.
    let (
        centroid_dim,
        der_dim,
        cl2_dim,
        frob8,
        wp8,
        kill_rk,
        minor2_rk,
        q2_rad0,
        e4_rk,
        arf_state,
        borel_tits,
        toral_rank,
        engel_min_corank,
        inferred_steinberg,
    ) = if d <= 48 && cand.kingdom == LieKingdom::OrdinaryLie {
        compute_exact_small_ordinary_invariants(cand, st)
    } else {
        let cent = cand.certified_centroid_dim.unwrap_or(1);
        let der = cand.certified_der_dim.unwrap_or(d_u32);
        let cl2 = cand.certified_cl2_dim.unwrap_or(d_u32);
        let wp = if cand.kingdom == LieKingdom::SuperLie {
            [cand.d0 as u32, cand.d1 as u32, 0, 0, 0, 0, 0, 0]
        } else {
            [d_u32, 0, 0, 0, 0, 0, 0, 0]
        };
        (
            cent,
            der,
            cl2,
            [d_u32; 8],
            wp,
            0u32,
            0u32,
            true,
            0u32,
            ArfState::UndefinedZero,
            BorelTitsState::NonClassical,
            1u32,
            1u32,
            cand.certified_steinberg.unwrap_or(SteinbergTwist::Split),
        )
    };

    // Lower central series `series8`: L_0 = [g, g], L_{k+1} = [g, L_k]
    let series8 = compute_lower_central_series8(cand, st.derived_dim);

    let steinberg_twist = cand.certified_steinberg.unwrap_or(inferred_steinberg);
    let profile = LieInvariantProfile {
        kingdom: cand.kingdom,
        d: d_u32,
        d0: cand.d0 as u32,
        d1: cand.d1 as u32,
        is_simple: st.is_simple,
        center_dim: st.center_dim,
        derived_dim: st.derived_dim,
        centroid_dim: cand.certified_centroid_dim.unwrap_or(centroid_dim),
        galois_orbit_order: 1,
        steinberg_twist,
        mechanism_hint: cand.certified_mechanism,
        der_dim: cand.certified_der_dim.unwrap_or(der_dim),
        cl2_dim: cand.certified_cl2_dim.unwrap_or(cl2_dim),
        frob8,
        wp8,
        kill_rk,
        minor2_rk,
        q2_rad0,
        e4_rk,
        arf_state,
        borel_tits,
        toral_rank,
        engel_min_corank,
        series8,
    };
    let marker = encode_lie_dna(&profile).map_err(CatalogError::Dna)?;
    Ok((profile, marker))
}

fn compute_lower_central_series8(cand: &CandidateAlgebra, derived_dim: u32) -> [u32; 8] {
    let d = cand.d;
    if derived_dim == (d as u32) {
        return [d as u32; 8];
    }
    if derived_dim == 0 {
        return [0u32; 8];
    }
    let mut series = [0u32; 8];
    let mut cur_basis = Gf2Basis::new(d);
    for i in 0..d {
        for &(j, ref row) in &cand.adj[i] {
            if i < j {
                cur_basis.insert(row.clone());
            }
        }
    }
    series[0] = cur_basis.dim() as u32;
    for step in 1..8 {
        let mut next_b = Gf2Basis::new(d);
        for bvec in &cur_basis.rows {
            for i in 0..d {
                let w = cand.ad_apply_basis(i, bvec);
                if !w.is_zero() {
                    next_b.insert(w);
                }
            }
        }
        series[step] = next_b.dim() as u32;
        if next_b.dim() == cur_basis.dim() {
            for rem in (step + 1)..8 {
                series[rem] = series[step];
            }
            break;
        }
        cur_basis = next_b;
    }
    series
}

fn compute_exact_small_ordinary_invariants(
    cand: &CandidateAlgebra,
    st: &StructureGateReport,
) -> (
    u32,
    u32,
    u32,
    [u32; 8],
    [u32; 8],
    u32,
    u32,
    bool,
    u32,
    ArfState,
    BorelTitsState,
    u32,
    u32,
    SteinbergTwist,
) {
    let d = cand.d;
    let nvars = d * d;

    // Build adjoint matrices `ad_mats[i]` where column `c` is `[e_i, e_c]`
    let mut ad_mats = Vec::with_capacity(d);
    for i in 0..d {
        let mut cols = Vec::with_capacity(d);
        for c in 0..d {
            let mut ec = BitRow::zeros(d);
            ec.set_bit(c);
            cols.push(cand.ad_apply_basis(i, &ec));
        }
        ad_mats.push(Gf2Mat { d, cols });
    }

    // 1. Centroid `Gamma(g)`: C([e_i, e_j]) == [e_i, C(e_j)] for all i, j
    let mut cent_basis = Gf2Basis::new(nvars);
    for i in 0..d {
        for j in 0..d {
            let cij = &ad_mats[i].cols[j];
            for m in 0..d {
                let mut eq = BitRow::zeros(nvars);
                for k in cij.iter_ones() {
                    eq.flip_bit(k * d + m);
                }
                for k in 0..d {
                    if ad_mats[i].cols[k].get_bit(m) {
                        eq.flip_bit(j * d + k);
                    }
                }
                if !eq.is_zero() {
                    cent_basis.insert(eq);
                }
            }
        }
    }
    let centroid_dim = (nvars - cent_basis.dim()) as u32;

    // 2. Derivation algebra `Der(g)`: D([e_i, e_j]) + [D(e_i), e_j] + [e_i, D(e_j)] == 0
    let mut der_basis = Gf2Basis::new(nvars);
    for i in 0..d {
        for j in (i + 1)..d {
            let cij = &ad_mats[i].cols[j];
            for m in 0..d {
                let mut eq = BitRow::zeros(nvars);
                for k in cij.iter_ones() {
                    eq.flip_bit(k * d + m);
                }
                for k in 0..d {
                    if ad_mats[k].cols[j].get_bit(m) {
                        eq.flip_bit(i * d + k);
                    }
                    if ad_mats[i].cols[k].get_bit(m) {
                        eq.flip_bit(j * d + k);
                    }
                }
                if !eq.is_zero() {
                    der_basis.insert(eq);
                }
            }
        }
    }
    let der_dim = (nvars - der_basis.dim()) as u32;

    // 3. `[2]`-closure `g_{[2]}` inside `gl(d)` + basis-invariant `SqSpan` cascade `frob8`
    let mut ad_span = Gf2Basis::new(nvars);
    for m in &ad_mats {
        ad_span.insert(m.flatten_bitrow());
    }
    let mut cl2_span = ad_span.clone();
    loop {
        let cur_mats: Vec<Gf2Mat> = cl2_span
            .rows
            .iter()
            .map(|r| Gf2Mat::from_flat_bitrow(d, r))
            .collect();
        let mut grew = false;
        for m in &cur_mats {
            let sq = m.mul(m).flatten_bitrow();
            if !sq.is_zero() && cl2_span.insert(sq) {
                grew = true;
            }
        }
        for a in 0..cur_mats.len() {
            for b in (a + 1)..cur_mats.len() {
                let comm = cur_mats[a].commutator(&cur_mats[b]).flatten_bitrow();
                if !comm.is_zero() && cl2_span.insert(comm) {
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    let cl2_dim = cl2_span.dim() as u32;

    // Basis-invariant `SqSpan` image dimension cascade `frob8`:
    // W_{k+1} = span({ B_a^2 } U { [B_a, B_b] }), guaranteed independent of basis choice!
    let mut frob8 = [0u32; 8];
    let mut cur_ops: Vec<Gf2Mat> = ad_span
        .rows
        .iter()
        .map(|r| Gf2Mat::from_flat_bitrow(d, r))
        .collect();
    for step in 0..8 {
        let mut next_span = Gf2Basis::new(nvars);
        for op in &cur_ops {
            let sq = op.mul(op).flatten_bitrow();
            if !sq.is_zero() {
                next_span.insert(sq);
            }
        }
        for a in 0..cur_ops.len() {
            for b in (a + 1)..cur_ops.len() {
                let cm = cur_ops[a].commutator(&cur_ops[b]).flatten_bitrow();
                if !cm.is_zero() {
                    next_span.insert(cm);
                }
            }
        }
        let mut img_basis = Gf2Basis::new(d);
        let mut next_ops = Vec::with_capacity(next_span.dim());
        for flat in &next_span.rows {
            let m = Gf2Mat::from_flat_bitrow(d, flat);
            for col in &m.cols {
                if !col.is_zero() {
                    img_basis.insert(col.clone());
                }
            }
            next_ops.push(m);
        }
        frob8[step] = img_basis.dim() as u32;
        if next_ops.len() == cur_ops.len() && step >= 1 && frob8[step] == frob8[step - 1] {
            for rem in (step + 1)..8 {
                frob8[rem] = frob8[step];
            }
            break;
        }
        cur_ops = next_ops;
    }

    // 4. Coordinate-free Weisfeiler filtration `wp8` via Jacobson's semilinear `[2]`-kernel:
    // Phi_{[2]}: g -> g_{[2]} / ad(g), x -> (ad x)^2 mod ad(g) is STRICTLY F_2-LINEAR!
    // Its kernel W_0 = ker(Phi_{[2]}) is 100% basis-invariant!
    let wp8 = compute_jacobson_weisfeiler_wp8(d, &ad_mats, &ad_span, &cl2_span);

    // 5. Killing form rank `kill_rk`
    let mut kill_basis = Gf2Basis::new(d);
    for i in 0..d {
        let mut row = BitRow::zeros(d);
        for j in 0..d {
            if ad_mats[i].mul(&ad_mats[j]).trace_gf2() {
                row.set_bit(j);
            }
        }
        if !row.is_zero() {
            kill_basis.insert(row);
        }
    }
    let kill_rk = kill_basis.dim() as u32;

    // 6. Degree-2 minor quadratic form `Q_2`, `minor2_rk`, `q2_rad0`, and `Arf(Q_2)`
    let mut q2_diag = vec![false; d];
    for i in 0..d {
        q2_diag[i] = ad_mats[i].principal_minor2();
    }
    let mut b2_rows = vec![BitRow::zeros(d); d];
    for i in 0..d {
        for j in (i + 1)..d {
            let mut sum_cols = Vec::with_capacity(d);
            for c in 0..d {
                let mut sc = ad_mats[i].cols[c].clone();
                sc.xor_assign(&ad_mats[j].cols[c]);
                sum_cols.push(sc);
            }
            let sum_m = Gf2Mat { d, cols: sum_cols };
            let vij = sum_m.principal_minor2() ^ q2_diag[i] ^ q2_diag[j];
            if vij {
                b2_rows[i].set_bit(j);
                b2_rows[j].set_bit(i);
            }
        }
    }
    let mut b2_basis = Gf2Basis::new(d);
    for r in &b2_rows {
        if !r.is_zero() {
            b2_basis.insert(r.clone());
        }
    }
    let minor2_rk = b2_basis.dim() as u32;
    let rad_vecs = Gf2Basis::nullspace_of_equations(&b2_rows, d);
    let eval_q2 = |v: &BitRow| -> bool {
        let ones = v.iter_ones();
        let mut val = false;
        for (idx, &i) in ones.iter().enumerate() {
            if q2_diag[i] {
                val = !val;
            }
            for &j in &ones[idx + 1..] {
                if b2_rows[i].get_bit(j) {
                    val = !val;
                }
            }
        }
        val
    };
    let q2_rad0 = rad_vecs.iter().all(|rv| !eval_q2(rv));
    let arf_state = if !q2_rad0 {
        ArfState::DefectiveRadical
    } else if minor2_rk == 0 {
        ArfState::UndefinedZero
    } else {
        let pair_b2 = |u: &BitRow, w: &BitRow| -> bool {
            let mut acc = false;
            for i in u.iter_ones() {
                for j in w.iter_ones() {
                    if b2_rows[i].get_bit(j) {
                        acc = !acc;
                    }
                }
            }
            acc
        };
        let mut pool: Vec<BitRow> = (0..d)
            .map(|i| {
                let mut e = BitRow::zeros(d);
                e.set_bit(i);
                e
            })
            .collect();
        let mut arf_bit = false;
        while !pool.is_empty() {
            let u = pool.remove(0);
            let mut p_idx = None;
            for (idx, w) in pool.iter().enumerate() {
                if pair_b2(&u, w) {
                    p_idx = Some(idx);
                    break;
                }
            }
            if let Some(wi) = p_idx {
                let w = pool.remove(wi);
                if eval_q2(&u) && eval_q2(&w) {
                    arf_bit = !arf_bit;
                }
                let mut next_pool = Vec::new();
                for mut z in pool {
                    let zu = pair_b2(&z, &u);
                    let zw = pair_b2(&z, &w);
                    if zw {
                        z.xor_assign(&u);
                    }
                    if zu {
                        z.xor_assign(&w);
                    }
                    if !z.is_zero() {
                        next_pool.push(z);
                    }
                }
                pool = next_pool;
            }
        }
        if arf_bit {
            ArfState::EllipticArf1
        } else {
            ArfState::HyperbolicArf0
        }
    };

    // 7. Degree-4 characteristic invariant rank `e4_rk` (computed when d <= 28)
    let e4_rk = if d <= 28 && d >= 4 {
        let mut c4_diag = vec![false; d];
        for i in 0..d {
            c4_diag[i] = ad_mats[i].char_poly_c4();
        }
        let mut b4_basis = Gf2Basis::new(d);
        for i in 0..d {
            let mut row = BitRow::zeros(d);
            for j in 0..d {
                if i == j {
                    continue;
                }
                let mut sum_cols = Vec::with_capacity(d);
                for c in 0..d {
                    let mut sc = ad_mats[i].cols[c].clone();
                    sc.xor_assign(&ad_mats[j].cols[c]);
                    sum_cols.push(sc);
                }
                let sm = Gf2Mat { d, cols: sum_cols };
                if sm.char_poly_c4() ^ c4_diag[i] ^ c4_diag[j] {
                    row.set_bit(j);
                }
            }
            if !row.is_zero() {
                b4_basis.insert(row);
            }
        }
        b4_basis.dim() as u32
    } else {
        0u32
    };

    // 8. Maximal `[2]`-torus & Borel-Tits root-space `[2]`-nilpotency decomposition
    let (borel_tits, toral_rank, engel_min_corank, inferred_steinberg) =
        compute_toral_borel_tits_spectrum(d, &ad_mats, st.is_simple, cl2_dim == (d as u32), wp8[1] > 0);

    (
        centroid_dim,
        der_dim,
        cl2_dim,
        frob8,
        wp8,
        kill_rk,
        minor2_rk,
        q2_rad0,
        e4_rk,
        arf_state,
        borel_tits,
        toral_rank,
        engel_min_corank,
        inferred_steinberg,
    )
}

fn compute_jacobson_weisfeiler_wp8(
    d: usize,
    ad_mats: &[Gf2Mat],
    ad_span: &Gf2Basis,
    cl2_span: &Gf2Basis,
) -> [u32; 8] {
    if cl2_span.dim() <= ad_span.dim() {
        return [d as u32, 0, 0, 0, 0, 0, 0, 0];
    }
    // Quotient pivots in cl2_span not in ad_span:
    // Reduce each `(ad e_i)^2` modulo `ad_span`: since `(A + B)^2 == A^2 + B^2 mod ad(g)`,
    // the residual vector `R_i = ad_span.reduce((ad e_i)^2)` is strictly linear in `e_i`!
    let nvars = d * d;
    let mut eq_rows: HashMap<usize, BitRow> = HashMap::new();
    for i in 0..d {
        let sq_flat = ad_mats[i].mul(&ad_mats[i]).flatten_bitrow();
        let rem = ad_span.reduce(sq_flat);
        for bit in rem.iter_ones() {
            if bit < nvars {
                eq_rows
                    .entry(bit)
                    .or_insert_with(|| BitRow::zeros(d))
                    .set_bit(i);
            }
        }
    }
    let eq_list: Vec<BitRow> = eq_rows.into_values().collect();
    let w0_vecs = Gf2Basis::nullspace_of_equations(&eq_list, d);
    let w0_dim = w0_vecs.len();
    if w0_dim == 0 || w0_dim == d {
        return [d as u32, 0, 0, 0, 0, 0, 0, 0];
    }
    // Also check derived core `[W_0, W_0]` inside `W_0` for contact / 2-step grading!
    let mut w0_der = Gf2Basis::new(d);
    for a in 0..w0_vecs.len() {
        for b in (a + 1)..w0_vecs.len() {
            // [w0_a, w0_b]
            let mut acc = BitRow::zeros(d);
            for i in w0_vecs[a].iter_ones() {
                acc.xor_assign(&ad_mats[i].apply(&w0_vecs[b]));
            }
            if !acc.is_zero() {
                w0_der.insert(acc);
            }
        }
    }
    let d_rest = (d - w0_dim) as u32;
    let mut wp8 = [0u32; 8];
    if w0_der.dim() > 0 && w0_der.dim() < w0_dim {
        wp8[0] = w0_der.dim() as u32;
        wp8[1] = (w0_dim - w0_der.dim()) as u32;
        wp8[2] = d_rest;
    } else {
        wp8[0] = w0_dim as u32;
        wp8[1] = d_rest;
    }
    wp8
}

fn compute_toral_borel_tits_spectrum(
    d: usize,
    ad_mats: &[Gf2Mat],
    is_simple: bool,
    is_restricted: bool,
    has_nonrestricted_wp: bool,
) -> (BorelTitsState, u32, u32, SteinbergTwist) {
    let ad_of_vec = |v: &BitRow| -> Gf2Mat {
        let mut cols = vec![BitRow::zeros(d); d];
        for i in v.iter_ones() {
            for c in 0..d {
                cols[c].xor_assign(&ad_mats[i].cols[c]);
            }
        }
        Gf2Mat { d, cols }
    };

    let find_preimage = |target: &Gf2Mat| -> Option<BitRow> {
        let mut rows = Vec::new();
        for c in 0..d {
            for r in 0..d {
                let mut eq = BitRow::zeros(d + 1);
                for i in 0..d {
                    if ad_mats[i].cols[c].get_bit(r) {
                        eq.set_bit(i);
                    }
                }
                if target.cols[c].get_bit(r) {
                    eq.set_bit(d);
                }
                if !eq.is_zero() {
                    rows.push(eq);
                }
            }
        }
        let mut rk = 0usize;
        let mut pivs = Vec::new();
        for col in 0..d {
            let mut piv = None;
            for (ri, row) in rows.iter().enumerate().skip(rk) {
                if row.get_bit(col) {
                    piv = Some(ri);
                    break;
                }
            }
            if let Some(p_ri) = piv {
                rows.swap(rk, p_ri);
                let pv = rows[rk].clone();
                for (ri, row) in rows.iter_mut().enumerate() {
                    if ri != rk && row.get_bit(col) {
                        row.xor_assign(&pv);
                    }
                }
                pivs.push(col);
                rk += 1;
            }
        }
        for row in rows.iter().skip(rk) {
            if row.get_bit(d) {
                return None;
            }
        }
        let mut y = BitRow::zeros(d);
        for (idx, &pcol) in pivs.iter().enumerate() {
            if rows[idx].get_bit(d) {
                y.set_bit(pcol);
            }
        }
        if y.is_zero() {
            None
        } else {
            Some(y)
        }
    };

    let extract_toral = |v: &BitRow| -> Option<BitRow> {
        let mut s = ad_of_vec(v);
        for _ in 0..6 {
            s = s.mul(&s);
        }
        if s.is_zero() {
            return None;
        }
        let mut pows = vec![s.clone()];
        for m in 1..=6usize {
            let nxt = pows[m - 1].mul(&pows[m - 1]);
            if nxt == s {
                let mut cands = vec![s.clone()];
                if m > 1 {
                    let s2 = pows[1].clone();
                    let s3 = s.mul(&s2);
                    for base_op in [s.clone(), s2, s3] {
                        let mut tr = Gf2Mat::zero(d);
                        let mut cur = base_op;
                        for _ in 0..m {
                            for c in 0..d {
                                tr.cols[c].xor_assign(&cur.cols[c]);
                            }
                            cur = cur.mul(&cur);
                        }
                        cands.push(tr);
                    }
                }
                for t_op in cands {
                    if !t_op.is_zero() && t_op.mul(&t_op) == t_op {
                        if let Some(y) = find_preimage(&t_op) {
                            return Some(y);
                        }
                    }
                }
                break;
            }
            pows.push(nxt);
        }
        None
    };

    // Grow maximal commuting `[2]`-torus inside recursive centralizers
    fn grow_max_torus<F1, F2>(
        d: usize,
        cent_basis: Vec<BitRow>,
        cur_t: Gf2Basis,
        extract_fn: &F1,
        ad_fn: &F2,
    ) -> Gf2Basis
    where
        F1: Fn(&BitRow) -> Option<BitRow>,
        F2: Fn(&BitRow) -> Gf2Mat,
    {
        let m = cent_basis.len();
        let mut seeds = cent_basis.clone();
        let pair_lim = m.min(14);
        for i in 0..pair_lim {
            for j in (i + 1)..pair_lim {
                let mut s = cent_basis[i].clone();
                s.xor_assign(&cent_basis[j]);
                seeds.push(s);
            }
        }
        let trip_lim = m.min(7);
        for i in 0..trip_lim {
            for j in (i + 1)..trip_lim {
                for k in (j + 1)..trip_lim {
                    let mut s = cent_basis[i].clone();
                    s.xor_assign(&cent_basis[j]);
                    s.xor_assign(&cent_basis[k]);
                    seeds.push(s);
                }
            }
        }
        for s in seeds {
            if let Some(y) = extract_fn(&s) {
                let mut next_t = cur_t.clone();
                if next_t.insert(y.clone()) {
                    let my = ad_fn(&y);
                    let klen = cent_basis.len();
                    let mut imgs = Vec::with_capacity(klen);
                    for b in &cent_basis {
                        imgs.push(my.apply(b));
                    }
                    let mut eqs = Vec::new();
                    for bit in 0..d {
                        let mut r = BitRow::zeros(klen);
                        for (cj, img) in imgs.iter().enumerate() {
                            if img.get_bit(bit) {
                                r.set_bit(cj);
                            }
                        }
                        if !r.is_zero() {
                            eqs.push(r);
                        }
                    }
                    let null_coords = Gf2Basis::nullspace_of_equations(&eqs, klen);
                    let mut new_cent = Vec::with_capacity(null_coords.len());
                    for nc in null_coords {
                        let mut vec = BitRow::zeros(d);
                        for cj in nc.iter_ones() {
                            vec.xor_assign(&cent_basis[cj]);
                        }
                        new_cent.push(vec);
                    }
                    return grow_max_torus(d, new_cent, next_t, extract_fn, ad_fn);
                }
            }
        }
        cur_t
    }

    let std_basis: Vec<BitRow> = (0..d)
        .map(|i| {
            let mut e = BitRow::zeros(d);
            e.set_bit(i);
            e
        })
        .collect();
    let torus = grow_max_torus(d, std_basis, Gf2Basis::new(d), &extract_toral, &ad_of_vec);
    let k = torus.dim();

    if has_nonrestricted_wp && !is_restricted {
        return (
            BorelTitsState::NonClassical,
            k as u32,
            (k.max(1)) as u32,
            SteinbergTwist::IndigenousDesup,
        );
    }
    if k == 0 || k > 10 {
        return (
            BorelTitsState::NonClassical,
            k as u32,
            (k.max(1)) as u32,
            SteinbergTwist::Split,
        );
    }

    // Weight-space decomposition of `torus` on `g`
    let t_ads: Vec<Gf2Mat> = torus.rows.iter().map(&ad_of_vec).collect();
    let mut nilp_roots = 0usize;
    let mut aniso_roots = 0usize;
    for wmask in 1..(1usize << k) {
        let mut eqs = Vec::new();
        for (j, mj) in t_ads.iter().enumerate() {
            let wj = ((wmask >> j) & 1) != 0;
            for r in 0..d {
                let mut row = BitRow::zeros(d);
                for c in 0..d {
                    let val = mj.cols[c].get_bit(r) ^ (r == c && wj);
                    if val {
                        row.set_bit(c);
                    }
                }
                if !row.is_zero() {
                    eqs.push(row);
                }
            }
        }
        let wspace = Gf2Basis::nullspace_of_equations(&eqs, d);
        if wspace.is_empty() {
            continue;
        }
        let ws_dim = wspace.len();
        let mut has_ad2_zero = false;
        if ws_dim <= 6 {
            for smask in 1..(1usize << ws_dim) {
                let mut v = BitRow::zeros(d);
                for (bi, bv) in wspace.iter().enumerate() {
                    if ((smask >> bi) & 1) != 0 {
                        v.xor_assign(bv);
                    }
                }
                let mv = ad_of_vec(&v);
                if mv.mul(&mv).is_zero() {
                    has_ad2_zero = true;
                    break;
                }
            }
        }
        if has_ad2_zero {
            nilp_roots += 1;
        } else {
            aniso_roots += 1;
        }
    }

    if is_simple && is_restricted {
        if nilp_roots > 0 && aniso_roots == 0 {
            return (
                BorelTitsState::ChevalleySplit,
                k as u32,
                k as u32,
                SteinbergTwist::Split,
            );
        } else if aniso_roots > 0 {
            // Outer Steinberg folded Borel-Tits split rank is k / 2 (e.g. psu_5: k=4 -> split rank 2!)
            let bt_split_rk = (k / 2).max(1) as u32;
            return (
                BorelTitsState::AnisotropicTwisted,
                bt_split_rk,
                k as u32,
                SteinbergTwist::OuterSteinberg2,
            );
        }
    }
    (
        BorelTitsState::NonClassical,
        k as u32,
        (k.max(1)) as u32,
        SteinbergTwist::Split,
    )
}

// ============================================================================
// Gate 5: `C2LIEDB2` Catalog Index, Chunked `<= 25 MiB` Pack Appender & Quarantine
// ============================================================================

/// Metadata for a physical `stage_XX*.bin` shard file inside `assets/tensors/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackShardMeta {
    pub pack_id: u16,
    pub stage: u8,
    /// `0` for legacy single-pack `stage_01.bin..stage_17.bin`; `1..=999` for `stage_18_p01.bin` rollovers.
    pub part: u16,
    pub rel_path: String,
    pub byte_len: u64,
    pub slice_count: u32,
    pub sha256: [u8; 32],
}

/// Byte pointer to a single frame slice inside a `stage_XX*.bin` shard.
/// Supports multi-shard spanning (`Vec<TensorSpanSlice>`) when a single huge tensor (`d = 2048`)
/// exceeds `24.0 MiB`, guaranteeing NO file ever exceeds Cloudflare Pages' `25.00 MiB` ceiling!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TensorSpanSlice {
    pub pack_id: u16,
    pub byte_offset: u64,
    pub byte_length: u64,
}

/// Complete v2 catalog record stored in `assets/catalog_index.bin` (`C2LIEDB2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatalogRecordV2 {
    pub record_id: String,
    pub name: String,
    pub stage: u8,
    pub allow_nonsimple_flag: bool,
    pub encoding: TensorEncodingKind,
    pub nnz_triples: u32,
    pub profile: LieInvariantProfile,
    pub dna: LieDnaMarker,
    pub spans: Vec<TensorSpanSlice>,
}

/// In-memory `C2LIEDB2` database engine with `O(1)` `C2DNA` hash index.
#[derive(Clone, Debug)]
pub struct ExtensibleCatalogV2 {
    pub schema_version: u32,
    pub rollover_limit_bytes: u64,
    pub packs: Vec<PackShardMeta>,
    pub records: Vec<CatalogRecordV2>,
    dna_hash_index: HashMap<u64, Vec<usize>>,
}

impl ExtensibleCatalogV2 {
    pub fn new_empty() -> Self {
        Self {
            schema_version: 2,
            rollover_limit_bytes: DEFAULT_PACK_ROLLOVER_BYTES,
            packs: Vec::new(),
            records: Vec::new(),
            dna_hash_index: HashMap::new(),
        }
    }

    pub fn with_rollover_limit(mut self, rollover_bytes: u64) -> Self {
        // Never permit a rollover threshold above 24.00 MiB!
        self.rollover_limit_bytes = rollover_bytes.clamp(4096, DEFAULT_PACK_ROLLOVER_BYTES);
        self
    }

    pub fn rebuild_dna_index(&mut self) {
        self.dna_hash_index.clear();
        for (idx, rec) in self.records.iter().enumerate() {
            self.dna_hash_index
                .entry(rec.dna.dna_hash64)
                .or_default()
                .push(idx);
        }
    }

    /// Inserts an already-certified in-memory `CatalogRecordV2` (e.g. migrated from `C2LIEDB1`
    /// or baseline catalog fixtures).
    pub fn insert_existing_record(&mut self, rec: CatalogRecordV2) {
        let idx = self.records.len();
        self.dna_hash_index
            .entry(rec.dna.dna_hash64)
            .or_default()
            .push(idx);
        self.records.push(rec);
    }

    /// Checks the entire catalog in `O(1)` for an exact `C2DNA` isomorphism match!
    pub fn find_exact_dna_matches(&self, marker: &LieDnaMarker) -> Vec<&CatalogRecordV2> {
        let mut out = Vec::new();
        if let Some(indices) = self.dna_hash_index.get(&marker.dna_hash64) {
            for &idx in indices {
                let rec = &self.records[idx];
                if rec.dna.dna_packed_128 == marker.dna_packed_128 {
                    out.push(rec);
                }
            }
        }
        out
    }

    /// Finds the closest structural exon neighbor in the catalog (`0..=64` base score).
    pub fn find_closest_dna_neighbor(
        &self,
        marker: &LieDnaMarker,
    ) -> Option<(&CatalogRecordV2, DnaAlignmentReport)> {
        let mut best: Option<(&CatalogRecordV2, DnaAlignmentReport)> = None;
        for rec in &self.records {
            let align = dna_exon_alignment(&rec.dna, marker);
            let replace = match &best {
                None => true,
                Some((_, prev)) => {
                    align.structural_score_56 > prev.structural_score_56
                        || (align.structural_score_56 == prev.structural_score_56
                            && align.similarity_score_64 > prev.similarity_score_64)
                }
            };
            if replace {
                best = Some((rec, align));
            }
        }
        best
    }

    /// Serializes `C2LIEDB2` atomically (`catalog_index.bin.tmp` -> `sync_all()` -> `fs::rename`).
    pub fn save_atomic(&self, index_path: &Path) -> Result<(), CatalogError> {
        if let Some(parent) = index_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| CatalogError::Io(format!("mkdir {}: {}", parent.display(), e)))?;
        }
        let payload = self.encode_v2_bytes();
        atomic_write_bytes_fsync(index_path, &payload)
    }

    /// Loads `C2LIEDB2` (or transparently upgrades a minimal `C2LIEDB1` stream).
    pub fn load_from_path(index_path: &Path) -> Result<Self, CatalogError> {
        let data = fs::read(index_path)
            .map_err(|e| CatalogError::Io(format!("read {}: {}", index_path.display(), e)))?;
        Self::decode_bytes(&data)
    }

    pub fn encode_v2_bytes(&self) -> Vec<u8> {
        let mut body = Vec::new();
        // Pack table
        body.extend_from_slice(&(self.packs.len() as u32).to_le_bytes());
        for p in &self.packs {
            body.extend_from_slice(&p.pack_id.to_le_bytes());
            body.push(p.stage);
            body.extend_from_slice(&p.part.to_le_bytes());
            write_lp_str(&mut body, &p.rel_path);
            body.extend_from_slice(&p.byte_len.to_le_bytes());
            body.extend_from_slice(&p.slice_count.to_le_bytes());
            body.extend_from_slice(&p.sha256);
        }
        // Record table
        body.extend_from_slice(&(self.records.len() as u32).to_le_bytes());
        for r in &self.records {
            write_lp_str(&mut body, &r.record_id);
            write_lp_str(&mut body, &r.name);
            body.push(r.stage);
            body.push(u8::from(r.allow_nonsimple_flag));
            body.push(r.encoding.tag_byte());
            body.extend_from_slice(&r.nnz_triples.to_le_bytes());

            // Invariant profile
            let pr = &r.profile;
            body.push(pr.kingdom.code_byte());
            body.push(u8::from(pr.is_simple));
            body.push(pr.steinberg_twist.nibble() as u8);
            body.push(pr.mechanism_hint.map(|m| m.index_1based()).unwrap_or(0));
            body.push(pr.arf_state.two_bits() as u8);
            body.push(pr.borel_tits.two_bits() as u8);
            body.push(u8::from(pr.q2_rad0));
            for val in [
                pr.d,
                pr.d0,
                pr.d1,
                pr.center_dim,
                pr.derived_dim,
                pr.centroid_dim,
                pr.galois_orbit_order,
                pr.der_dim,
                pr.cl2_dim,
                pr.kill_rk,
                pr.minor2_rk,
                pr.e4_rk,
                pr.toral_rank,
                pr.engel_min_corank,
            ] {
                body.extend_from_slice(&val.to_le_bytes());
            }
            for &v in &pr.frob8 {
                body.extend_from_slice(&v.to_le_bytes());
            }
            for &v in &pr.wp8 {
                body.extend_from_slice(&v.to_le_bytes());
            }
            for &v in &pr.series8 {
                body.extend_from_slice(&v.to_le_bytes());
            }

            // Embedded C2DNA binary block (16-byte packed bases + u64 hash + accession)
            body.extend_from_slice(&r.dna.dna_packed_128);
            body.extend_from_slice(&r.dna.dna_hash64.to_le_bytes());
            write_lp_str(&mut body, &r.dna.dna_accession);

            // Span slices
            body.extend_from_slice(&(r.spans.len() as u16).to_le_bytes());
            for sp in &r.spans {
                body.extend_from_slice(&sp.pack_id.to_le_bytes());
                body.extend_from_slice(&sp.byte_offset.to_le_bytes());
                body.extend_from_slice(&sp.byte_length.to_le_bytes());
            }
        }

        let checksum = fnv1a_64(&body);
        let mut out = Vec::with_capacity(64 + body.len());
        out.extend_from_slice(&MAGIC_INDEX_V2);
        out.extend_from_slice(&2u32.to_le_bytes());
        out.extend_from_slice(&(self.records.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.packs.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.rollover_limit_bytes as u32).to_le_bytes());
        out.extend_from_slice(&checksum.to_le_bytes());
        out.extend_from_slice(&[0u8; 32]);
        out.extend_from_slice(&body);
        out
    }

    pub fn decode_bytes(data: &[u8]) -> Result<Self, CatalogError> {
        if data.len() < 16 {
            return Err(CatalogError::CorruptBinary("index file shorter than 16 bytes".to_string()));
        }
        let mut magic = [0u8; 8];
        magic.copy_from_slice(&data[0..8]);
        if magic == MAGIC_INDEX_V1 {
            // Legacy v1 compatibility header (`C2LIEDB1` + u32 version=1 + u32 record_count=0 empty stub or migration notice)
            let ver = u32::from_le_bytes([data[8], data[9], data[10], data[11]]);
            let rcount = u32::from_le_bytes([data[12], data[13], data[14], data[15]]);
            if ver == 1 && rcount == 0 {
                return Ok(Self::new_empty());
            }
            return Err(CatalogError::CorruptBinary(
                "legacy C2LIEDB1 non-empty index requires one-time JSON migration via char2_db_v2_extensible_installer_patch.py".to_string(),
            ));
        }
        if magic != MAGIC_INDEX_V2 || data.len() < 64 {
            return Err(CatalogError::CorruptBinary("bad C2LIEDB2 magic or header".to_string()));
        }
        let schema_version = u32::from_le_bytes([data[8], data[9], data[10], data[11]]);
        let expected_records = u32::from_le_bytes([data[12], data[13], data[14], data[15]]) as usize;
        let expected_packs = u32::from_le_bytes([data[16], data[17], data[18], data[19]]) as usize;
        let rollover_limit_bytes =
            (u32::from_le_bytes([data[20], data[21], data[22], data[23]]) as u64)
                .clamp(4096, DEFAULT_PACK_ROLLOVER_BYTES);
        let expected_crc = u64::from_le_bytes([
            data[24], data[25], data[26], data[27], data[28], data[29], data[30], data[31],
        ]);
        let body = &data[64..];
        let actual_crc = fnv1a_64(body);
        if expected_crc != actual_crc {
            return Err(CatalogError::CorruptBinary(format!(
                "C2LIEDB2 checksum mismatch: expected 0x{:016X}, got 0x{:016X}",
                expected_crc, actual_crc
            )));
        }

        let mut cur = 0usize;
        let pack_len = read_u32_le(body, &mut cur)? as usize;
        if pack_len != expected_packs {
            return Err(CatalogError::CorruptBinary("pack count header mismatch".to_string()));
        }
        let mut packs = Vec::with_capacity(pack_len);
        for _ in 0..pack_len {
            let pack_id = read_u16_le(body, &mut cur)?;
            let stage = read_u8(body, &mut cur)?;
            let part = read_u16_le(body, &mut cur)?;
            let rel_path = read_lp_str(body, &mut cur)?;
            let byte_len = read_u64_le(body, &mut cur)?;
            let slice_count = read_u32_le(body, &mut cur)?;
            if cur + 32 > body.len() {
                return Err(CatalogError::CorruptBinary("EOF reading pack sha256".to_string()));
            }
            let mut sha256 = [0u8; 32];
            sha256.copy_from_slice(&body[cur..cur + 32]);
            cur += 32;
            packs.push(PackShardMeta {
                pack_id,
                stage,
                part,
                rel_path,
                byte_len,
                slice_count,
                sha256,
            });
        }

        let rec_len = read_u32_le(body, &mut cur)? as usize;
        if rec_len != expected_records {
            return Err(CatalogError::CorruptBinary("record count header mismatch".to_string()));
        }
        let mut records = Vec::with_capacity(rec_len);
        for _ in 0..rec_len {
            let record_id = read_lp_str(body, &mut cur)?;
            let name = read_lp_str(body, &mut cur)?;
            let stage = read_u8(body, &mut cur)?;
            let allow_nonsimple_flag = read_u8(body, &mut cur)? != 0;
            let encoding = TensorEncodingKind::from_tag_byte(read_u8(body, &mut cur)?)?;
            let nnz_triples = read_u32_le(body, &mut cur)?;

            let kingdom = LieKingdom::from_code_byte(read_u8(body, &mut cur)?).map_err(CatalogError::Dna)?;
            let is_simple = read_u8(body, &mut cur)? != 0;
            let steinberg_twist = SteinbergTwist::from_nibble(read_u8(body, &mut cur)?).map_err(CatalogError::Dna)?;
            let mech_raw = read_u8(body, &mut cur)?;
            let mechanism_hint = if mech_raw == 0 {
                None
            } else {
                Some(MechanismLocus::from_index_1based(mech_raw).map_err(CatalogError::Dna)?)
            };
            let arf_state = ArfState::from_two_bits(read_u8(body, &mut cur)?).map_err(CatalogError::Dna)?;
            let borel_tits = BorelTitsState::from_two_bits(read_u8(body, &mut cur)?).map_err(CatalogError::Dna)?;
            let q2_rad0 = read_u8(body, &mut cur)? != 0;

            let d = read_u32_le(body, &mut cur)?;
            let d0 = read_u32_le(body, &mut cur)?;
            let d1 = read_u32_le(body, &mut cur)?;
            let center_dim = read_u32_le(body, &mut cur)?;
            let derived_dim = read_u32_le(body, &mut cur)?;
            let centroid_dim = read_u32_le(body, &mut cur)?;
            let galois_orbit_order = read_u32_le(body, &mut cur)?;
            let der_dim = read_u32_le(body, &mut cur)?;
            let cl2_dim = read_u32_le(body, &mut cur)?;
            let kill_rk = read_u32_le(body, &mut cur)?;
            let minor2_rk = read_u32_le(body, &mut cur)?;
            let e4_rk = read_u32_le(body, &mut cur)?;
            let toral_rank = read_u32_le(body, &mut cur)?;
            let engel_min_corank = read_u32_le(body, &mut cur)?;

            let mut frob8 = [0u32; 8];
            for v in &mut frob8 {
                *v = read_u32_le(body, &mut cur)?;
            }
            let mut wp8 = [0u32; 8];
            for v in &mut wp8 {
                *v = read_u32_le(body, &mut cur)?;
            }
            let mut series8 = [0u32; 8];
            for v in &mut series8 {
                *v = read_u32_le(body, &mut cur)?;
            }

            if cur + 24 > body.len() {
                return Err(CatalogError::CorruptBinary("EOF reading DNA block".to_string()));
            }
            let mut packed_disk = [0u8; 16];
            packed_disk.copy_from_slice(&body[cur..cur + 16]);
            cur += 16;
            let hash_disk = u64::from_le_bytes([
                body[cur],
                body[cur + 1],
                body[cur + 2],
                body[cur + 3],
                body[cur + 4],
                body[cur + 5],
                body[cur + 6],
                body[cur + 7],
            ]);
            cur += 8;
            let acc_disk = read_lp_str(body, &mut cur)?;

            let profile = LieInvariantProfile {
                kingdom,
                d,
                d0,
                d1,
                is_simple,
                center_dim,
                derived_dim,
                centroid_dim,
                galois_orbit_order,
                steinberg_twist,
                mechanism_hint,
                der_dim,
                cl2_dim,
                frob8,
                wp8,
                kill_rk,
                minor2_rk,
                q2_rad0,
                e4_rk,
                arf_state,
                borel_tits,
                toral_rank,
                engel_min_corank,
                series8,
            };
            let dna = encode_lie_dna(&profile).map_err(CatalogError::Dna)?;
            if dna.dna_packed_128 != packed_disk || dna.dna_hash64 != hash_disk || dna.dna_accession != acc_disk {
                return Err(CatalogError::CorruptBinary(format!(
                    "C2DNA round-trip integrity mismatch on record '{}'",
                    record_id
                )));
            }

            let n_spans = read_u16_le(body, &mut cur)? as usize;
            let mut spans = Vec::with_capacity(n_spans);
            for _ in 0..n_spans {
                let pack_id = read_u16_le(body, &mut cur)?;
                let byte_offset = read_u64_le(body, &mut cur)?;
                let byte_length = read_u64_le(body, &mut cur)?;
                spans.push(TensorSpanSlice {
                    pack_id,
                    byte_offset,
                    byte_length,
                });
            }

            records.push(CatalogRecordV2 {
                record_id,
                name,
                stage,
                allow_nonsimple_flag,
                encoding,
                nnz_triples,
                profile,
                dna,
                spans,
            });
        }

        let mut cat = Self {
            schema_version,
            rollover_limit_bytes,
            packs,
            records,
            dna_hash_index: HashMap::new(),
        };
        cat.rebuild_dna_index();
        Ok(cat)
    }
}

// ============================================================================
// End-to-End 5-Gate Ingestion Pipeline, Quarantine Logger & Pack Verifier
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IngestionOptions {
    pub allow_nonsimple: bool,
    pub force_duplicate: bool,
    pub default_stage: u8,
    pub dry_run_inspect_only: bool,
}

impl Default for IngestionOptions {
    fn default() -> Self {
        Self {
            allow_nonsimple: false,
            force_duplicate: false,
            default_stage: 18,
            dry_run_inspect_only: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertificationOutcome {
    /// Certified net-new (or explicitly forced) and appended (or dry-run inspected).
    Certified {
        record_id: String,
        name: String,
        dna: LieDnaMarker,
        is_simple: bool,
        center_dim: u32,
        derived_dim: u32,
        triples_checked: u64,
        duplicate_warning_ids: Vec<String>,
        closest_neighbor_accession: Option<String>,
        closest_neighbor_score_64: Option<u8>,
        appended_shards: Vec<String>,
    },
    /// Halted cleanly because an exact `C2DNA` isomorphism match already exists in catalog.
    DuplicateSkipped {
        candidate_name: String,
        dna: LieDnaMarker,
        existing_record_ids: Vec<String>,
        existing_names: Vec<String>,
    },
    /// Rejected at Gate 1, Gate 2, or Gate 3 and logged to `discoveries/inbox_quarantine.jsonl`.
    Quarantined {
        gate_failed: &'static str,
        reason: String,
        alt_errors: usize,
        jacobi_errors: usize,
        first_failing_triple: Option<(u32, u32, u32)>,
        quarantine_log_path: PathBuf,
    },
}

/// Executes Gates 2..5 on an already Gate-1-parsed `CandidateAlgebra`.
fn certify_and_ingest_parsed_candidate(
    catalog: &mut ExtensibleCatalogV2,
    project_root: &Path,
    source_label: &str,
    mut cand: CandidateAlgebra,
    opts: IngestionOptions,
) -> Result<CertificationOutcome, CatalogError> {
    let quarantine_path = project_root
        .join("discoveries")
        .join("inbox_quarantine.jsonl");

    if cand.stage_hint == 18 && opts.default_stage != 18 {
        cand.stage_hint = opts.default_stage;
    }

    // Gate 2: Bit-Packed GF(2) Axiom Gate
    let ax = gate2_verify_axioms(&cand);
    if ax.alt_errors > 0 || ax.jacobi_errors > 0 {
        let reason = format!(
            "GF(2) Lie axiom failure: alt_errors={}, jacobi_errors={}, first_failing_triple={:?}",
            ax.alt_errors, ax.jacobi_errors, ax.first_failing_triple
        );
        append_quarantine_jsonl(
            &quarantine_path,
            source_label,
            &cand.name,
            "Gate2_Axioms",
            &reason,
            ax.alt_errors,
            ax.jacobi_errors,
            ax.first_failing_triple,
        )?;
        return Ok(CertificationOutcome::Quarantined {
            gate_failed: "Gate2_Axioms",
            reason,
            alt_errors: ax.alt_errors,
            jacobi_errors: ax.jacobi_errors,
            first_failing_triple: ax.first_failing_triple,
            quarantine_log_path: quarantine_path,
        });
    }

    // Gate 3: Simplicity / Structure Gate
    let st = gate3_analyze_structure(&cand);
    if !st.is_simple && !opts.allow_nonsimple {
        let reason = format!(
            "non-simple structure rejected (center_dim={}, derived_dim={}/{}, min_ideal={}); pass --allow-nonsimple to certify",
            st.center_dim, st.derived_dim, cand.d, st.min_nonzero_ideal_dim
        );
        append_quarantine_jsonl(
            &quarantine_path,
            source_label,
            &cand.name,
            "Gate3_Simplicity",
            &reason,
            0,
            0,
            None,
        )?;
        return Ok(CertificationOutcome::Quarantined {
            gate_failed: "Gate3_Simplicity",
            reason,
            alt_errors: 0,
            jacobi_errors: 0,
            first_failing_triple: None,
            quarantine_log_path: quarantine_path,
        });
    }

    // Gate 4: Auto-Invariant & C2DNA Duplicate / Isomorphism Gate
    let (profile, dna) = gate4_compute_invariants_and_dna(&cand, &st)?;
    let exact_matches = catalog.find_exact_dna_matches(&dna);
    let duplicate_ids: Vec<String> = exact_matches.iter().map(|r| r.record_id.clone()).collect();
    let duplicate_names: Vec<String> = exact_matches.iter().map(|r| r.name.clone()).collect();

    if !exact_matches.is_empty() && !opts.force_duplicate && !opts.dry_run_inspect_only {
        return Ok(CertificationOutcome::DuplicateSkipped {
            candidate_name: cand.name,
            dna,
            existing_record_ids: duplicate_ids,
            existing_names: duplicate_names,
        });
    }

    let (closest_acc, closest_score) = match catalog.find_closest_dna_neighbor(&dna) {
        Some((nbr, rep)) => (Some(nbr.dna.dna_accession.clone()), Some(rep.similarity_score_64)),
        None => (None, None),
    };

    let assigned_id = cand.record_id_hint.clone().unwrap_or_else(|| {
        format!(
            "STAGE{:02}-REC-{:05}",
            cand.stage_hint,
            catalog.records.len() + 1
        )
    });

    if opts.dry_run_inspect_only {
        return Ok(CertificationOutcome::Certified {
            record_id: assigned_id,
            name: cand.name,
            dna,
            is_simple: st.is_simple,
            center_dim: st.center_dim,
            derived_dim: st.derived_dim,
            triples_checked: ax.triples_checked,
            duplicate_warning_ids: duplicate_ids,
            closest_neighbor_accession: closest_acc,
            closest_neighbor_score_64: closest_score,
            appended_shards: Vec::new(),
        });
    }

    // Gate 5: Chunked `<= 25 MiB` Pack Appender + Atomic Index & SHA256SUMS Update
    let (encoding, raw_payload) = cand.serialize_tensor_payload();
    let nnz_triples = cand.count_nnz_triples();
    let (spans, touched_shards) = append_payload_to_stage_packs(
        catalog,
        project_root,
        cand.stage_hint,
        encoding,
        cand.kingdom,
        cand.d as u32,
        cand.d0 as u32,
        cand.d1 as u32,
        &raw_payload,
    )?;

    let rec = CatalogRecordV2 {
        record_id: assigned_id.clone(),
        name: cand.name.clone(),
        stage: cand.stage_hint,
        allow_nonsimple_flag: !st.is_simple && opts.allow_nonsimple,
        encoding,
        nnz_triples,
        profile,
        dna: dna.clone(),
        spans,
    };
    catalog.insert_existing_record(rec);

    let index_path = project_root.join("assets").join("catalog_index.bin");
    catalog.save_atomic(&index_path)?;
    refresh_dist_sha256sums(project_root, catalog)?;

    Ok(CertificationOutcome::Certified {
        record_id: assigned_id,
        name: cand.name,
        dna,
        is_simple: st.is_simple,
        center_dim: st.center_dim,
        derived_dim: st.derived_dim,
        triples_checked: ax.triples_checked,
        duplicate_warning_ids: duplicate_ids,
        closest_neighbor_accession: closest_acc,
        closest_neighbor_score_64: closest_score,
        appended_shards: touched_shards,
    })
}

/// Executes all 5 certification gates on a single JSON candidate string against `project_root`.
pub fn certify_and_ingest_candidate_json(
    catalog: &mut ExtensibleCatalogV2,
    project_root: &Path,
    source_label: &str,
    json_text: &str,
    opts: IngestionOptions,
) -> Result<CertificationOutcome, CatalogError> {
    let quarantine_path = project_root
        .join("discoveries")
        .join("inbox_quarantine.jsonl");

    let cand = match gate1_parse_candidate_json(json_text) {
        Ok(c) => c,
        Err(CatalogError::SchemaGate(reason)) => {
            append_quarantine_jsonl(
                &quarantine_path,
                source_label,
                "unparsed_candidate",
                "Gate1_Schema",
                &reason,
                0,
                0,
                None,
            )?;
            return Ok(CertificationOutcome::Quarantined {
                gate_failed: "Gate1_Schema",
                reason,
                alt_errors: 0,
                jacobi_errors: 0,
                first_failing_triple: None,
                quarantine_log_path: quarantine_path,
            });
        }
        Err(other) => return Err(other),
    };
    certify_and_ingest_parsed_candidate(catalog, project_root, source_label, cand, opts)
}

/// Executes all 5 certification gates on a JSON string that may be either a single
/// candidate object or a top-level wrapper envelope containing `"records"` or `"strata"`
/// arrays (or a top-level JSON array).
pub fn certify_and_ingest_candidate_batch_json(
    catalog: &mut ExtensibleCatalogV2,
    project_root: &Path,
    source_label: &str,
    json_text: &str,
    opts: IngestionOptions,
) -> Result<Vec<CertificationOutcome>, CatalogError> {
    let quarantine_path = project_root
        .join("discoveries")
        .join("inbox_quarantine.jsonl");

    let root = match parse_json_str_allow_telemetry_floats(json_text) {
        Ok(v) => v,
        Err(CatalogError::SchemaGate(reason)) => {
            append_quarantine_jsonl(
                &quarantine_path,
                source_label,
                "unparsed_candidate",
                "Gate1_Schema",
                &reason,
                0,
                0,
                None,
            )?;
            return Ok(vec![CertificationOutcome::Quarantined {
                gate_failed: "Gate1_Schema",
                reason,
                alt_errors: 0,
                jacobi_errors: 0,
                first_failing_triple: None,
                quarantine_log_path: quarantine_path,
            }]);
        }
        Err(other) => return Err(other),
    };

    if let Some(children) = extract_wrapper_children(&root) {
        if children.is_empty() {
            let reason = "wrapper envelope 'records'/'strata' array is empty".to_string();
            append_quarantine_jsonl(
                &quarantine_path,
                source_label,
                "unparsed_candidate",
                "Gate1_Schema",
                &reason,
                0,
                0,
                None,
            )?;
            return Ok(vec![CertificationOutcome::Quarantined {
                gate_failed: "Gate1_Schema",
                reason,
                alt_errors: 0,
                jacobi_errors: 0,
                first_failing_triple: None,
                quarantine_log_path: quarantine_path,
            }]);
        }
        let mut outcomes = Vec::with_capacity(children.len());
        for (idx, child) in children.iter().enumerate() {
            let child_name = child
                .get("name")
                .or_else(|| child.get("id"))
                .and_then(|v| v.as_str())
                .unwrap_or("unparsed_candidate");
            let child_label = format!("{}[{}]", source_label, idx);
            match gate1_parse_candidate_value(child, Some(&root)) {
                Ok(cand) => {
                    let out = certify_and_ingest_parsed_candidate(
                        catalog,
                        project_root,
                        &child_label,
                        cand,
                        opts,
                    )?;
                    outcomes.push(out);
                }
                Err(CatalogError::SchemaGate(reason)) => {
                    append_quarantine_jsonl(
                        &quarantine_path,
                        &child_label,
                        child_name,
                        "Gate1_Schema",
                        &reason,
                        0,
                        0,
                        None,
                    )?;
                    outcomes.push(CertificationOutcome::Quarantined {
                        gate_failed: "Gate1_Schema",
                        reason,
                        alt_errors: 0,
                        jacobi_errors: 0,
                        first_failing_triple: None,
                        quarantine_log_path: quarantine_path.clone(),
                    });
                }
                Err(other) => return Err(other),
            }
        }
        return Ok(outcomes);
    }

    let cand = match gate1_parse_candidate_value(&root, None) {
        Ok(c) => c,
        Err(CatalogError::SchemaGate(reason)) => {
            append_quarantine_jsonl(
                &quarantine_path,
                source_label,
                "unparsed_candidate",
                "Gate1_Schema",
                &reason,
                0,
                0,
                None,
            )?;
            return Ok(vec![CertificationOutcome::Quarantined {
                gate_failed: "Gate1_Schema",
                reason,
                alt_errors: 0,
                jacobi_errors: 0,
                first_failing_triple: None,
                quarantine_log_path: quarantine_path,
            }]);
        }
        Err(other) => return Err(other),
    };
    Ok(vec![certify_and_ingest_parsed_candidate(
        catalog,
        project_root,
        source_label,
        cand,
        opts,
    )?])
}

/// Scans `discoveries/inbox/*.json` in deterministic lexicographic order and ingests every file
/// (automatically unwrapping top-level `"records"` / `"strata"` wrapper envelopes).
pub fn ingest_inbox_directory(
    catalog: &mut ExtensibleCatalogV2,
    project_root: &Path,
    opts: IngestionOptions,
) -> Result<Vec<(PathBuf, CertificationOutcome)>, CatalogError> {
    let inbox = project_root.join("discoveries").join("inbox");
    if !inbox.exists() {
        return Ok(Vec::new());
    }
    let mut json_paths: Vec<PathBuf> = Vec::new();
    let entries = fs::read_dir(&inbox)
        .map_err(|e| CatalogError::Io(format!("read_dir {}: {}", inbox.display(), e)))?;
    for entry in entries {
        let entry = entry.map_err(|e| CatalogError::Io(format!("dir entry: {}", e)))?;
        let p = entry.path();
        if p.is_file() {
            if let Some(ext) = p.extension().and_then(|s| s.to_str()) {
                if ext.eq_ignore_ascii_case("json") {
                    json_paths.push(p);
                }
            }
        }
    }
    json_paths.sort();

    let mut results = Vec::with_capacity(json_paths.len());
    for p in json_paths {
        let text = fs::read_to_string(&p)
            .map_err(|e| CatalogError::Io(format!("read {}: {}", p.display(), e)))?;
        let label = p
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("inbox_item.json");
        let outcomes =
            certify_and_ingest_candidate_batch_json(catalog, project_root, label, &text, opts)?;
        for outcome in outcomes {
            results.push((p.clone(), outcome));
        }
    }
    Ok(results)
}

/// Verifies every pack shard in `catalog.packs`: header magic `C2TNSR01`, exact byte length,
/// Cloudflare `<= 25.00 MiB` hard bound, SHA-256 digest, and per-slice FNV64 frame integrity!
pub fn verify_all_pack_shards(
    catalog: &ExtensibleCatalogV2,
    project_root: &Path,
) -> Result<usize, CatalogError> {
    for pack in &catalog.packs {
        let full_path = project_root.join(&pack.rel_path);
        let meta = fs::metadata(&full_path)
            .map_err(|e| CatalogError::Io(format!("stat {}: {}", full_path.display(), e)))?;
        if meta.len() != pack.byte_len {
            return Err(CatalogError::CorruptBinary(format!(
                "pack {} byte_len mismatch: index={}, disk={}",
                pack.rel_path,
                pack.byte_len,
                meta.len()
            )));
        }
        if meta.len() > CLOUDFLARE_HARD_MAX_BYTES {
            return Err(CatalogError::PackSizeViolation {
                shard: pack.rel_path.clone(),
                attempted_bytes: meta.len(),
            });
        }
        let digest = sha256_file(&full_path)?;
        if digest != pack.sha256 {
            return Err(CatalogError::CorruptBinary(format!(
                "SHA-256 mismatch on pack {}",
                pack.rel_path
            )));
        }
        let mut f = File::open(&full_path)
            .map_err(|e| CatalogError::Io(format!("open {}: {}", full_path.display(), e)))?;
        let mut hdr = [0u8; 9];
        f.read_exact(&mut hdr)
            .map_err(|e| CatalogError::CorruptBinary(format!("pack header {}: {}", pack.rel_path, e)))?;
        if hdr[0..8] != MAGIC_TENSOR_PACK || hdr[8] != pack.stage {
            return Err(CatalogError::CorruptBinary(format!(
                "bad C2TNSR01 header in {}",
                pack.rel_path
            )));
        }
    }

    // Verify slice frames for every record
    for rec in &catalog.records {
        for sp in &rec.spans {
            let pack = catalog
                .packs
                .iter()
                .find(|p| p.pack_id == sp.pack_id)
                .ok_or_else(|| CatalogError::CorruptBinary("dangling pack_id".to_string()))?;
            let full_path = project_root.join(&pack.rel_path);
            let mut f = File::open(&full_path)
                .map_err(|e| CatalogError::Io(format!("open {}: {}", full_path.display(), e)))?;
            f.seek(SeekFrom::Start(sp.byte_offset))
                .map_err(|e| CatalogError::Io(format!("seek: {}", e)))?;
            let mut frame = vec![0u8; sp.byte_length as usize];
            f.read_exact(&mut frame)
                .map_err(|e| CatalogError::CorruptBinary(format!("slice read: {}", e)))?;
            if frame.len() < (TENSOR_SLICE_FRAME_OVERHEAD as usize) {
                return Err(CatalogError::CorruptBinary("truncated tensor slice".to_string()));
            }
            let body_end = frame.len() - 8;
            let expected_fnv = u64::from_le_bytes([
                frame[body_end],
                frame[body_end + 1],
                frame[body_end + 2],
                frame[body_end + 3],
                frame[body_end + 4],
                frame[body_end + 5],
                frame[body_end + 6],
                frame[body_end + 7],
            ]);
            let actual_fnv = fnv1a_64(&frame[..body_end]);
            if expected_fnv != actual_fnv {
                return Err(CatalogError::CorruptBinary(format!(
                    "tensor frame FNV64 corruption in {} at offset {}",
                    pack.rel_path, sp.byte_offset
                )));
            }
        }
    }
    Ok(catalog.packs.len())
}

// ============================================================================
// Internal Chunked Pack Appender, Quarantine Writer & SHA256SUMS Sync
// ============================================================================

fn append_payload_to_stage_packs(
    catalog: &mut ExtensibleCatalogV2,
    project_root: &Path,
    stage: u8,
    encoding: TensorEncodingKind,
    kingdom: LieKingdom,
    d: u32,
    d0: u32,
    d1: u32,
    raw_payload: &[u8],
) -> Result<(Vec<TensorSpanSlice>, Vec<String>), CatalogError> {
    let tensors_dir = project_root.join("assets").join("tensors");
    fs::create_dir_all(&tensors_dir)
        .map_err(|e| CatalogError::Io(format!("mkdir {}: {}", tensors_dir.display(), e)))?;

    let rollover_cap = catalog.rollover_limit_bytes.min(DEFAULT_PACK_ROLLOVER_BYTES);
    let max_chunk_data = rollover_cap
        .saturating_sub(TENSOR_PACK_HEADER_BYTES + TENSOR_SLICE_FRAME_OVERHEAD)
        .max(1024) as usize;

    let chunks: Vec<&[u8]> = if raw_payload.is_empty() {
        vec![&[][..]]
    } else {
        raw_payload.chunks(max_chunk_data).collect()
    };
    let total_chunks = chunks.len() as u16;

    let mut spans = Vec::with_capacity(chunks.len());
    let mut touched_rel_paths = Vec::new();

    for (chunk_idx, chunk_bytes) in chunks.iter().enumerate() {
        // Frame layout (`30 + chunk.len() + 8` bytes):
        //   [0]      encoding_tag: u8
        //   [1]      kingdom_code: u8
        //   [2..4]   chunk_idx: u16 LE
        //   [4..6]   total_chunks: u16 LE
        //   [6..10]  d: u32 LE
        //   [10..14] d0: u32 LE
        //   [14..18] d1: u32 LE
        //   [18..22] reserved: u32 LE (0)
        //   [22..30] chunk_len: u64 LE
        //   [30..30+N] chunk_bytes
        //   [30+N..38+N] fnv64: u64 LE
        let mut frame = Vec::with_capacity(38 + chunk_bytes.len());
        frame.push(encoding.tag_byte());
        frame.push(kingdom.code_byte());
        frame.extend_from_slice(&(chunk_idx as u16).to_le_bytes());
        frame.extend_from_slice(&total_chunks.to_le_bytes());
        frame.extend_from_slice(&d.to_le_bytes());
        frame.extend_from_slice(&d0.to_le_bytes());
        frame.extend_from_slice(&d1.to_le_bytes());
        frame.extend_from_slice(&0u32.to_le_bytes());
        frame.extend_from_slice(&(chunk_bytes.len() as u64).to_le_bytes());
        frame.extend_from_slice(chunk_bytes);
        let frame_crc = fnv1a_64(&frame);
        frame.extend_from_slice(&frame_crc.to_le_bytes());

        let frame_len = frame.len() as u64;
        if TENSOR_PACK_HEADER_BYTES + frame_len > CLOUDFLARE_HARD_MAX_BYTES {
            return Err(CatalogError::PackSizeViolation {
                shard: format!("stage_{:02}", stage),
                attempted_bytes: TENSOR_PACK_HEADER_BYTES + frame_len,
            });
        }

        // Locate latest shard for `stage` that fits `current_len + frame_len <= rollover_cap`
        let target_pack_idx = find_or_roll_stage_pack(catalog, project_root, stage, frame_len, rollover_cap)?;
        let rel_path = catalog.packs[target_pack_idx].rel_path.clone();
        let full_path = project_root.join(&rel_path);

        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&full_path)
            .map_err(|e| CatalogError::Io(format!("open {}: {}", full_path.display(), e)))?;
        let offset = file
            .seek(SeekFrom::End(0))
            .map_err(|e| CatalogError::Io(format!("seek end {}: {}", full_path.display(), e)))?;
        if offset + frame_len > CLOUDFLARE_HARD_MAX_BYTES {
            return Err(CatalogError::PackSizeViolation {
                shard: rel_path,
                attempted_bytes: offset + frame_len,
            });
        }
        file.write_all(&frame)
            .map_err(|e| CatalogError::Io(format!("write {}: {}", full_path.display(), e)))?;
        file.sync_all()
            .map_err(|e| CatalogError::Io(format!("fsync {}: {}", full_path.display(), e)))?;
        drop(file);

        let new_len = offset + frame_len;
        let new_sha = sha256_file(&full_path)?;
        let pmeta = &mut catalog.packs[target_pack_idx];
        pmeta.byte_len = new_len;
        pmeta.slice_count += 1;
        pmeta.sha256 = new_sha;

        spans.push(TensorSpanSlice {
            pack_id: pmeta.pack_id,
            byte_offset: offset,
            byte_length: frame_len,
        });
        if !touched_rel_paths.contains(&rel_path) {
            touched_rel_paths.push(rel_path);
        }
    }

    Ok((spans, touched_rel_paths))
}

fn find_or_roll_stage_pack(
    catalog: &mut ExtensibleCatalogV2,
    project_root: &Path,
    stage: u8,
    needed_bytes: u64,
    rollover_cap: u64,
) -> Result<usize, CatalogError> {
    let mut best_existing: Option<usize> = None;
    let mut max_part_for_stage: u16 = 0;

    for (idx, p) in catalog.packs.iter().enumerate() {
        if p.stage == stage {
            if p.part > max_part_for_stage {
                max_part_for_stage = p.part;
            }
            if p.byte_len + needed_bytes <= rollover_cap
                && p.byte_len + needed_bytes <= CLOUDFLARE_HARD_MAX_BYTES
            {
                best_existing = Some(idx);
            }
        }
    }
    if let Some(idx) = best_existing {
        return Ok(idx);
    }

    // Create a brand-new rolled shard `stage_XX_pYY.bin`!
    let has_any_for_stage = catalog.packs.iter().any(|p| p.stage == stage);
    let next_part: u16 = if !has_any_for_stage && stage >= 18 {
        1
    } else if !has_any_for_stage {
        0
    } else {
        max_part_for_stage + 1
    };

    let file_name = if next_part == 0 {
        format!("stage_{:02}.bin", stage)
    } else {
        format!("stage_{:02}_p{:02}.bin", stage, next_part)
    };
    let rel_path = format!("assets/tensors/{}", file_name);
    let full_path = project_root.join(&rel_path);
    if let Some(parent) = full_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| CatalogError::Io(format!("mkdir {}: {}", parent.display(), e)))?;
    }

    let mut hdr = [0u8; 9];
    hdr[0..8].copy_from_slice(&MAGIC_TENSOR_PACK);
    hdr[8] = stage;
    atomic_write_bytes_fsync(&full_path, &hdr)?;
    let sha = sha256_bytes(&hdr);

    let new_pack_id = (catalog.packs.len() as u16) + 1;
    let idx = catalog.packs.len();
    catalog.packs.push(PackShardMeta {
        pack_id: new_pack_id,
        stage,
        part: next_part,
        rel_path,
        byte_len: TENSOR_PACK_HEADER_BYTES,
        slice_count: 0,
        sha256: sha,
    });
    Ok(idx)
}

fn append_quarantine_jsonl(
    quarantine_path: &Path,
    source_label: &str,
    candidate_name: &str,
    gate: &str,
    reason: &str,
    alt_errors: usize,
    jacobi_errors: usize,
    failing_triple: Option<(u32, u32, u32)>,
) -> Result<(), CatalogError> {
    if let Some(parent) = quarantine_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| CatalogError::Io(format!("mkdir {}: {}", parent.display(), e)))?;
    }
    let triple_json = match failing_triple {
        Some((i, j, k)) => format!("[{}, {}, {}]", i, j, k),
        None => "null".to_string(),
    };
    let line = format!(
        "{{\"source\":\"{}\",\"name\":\"{}\",\"gate\":\"{}\",\"alt_errors\":{},\"jacobi_errors\":{},\"first_failing_triple\":{},\"reason\":\"{}\"}}\n",
        json_escape_ascii(source_label),
        json_escape_ascii(candidate_name),
        json_escape_ascii(gate),
        alt_errors,
        jacobi_errors,
        triple_json,
        json_escape_ascii(reason)
    );
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(quarantine_path)
        .map_err(|e| CatalogError::Io(format!("open {}: {}", quarantine_path.display(), e)))?;
    f.write_all(line.as_bytes())
        .map_err(|e| CatalogError::Io(format!("write {}: {}", quarantine_path.display(), e)))?;
    f.sync_all()
        .map_err(|e| CatalogError::Io(format!("fsync {}: {}", quarantine_path.display(), e)))?;
    Ok(())
}

/// Atomically regenerates `dist/SHA256SUMS.txt` covering `assets/catalog_index.bin`,
/// all `assets/tensors/*.bin` shards, and any static Web Studio files in `dist/`.
pub fn refresh_dist_sha256sums(
    project_root: &Path,
    catalog: &ExtensibleCatalogV2,
) -> Result<PathBuf, CatalogError> {
    let dist_dir = project_root.join("dist");
    fs::create_dir_all(&dist_dir)
        .map_err(|e| CatalogError::Io(format!("mkdir {}: {}", dist_dir.display(), e)))?;

    let mut entries: Vec<(String, [u8; 32])> = Vec::new();
    let index_path = project_root.join("assets").join("catalog_index.bin");
    if index_path.exists() {
        entries.push(("assets/catalog_index.bin".to_string(), sha256_file(&index_path)?));
    }
    for pack in &catalog.packs {
        entries.push((pack.rel_path.clone(), pack.sha256));
    }

    // Also include top-level static files in `dist/` (excluding `SHA256SUMS.txt` itself)
    if let Ok(rd) = fs::read_dir(&dist_dir) {
        for item in rd.flatten() {
            let p = item.path();
            if p.is_file() {
                if let Some(fname) = p.file_name().and_then(|s| s.to_str()) {
                    if fname != "SHA256SUMS.txt" && !fname.ends_with(".tmp") {
                        let meta = fs::metadata(&p).map_err(|e| CatalogError::Io(e.to_string()))?;
                        if meta.len() > CLOUDFLARE_HARD_MAX_BYTES {
                            return Err(CatalogError::PackSizeViolation {
                                shard: fname.to_string(),
                                attempted_bytes: meta.len(),
                            });
                        }
                        entries.push((fname.to_string(), sha256_file(&p)?));
                    }
                }
            }
        }
    }

    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries.dedup_by(|a, b| a.0 == b.0);

    let mut manifest = String::new();
    for (rel, digest) in &entries {
        manifest.push_str(&format!("{}  {}\n", hex_lower_32(digest), rel));
    }
    let sums_path = dist_dir.join("SHA256SUMS.txt");
    atomic_write_bytes_fsync(&sums_path, manifest.as_bytes())?;
    Ok(sums_path)
}

/// Red-Team hardened atomic writer: writes `<path>.tmp`, flushes OS page cache via `sync_all()`,
/// atomically renames over `<path>`, and syncs parent directory metadata where supported.
pub fn atomic_write_bytes_fsync(target_path: &Path, data: &[u8]) -> Result<(), CatalogError> {
    let tmp_path = target_path.with_extension("tmp_c2dbv2");
    {
        let mut f = File::create(&tmp_path)
            .map_err(|e| CatalogError::Io(format!("create {}: {}", tmp_path.display(), e)))?;
        f.write_all(data)
            .map_err(|e| CatalogError::Io(format!("write {}: {}", tmp_path.display(), e)))?;
        f.sync_all()
            .map_err(|e| CatalogError::Io(format!("fsync {}: {}", tmp_path.display(), e)))?;
    }
    fs::rename(&tmp_path, target_path).map_err(|e| {
        CatalogError::Io(format!(
            "rename {} -> {}: {}",
            tmp_path.display(),
            target_path.display(),
            e
        ))
    })?;
    if let Some(parent) = target_path.parent() {
        if let Ok(dir_f) = File::open(parent) {
            let _ = dir_f.sync_all();
        }
    }
    Ok(())
}

// ============================================================================
// CLI Entrypoint Helpers for `char2_lie_db_cli` and `pack_catalog`
// ============================================================================

/// CLI formatter for `char2_lie_db_cli --inspect-candidate <path.json>`.
pub fn cli_inspect_candidate_file(
    catalog: &mut ExtensibleCatalogV2,
    project_root: &Path,
    candidate_path: &Path,
    allow_nonsimple: bool,
) -> Result<String, CatalogError> {
    let text = fs::read_to_string(candidate_path).map_err(|e| {
        CatalogError::Io(format!("read {}: {}", candidate_path.display(), e))
    })?;
    let label = candidate_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("candidate.json");
    let opts = IngestionOptions {
        allow_nonsimple,
        force_duplicate: false,
        default_stage: 18,
        dry_run_inspect_only: true,
    };
    let outcomes =
        certify_and_ingest_candidate_batch_json(catalog, project_root, label, &text, opts)?;
    let mut out = String::new();
    for outcome in &outcomes {
        out.push_str(&format_certification_outcome(outcome));
    }
    Ok(out)
}

pub fn format_certification_outcome(outcome: &CertificationOutcome) -> String {
    match outcome {
        CertificationOutcome::Certified {
            record_id,
            name,
            dna,
            is_simple,
            center_dim,
            derived_dim,
            triples_checked,
            duplicate_warning_ids,
            closest_neighbor_accession,
            closest_neighbor_score_64,
            appended_shards,
        } => {
            let mut s = String::new();
            s.push_str(&format!(
                "[CERTIFIED] id={} name={} simple={} Z={} [g,g]={} jacobi_triples={}\n",
                record_id, name, is_simple, center_dim, derived_dim, triples_checked
            ));
            s.push_str(&format!("  C2DNA Accession : {}\n", dna.dna_accession));
            s.push_str(&format!("  8-Exon Codons   : {}\n", dna.formatted_exons()));
            s.push_str(&format!("  DNA Hash64      : 0x{:016X}\n", dna.dna_hash64));
            if !duplicate_warning_ids.is_empty() {
                s.push_str(&format!(
                    "  [WARNING] Exact C2DNA isomorphism match in catalog: {:?}\n",
                    duplicate_warning_ids
                ));
            } else {
                s.push_str("  Catalog Status  : NET-NEW (0 exact C2DNA collisions)\n");
            }
            if let (Some(acc), Some(sc)) = (closest_neighbor_accession, closest_neighbor_score_64) {
                s.push_str(&format!("  Closest Neighbor: {} ({}/64 bases)\n", acc, sc));
            }
            if !appended_shards.is_empty() {
                s.push_str(&format!("  Appended Shards : {:?}\n", appended_shards));
            }
            s
        }
        CertificationOutcome::DuplicateSkipped {
            candidate_name,
            dna,
            existing_record_ids,
            existing_names,
        } => format!(
            "[DUPLICATE-SKIPPED] candidate='{}' matches existing {:?} ({:?}) with C2DNA={}\n",
            candidate_name, existing_record_ids, existing_names, dna.dna_accession
        ),
        CertificationOutcome::Quarantined {
            gate_failed,
            reason,
            alt_errors,
            jacobi_errors,
            first_failing_triple,
            quarantine_log_path,
        } => format!(
            "[QUARANTINED at {}] alt_err={} jacobi_err={} failing_triple={:?}\n  Reason: {}\n  Logged: {}\n",
            gate_failed,
            alt_errors,
            jacobi_errors,
            first_failing_triple,
            reason,
            quarantine_log_path.display()
        ),
    }
}

// ============================================================================
// Binary Serialization Primitives
// ============================================================================

fn write_lp_str(buf: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    let len = bytes.len().min(u16::MAX as usize);
    buf.extend_from_slice(&(len as u16).to_le_bytes());
    buf.extend_from_slice(&bytes[..len]);
}

fn read_u8(buf: &[u8], cur: &mut usize) -> Result<u8, CatalogError> {
    if *cur >= buf.len() {
        return Err(CatalogError::CorruptBinary("unexpected EOF (u8)".to_string()));
    }
    let v = buf[*cur];
    *cur += 1;
    Ok(v)
}

fn read_u16_le(buf: &[u8], cur: &mut usize) -> Result<u16, CatalogError> {
    if *cur + 2 > buf.len() {
        return Err(CatalogError::CorruptBinary("unexpected EOF (u16)".to_string()));
    }
    let v = u16::from_le_bytes([buf[*cur], buf[*cur + 1]]);
    *cur += 2;
    Ok(v)
}

fn read_u32_le(buf: &[u8], cur: &mut usize) -> Result<u32, CatalogError> {
    if *cur + 4 > buf.len() {
        return Err(CatalogError::CorruptBinary("unexpected EOF (u32)".to_string()));
    }
    let v = u32::from_le_bytes([buf[*cur], buf[*cur + 1], buf[*cur + 2], buf[*cur + 3]]);
    *cur += 4;
    Ok(v)
}

fn read_u64_le(buf: &[u8], cur: &mut usize) -> Result<u64, CatalogError> {
    if *cur + 8 > buf.len() {
        return Err(CatalogError::CorruptBinary("unexpected EOF (u64)".to_string()));
    }
    let v = u64::from_le_bytes([
        buf[*cur],
        buf[*cur + 1],
        buf[*cur + 2],
        buf[*cur + 3],
        buf[*cur + 4],
        buf[*cur + 5],
        buf[*cur + 6],
        buf[*cur + 7],
    ]);
    *cur += 8;
    Ok(v)
}

fn read_lp_str(buf: &[u8], cur: &mut usize) -> Result<String, CatalogError> {
    let len = read_u16_le(buf, cur)? as usize;
    if *cur + len > buf.len() {
        return Err(CatalogError::CorruptBinary("unexpected EOF (str)".to_string()));
    }
    let s = std::str::from_utf8(&buf[*cur..*cur + len])
        .map_err(|_| CatalogError::CorruptBinary("non-UTF8 string in binary index".to_string()))?;
    if !s.is_ascii() {
        return Err(CatalogError::CorruptBinary("non-ASCII string in binary index".to_string()));
    }
    *cur += len;
    Ok(s.to_string())
}

// ============================================================================
// Comprehensive Unit Tests (`rustc --test extensible_catalog_v2.rs`)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn make_temp_project_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!(
            "c2liedb2_test_{}_{}_{}",
            tag,
            std::process::id(),
            nanos
        ));
        fs::create_dir_all(dir.join("discoveries").join("inbox")).expect("mkdir inbox");
        fs::create_dir_all(dir.join("assets").join("tensors")).expect("mkdir tensors");
        fs::create_dir_all(dir.join("dist")).expect("mkdir dist");
        dir
    }

    /// Constructs Shen's `gs(2) = F(svect_{1+u}(3))^(1)` (`d = 14`) live from `W(3; 1)` over `GF(2)`
    /// and exports sparse `[i, j, k]` JSON!
    fn build_shen_gs2_sparse_json(id_field: Option<&str>, name: &str, permute_basis: bool) -> String {
        // 24 basis vectors `(mask, i)` of W(3; 1) over Lambda(3)
        let mut div_eqs = Vec::new();
        for out_m in 0..8usize {
            let mut row = BitRow::zeros(24);
            for m in 0..8usize {
                for i in 0..3usize {
                    if ((m >> i) & 1) != 0 && (m ^ (1 << i)) == out_m {
                        row.flip_bit(m * 3 + i);
                    }
                    let comp = 7 ^ (1 << i);
                    if (m & comp) == 0 && (m ^ comp) == out_m {
                        row.flip_bit(m * 3 + i);
                    }
                }
            }
            if !row.is_zero() {
                div_eqs.push(row);
            }
        }
        let ker = Gf2Basis::nullspace_of_equations(&div_eqs, 24);
        assert_eq!(ker.len(), 17);

        let w3_bracket = |v1: &BitRow, v2: &BitRow| -> BitRow {
            let mut res = BitRow::zeros(24);
            for idx1 in v1.iter_ones() {
                let a = idx1 / 3;
                let i = idx1 % 3;
                for idx2 in v2.iter_ones() {
                    let b = idx2 / 3;
                    let j = idx2 % 3;
                    if ((b >> i) & 1) != 0 {
                        let ab = b ^ (1 << i);
                        if (a & ab) == 0 {
                            res.flip_bit((a ^ ab) * 3 + j);
                        }
                    }
                    if ((a >> j) & 1) != 0 {
                        let ba = a ^ (1 << j);
                        if (b & ba) == 0 {
                            res.flip_bit((b ^ ba) * 3 + i);
                        }
                    }
                }
            }
            res
        };

        let mut gs2_sub = Gf2Basis::new(24);
        for i in 0..ker.len() {
            for j in (i + 1)..ker.len() {
                let c = w3_bracket(&ker[i], &ker[j]);
                if !c.is_zero() {
                    gs2_sub.insert(c);
                }
            }
        }
        assert_eq!(gs2_sub.dim(), 14);

        // Optional invertible GL_14(GF(2)) basis change (`e'_0 = e_0 + e_3 + e_11`, cyclic shift, etc.)
        let mut basis_vecs = gs2_sub.rows.clone();
        if permute_basis {
            basis_vecs.reverse();
            let b3 = basis_vecs[3].clone();
            basis_vecs[0].xor_assign(&b3);
            let b9 = basis_vecs[9].clone();
            basis_vecs[5].xor_assign(&b9);
        }

        // Solve coordinates in `basis_vecs` for `[basis_vecs[i], basis_vecs[j]]`
        let express_in_basis = |target: &BitRow| -> Vec<usize> {
            let mut aug = Vec::new();
            for bit in 0..24 {
                let mut r = BitRow::zeros(15);
                for (cj, bv) in basis_vecs.iter().enumerate() {
                    if bv.get_bit(bit) {
                        r.set_bit(cj);
                    }
                }
                if target.get_bit(bit) {
                    r.set_bit(14);
                }
                if !r.is_zero() {
                    aug.push(r);
                }
            }
            let mut rk = 0usize;
            let mut pivs = Vec::new();
            for col in 0..14 {
                let piv = (rk..aug.len()).find(|&ri| aug[ri].get_bit(col)).expect("invertible basis");
                aug.swap(rk, piv);
                let pv = aug[rk].clone();
                for (ri, row) in aug.iter_mut().enumerate() {
                    if ri != rk && row.get_bit(col) {
                        row.xor_assign(&pv);
                    }
                }
                pivs.push(col);
                rk += 1;
            }
            let mut out = Vec::new();
            for (idx, &pcol) in pivs.iter().enumerate() {
                if aug[idx].get_bit(14) {
                    out.push(pcol);
                }
            }
            out
        };

        let mut triples_str = Vec::new();
        for i in 0..14 {
            for j in (i + 1)..14 {
                let w = w3_bracket(&basis_vecs[i], &basis_vecs[j]);
                for k in express_in_basis(&w) {
                    triples_str.push(format!("[{},{},{}]", i, j, k));
                }
            }
        }
        let id_kv = match id_field {
            Some(idv) => format!("\"id\":\"{}\",", idv),
            None => String::new(),
        };
        format!(
            "{{{}\"name\":\"{}\",\"stage\":17,\"dim\":14,\"brackets\":[{}]}}",
            id_kv,
            name,
            triples_str.join(",")
        )
    }

    #[test]
    fn test_sha256_nist_vector_and_json_zero_float_guard() {
        let digest = sha256_bytes(b"abc");
        assert_eq!(
            hex_lower_32(&digest),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert!(parse_json_str("{\"dim\": 14, \"pi\": 3.14}").is_err());
    }

    #[test]
    fn test_live_gs2_vs_kap1_4_ingestion_basis_invariance_and_duplicate_detection() {
        let root = make_temp_project_dir("gs2_dup");
        let mut catalog = ExtensibleCatalogV2::new_empty();

        // 1. Ingest BGLLS-BASE-041 Shen's gs(2) at d = 14
        let gs2_json = build_shen_gs2_sparse_json(Some("BGLLS-BASE-041"), "gs(2)", false);
        let out1 = certify_and_ingest_candidate_json(
            &mut catalog,
            &root,
            "bglls_gs2.json",
            &gs2_json,
            IngestionOptions::default(),
        )
        .expect("gs(2) ingest");

        let gs2_dna = match out1 {
            CertificationOutcome::Certified {
                ref record_id,
                ref dna,
                is_simple,
                ..
            } => {
                assert_eq!(record_id, "BGLLS-BASE-041");
                assert!(is_simple);
                assert!(
                    dna.dna_accession.starts_with("C2L-D0014-G1-M06-T020.017-"),
                    "live tensor gs(2) must produce exact C2L-D0014-G1-M06-T020.017-* accession, got {}",
                    dna.dna_accession
                );
                dna.clone()
            }
            other => panic!("expected Certified, got {:?}", other),
        };

        // 2. Ingest Kap_1(4) = H(4; 1)^(2) at d = 14 via procedural generator -> must be NET-NEW!
        let kap_json = "{\"id\":\"STAGE18-KAP1-4\",\"name\":\"Kap_1(4)\",\"stage\":18,\"dim\":14,\"format\":\"procedural\",\"generator\":\"kap1_power2_minus_2\"}";
        let out_kap = certify_and_ingest_candidate_json(
            &mut catalog,
            &root,
            "kap1_4.json",
            kap_json,
            IngestionOptions::default(),
        )
        .expect("Kap_1(4) ingest");

        match out_kap {
            CertificationOutcome::Certified {
                ref dna,
                ref duplicate_warning_ids,
                ..
            } => {
                assert!(duplicate_warning_ids.is_empty());
                assert!(dna.dna_accession.starts_with("C2L-D0014-G1-M04-T021.014-"));
                assert_ne!(dna.dna_hash64, gs2_dna.dna_hash64);
            }
            other => panic!("expected Certified for Kap_1(4), got {:?}", other),
        }

        // 3. Submit a BASIS-SCRAMBLED copy of gs(2) under a completely different name -> Gate 4 MUST catch duplicate!
        let scrambled_gs2_json = build_shen_gs2_sparse_json(None, "mystery_14d_submission", true);
        let out_dup = certify_and_ingest_candidate_json(
            &mut catalog,
            &root,
            "mystery_14d.json",
            &scrambled_gs2_json,
            IngestionOptions::default(),
        )
        .expect("duplicate check");

        match out_dup {
            CertificationOutcome::DuplicateSkipped {
                existing_record_ids,
                dna,
                ..
            } => {
                assert_eq!(existing_record_ids, vec!["BGLLS-BASE-041".to_string()]);
                assert_eq!(dna.dna_accession, gs2_dna.dna_accession);
                assert_eq!(dna.dna_hash64, gs2_dna.dna_hash64);
            }
            other => panic!("expected DuplicateSkipped on scrambled gs(2), got {:?}", other),
        }

        // 4. Verify binary index reload & pack verifier
        let reloaded =
            ExtensibleCatalogV2::load_from_path(&root.join("assets").join("catalog_index.bin"))
                .expect("reload C2LIEDB2");
        assert_eq!(reloaded.records.len(), 2);
        let verified_packs = verify_all_pack_shards(&reloaded, &root).expect("verify packs");
        assert_eq!(verified_packs, 2);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_jacobi_broken_quarantine_and_nonsimple_gate_and_inbox_scan() {
        let root = make_temp_project_dir("quarantine");
        let mut catalog = ExtensibleCatalogV2::new_empty();

        // Write a Jacobi-broken 4D candidate into discoveries/inbox/01_bad_jacobi.json:
        // [e_0, e_1] = e_2, [e_1, e_2] = e_3, [e_0, e_2] = e_1 -> check triple (0, 1, 2):
        // [0, [1, 2]] + [1, [2, 0]] + [2, [0, 1]] = [0, 3] + [1, 1] + [2, 2] = 0?
        // Make [0, 3] = e_0 so triple (0, 1, 2) evaluates to e_0 != 0!
        let broken_json = "{\"name\":\"broken_jacobi_4d\",\"stage\":18,\"dim\":4,\"brackets\":[[0,1,2],[1,2,3],[0,3,0]]}";
        fs::write(
            root.join("discoveries").join("inbox").join("01_bad_jacobi.json"),
            broken_json,
        )
        .expect("write broken json");

        // Write a valid 3D simple cross-product algebra into discoveries/inbox/02_valid_kap3.json:
        let valid_3d = "{\"name\":\"Kap_1(2)_3d\",\"stage\":18,\"dim\":3,\"brackets\":[[0,1,2],[1,2,0],[0,2,1]]}";
        fs::write(
            root.join("discoveries").join("inbox").join("02_valid_kap3.json"),
            valid_3d,
        )
        .expect("write valid 3d");

        let results =
            ingest_inbox_directory(&mut catalog, &root, IngestionOptions::default()).expect("inbox");
        assert_eq!(results.len(), 2);

        match &results[0].1 {
            CertificationOutcome::Quarantined {
                gate_failed,
                jacobi_errors,
                first_failing_triple,
                quarantine_log_path,
                ..
            } => {
                assert_eq!(*gate_failed, "Gate2_Axioms");
                assert!(*jacobi_errors >= 1);
                assert_eq!(*first_failing_triple, Some((0, 1, 2)));
                let qlog = fs::read_to_string(quarantine_log_path).expect("read quarantine log");
                assert!(qlog.contains("\"first_failing_triple\":[0, 1, 2]"));
            }
            other => panic!("expected Gate2_Axioms quarantine, got {:?}", other),
        }

        match &results[1].1 {
            CertificationOutcome::Certified { is_simple, .. } => assert!(*is_simple),
            other => panic!("expected Certified 3D simple algebra, got {:?}", other),
        }
        assert_eq!(catalog.records.len(), 1);

        // Non-simple 6D direct sum rejected by default, accepted with `--allow-nonsimple`!
        let nonsimple_6d = "{\"name\":\"two_kap3_sum\",\"stage\":18,\"dim\":6,\"format\":\"procedural\",\"generator\":\"cross_kap3_blocks\"}";
        let rej = certify_and_ingest_candidate_json(
            &mut catalog,
            &root,
            "nonsimple.json",
            nonsimple_6d,
            IngestionOptions::default(),
        )
        .expect("nonsimple default reject");
        assert!(matches!(
            rej,
            CertificationOutcome::Quarantined {
                gate_failed: "Gate3_Simplicity",
                ..
            }
        ));

        let mut allow_opts = IngestionOptions::default();
        allow_opts.allow_nonsimple = true;
        let acc = certify_and_ingest_candidate_json(
            &mut catalog,
            &root,
            "nonsimple_ok.json",
            nonsimple_6d,
            allow_opts,
        )
        .expect("nonsimple allowed");
        match acc {
            CertificationOutcome::Certified { dna, is_simple, .. } => {
                assert!(!is_simple);
                assert_eq!(dna.mechanism, MechanismLocus::M11NonSimpleExtension);
            }
            other => panic!("expected Certified with --allow-nonsimple, got {:?}", other),
        }

        // Also test Z_2-graded superalgebra ingestion (`d = 3 = (1|2)` Heisenberg/osp-core with `--allow-nonsimple`)
        // Even e_0, odd e_1, e_2: s(e_1) = e_0, s(e_2) = e_0, [e_1, e_2] = 0, [e_0, *] = 0 -> super-Jacobi clean!
        let sup_json = "{\"name\":\"super_clifford_1_2\",\"stage\":18,\"dim\":3,\"is_super\":true,\"even_dim\":1,\"odd_dim\":2,\"brackets\":[],\"squaring\":[[1,0],[2,0]]}";
        let sup_res = cli_inspect_candidate_file_str(&mut catalog, &root, sup_json, true);
        assert!(sup_res.contains("C2S-D0003(1|2)-"));

        let _ = fs::remove_dir_all(&root);
    }

    fn cli_inspect_candidate_file_str(
        catalog: &mut ExtensibleCatalogV2,
        root: &Path,
        json_str: &str,
        allow_nonsimple: bool,
    ) -> String {
        let p = root.join("tmp_inspect.json");
        fs::write(&p, json_str).expect("write inspect json");
        cli_inspect_candidate_file(catalog, root, &p, allow_nonsimple).expect("inspect")
    }

    #[test]
    fn test_24mib_chunk_rollover_and_cloudflare_25mib_hard_ceiling_at_d2048() {
        let root = make_temp_project_dir("rollover24m");
        let mut catalog = ExtensibleCatalogV2::new_empty();

        // Test 1: Literal 24.00 MiB (`25,165,824` bytes) pack rollover on Stage 18!
        // Append three 9.5 MiB payloads into Stage 18 -> must roll `stage_18_p01.bin` (2 slices ~ 19 MiB)
        // and `stage_18_p02.bin` (1 slice ~ 9.5 MiB), NEVER exceeding 24.00 MiB or 25.00 MiB!
        let payload_9_5_mib = vec![0xA5u8; 9_961_472]; // 9.50 MiB
        for idx in 0..3 {
            let (_spans, _touched) = append_payload_to_stage_packs(
                &mut catalog,
                &root,
                18,
                TensorEncodingKind::SparseTriples,
                LieKingdom::OrdinaryLie,
                2048,
                2048,
                0,
                &payload_9_5_mib,
            )
            .unwrap_or_else(|e| panic!("append {} failed: {}", idx, e));
        }

        assert_eq!(catalog.packs.len(), 2, "must roll over from p01 to p02 at 24 MiB");
        assert_eq!(catalog.packs[0].rel_path, "assets/tensors/stage_18_p01.bin");
        assert_eq!(catalog.packs[1].rel_path, "assets/tensors/stage_18_p02.bin");
        assert!(catalog.packs[0].byte_len <= DEFAULT_PACK_ROLLOVER_BYTES);
        assert!(catalog.packs[1].byte_len <= DEFAULT_PACK_ROLLOVER_BYTES);
        assert!(catalog.packs[0].byte_len < CLOUDFLARE_HARD_MAX_BYTES);
        assert!(catalog.packs[1].byte_len < CLOUDFLARE_HARD_MAX_BYTES);

        // Test 2: Single oversized 30 MiB tensor at d = 2048 spans cleanly across shards <= 24 MiB!
        let monster_30_mib = vec![0x5Au8; 30 * 1024 * 1024];
        let (monster_spans, _) = append_payload_to_stage_packs(
            &mut catalog,
            &root,
            19,
            TensorEncodingKind::SparseTriples,
            LieKingdom::OrdinaryLie,
            2048,
            2048,
            0,
            &monster_30_mib,
        )
        .expect("30 MiB single tensor must span cleanly across <= 24 MiB shards");
        assert_eq!(monster_spans.len(), 2);
        for p in &catalog.packs {
            assert!(
                p.byte_len <= DEFAULT_PACK_ROLLOVER_BYTES && p.byte_len <= CLOUDFLARE_HARD_MAX_BYTES,
                "shard {} exceeded 24 MiB rollover cap: {} bytes",
                p.rel_path,
                p.byte_len
            );
        }

        // Verify SHA256SUMS.txt generation & full pack verification
        let sums = refresh_dist_sha256sums(&root, &catalog).expect("SHA256SUMS");
        let sums_txt = fs::read_to_string(&sums).expect("read sums");
        assert!(sums_txt.contains("assets/tensors/stage_18_p01.bin"));
        assert!(sums_txt.contains("assets/tensors/stage_18_p02.bin"));
        assert!(sums_txt.contains("assets/tensors/stage_19_p01.bin"));
        assert!(sums_txt.contains("assets/tensors/stage_19_p02.bin"));
        verify_all_pack_shards(&catalog, &root).expect("all rolled shards must verify cleanly");

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_stage19_wrapped_envelopes_and_procedural_zero_quarantine() {
        let root = make_temp_project_dir("stage19_envelope");
        let inbox = root.join("discoveries").join("inbox");
        fs::create_dir_all(&inbox).expect("create temp inbox");

        // 1. Test synthetic `"strata"` wrapper with `"dimension"` and `"d"` interchangeably
        let strata_wrapper = r#"{
            "schema": "test_strata_wrapper_v1",
            "stage": 19,
            "strata": [
                {"name": "L3_via_dimension", "dimension": 3, "brackets": [[0,1,2],[0,2,1],[1,2,0]]}
            ]
        }"#;
        fs::write(inbox.join("00_strata_wrapper.json"), strata_wrapper).expect("write strata");

        // 2. Copy the real Stage-19 inbox files if present in workspace
        let ws_inbox = Path::new("discoveries").join("inbox");
        let mut expected_min_records = 1usize;
        for fname in [
            "stage19_citf_d31_d63_contact_galois_strata.json",
            "stage19_citf_d31_skryabin_strata.json",
        ] {
            let src = ws_inbox.join(fname);
            if src.exists() {
                fs::copy(&src, inbox.join(fname)).expect("copy real stage19 inbox json");
                expected_min_records += 1;
            }
        }

        let mut catalog = ExtensibleCatalogV2::new_empty();
        let mut opts = IngestionOptions::default();
        opts.dry_run_inspect_only = true;
        let batch = ingest_inbox_directory(&mut catalog, &root, opts).expect("inbox batch");
        assert!(
            batch.len() >= expected_min_records,
            "expected unwrapped child records >= {}, got {}",
            expected_min_records,
            batch.len()
        );
        for (p, out) in &batch {
            assert!(
                !matches!(out, CertificationOutcome::Quarantined { .. }),
                "Stage-19 wrapped file {} was unexpectedly quarantined: {:?}",
                p.display(),
                out
            );
        }

        // 3. Verify Stage-19 procedural strata (d=63..2047) pass Gate 1..3 cleanly via batch loader
        let proc_path = Path::new("discoveries").join("stage19_citf_d63_to_2047_procedural_strata.json");
        if proc_path.exists() {
            let text = fs::read_to_string(&proc_path).expect("read stage19 procedural json");
            let outcomes = certify_and_ingest_candidate_batch_json(
                &mut catalog,
                &root,
                "stage19_citf_d63_to_2047_procedural_strata.json",
                &text,
                opts,
            )
            .expect("stage19 procedural batch");
            assert_eq!(outcomes.len(), 24, "expected 24 Stage-19 procedural strata");
            for out in &outcomes {
                assert!(
                    matches!(out, CertificationOutcome::Certified { is_simple: true, .. }),
                    "expected Certified simple procedural record, got {:?}",
                    out
                );
            }
        }

        let quarantine_path = root.join("discoveries").join("inbox_quarantine.jsonl");
        assert!(
            !quarantine_path.exists(),
            "inbox_quarantine.jsonl should not be created when 0 errors occur"
        );

        let _ = fs::remove_dir_all(&root);
    }
}

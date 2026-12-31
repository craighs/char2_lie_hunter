//! Subtask 03: SparseTriplesU16 Mod-4 Skew-Symmetric Jacobi Liftability Sweep
//!
//! Zero-dependency pure Rust (`std` only) sweep engine that:
//!   1. Reads `assets/catalog_index.bin` and packed binary tensor shards
//!      (`assets/tensors/stage_XX.bin`), strictly respecting the 7-byte payload
//!      header (`u16 dim`, `u8 is_superalgebra`, `u32 count`) defined in
//!      `src/catalog_schema.rs` / `src/bin/pack_catalog.rs`.
//!   2. Cross-checks and supplements with `canonical_catalog/canonical_master_catalog.json`
//!      and `discoveries/gl_global_canonical_orbit_ledger_2535.json` (read-only).
//!   3. Sorts all target ordinary Lie algebra records by ascending dimension `d`
//!      so low- and mid-dimensional strata finish first.
//!   4. Enforces hardware/safety guardrails:
//!        - Dimension cap (`--max-dim`, default 63) -> `SKIPPED_DIM_CAP`
//!        - Missing/empty/truncated tensor guard -> `SKIPPED_NO_TENSOR`
//!        - Per-algebra timeout (`--timeout-sec`, default 30s) -> `TIMEOUT_EXCEEDED`
//!        - Incremental JSONL checkpointing with `fsync` every 25 records and resume.
//!   5. Executes exact F_2 Lie axiom verification, Jacobson [2]-restrictedness
//!      (`(ad e_i)^2 in Inn(L)`), and exact sparse F_2 Gaussian elimination for the
//!      mod-4 skew-symmetric Jacobi system `A * x = b` (`b = Omega_2(s) in Z^3(L, L)`
//!      modulo `B^3(L, L) = im(d_2)`).

#[path = "../catalog_schema.rs"]
mod catalog_schema;

use catalog_schema::{decode_tensor_payload, CatalogIndex, DecodedTensor, TensorEncoding};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::{Duration, Instant};

const DEFAULT_MAX_DIM: usize = 63;
const DEFAULT_TIMEOUT_SEC: u64 = 30;
const CHECKPOINT_FSYNC_INTERVAL: usize = 25;

// ============================================================================
// 1. Minimal Zero-Dependency JSON Parser (strictly read-only catalog ingestion)
// ============================================================================

#[derive(Debug, Clone)]
enum JVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

impl JVal {
    fn as_object(&self) -> Option<&BTreeMap<String, JVal>> {
        if let JVal::Obj(m) = self { Some(m) } else { None }
    }
    fn as_array(&self) -> Option<&Vec<JVal>> {
        if let JVal::Arr(a) = self { Some(a) } else { None }
    }
    fn as_str(&self) -> Option<&str> {
        if let JVal::Str(s) = self { Some(s.as_str()) } else { None }
    }
    fn parse_nonneg_int_token(raw: &str) -> Option<usize> {
        let s = raw.trim();
        if let Ok(v) = s.parse::<usize>() {
            return Some(v);
        }
        if let Some((whole, frac)) = s.split_once('.') {
            if !frac.is_empty() && frac.bytes().all(|b| b == b'0') {
                return whole.parse::<usize>().ok();
            }
        }
        None
    }
    fn as_usize(&self) -> Option<usize> {
        match self {
            JVal::Num(s) => Self::parse_nonneg_int_token(s),
            JVal::Str(s) => Self::parse_nonneg_int_token(s),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { src: s.as_bytes(), pos: 0 }
    }
    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.src.get(self.pos).copied()
    }
    fn parse_value(&mut self) -> Result<JVal, String> {
        let Some(c) = self.peek() else {
            return Err("Unexpected EOF".to_string());
        };
        match c {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => self.parse_str().map(JVal::Str),
            b't' | b'f' => self.parse_bool(),
            b'n' => self.parse_null(),
            b'-' | b'0'..=b'9' => self.parse_num(),
            _ => Err(format!("Unexpected byte {} at pos {}", c, self.pos)),
        }
    }
    fn parse_obj(&mut self) -> Result<JVal, String> {
        self.pos += 1;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            if self.peek() != Some(b'"') {
                return Err(format!("Expected string key at pos {}", self.pos));
            }
            let key = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("Expected ':' at pos {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    if self.peek() == Some(b'}') {
                        self.pos += 1;
                        break;
                    }
                }
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("Expected ',' or '}}' at pos {}", self.pos)),
            }
        }
        Ok(JVal::Obj(map))
    }
    fn parse_arr(&mut self) -> Result<JVal, String> {
        self.pos += 1;
        let mut arr = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JVal::Arr(arr));
        }
        loop {
            arr.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    if self.peek() == Some(b']') {
                        self.pos += 1;
                        break;
                    }
                }
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("Expected ',' or ']' at pos {}", self.pos)),
            }
        }
        Ok(JVal::Arr(arr))
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.src.get(self.pos) != Some(&b'"') {
            return Err(format!("Expected '\"' at pos {}", self.pos));
        }
        self.pos += 1;
        let mut out = Vec::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(String::from_utf8_lossy(&out).into_owned());
            } else if b == b'\\' && self.pos < self.src.len() {
                let esc = self.src[self.pos];
                self.pos += 1;
                match esc {
                    b'"' | b'\\' | b'/' => out.push(esc),
                    b'b' => out.push(0x08),
                    b'f' => out.push(0x0c),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'u' => {
                        if self.pos + 4 <= self.src.len() {
                            if let Ok(hex_s) = std::str::from_utf8(&self.src[self.pos..self.pos + 4]) {
                                if let Ok(code) = u32::from_str_radix(hex_s, 16) {
                                    if let Some(ch) = char::from_u32(code) {
                                        let mut buf = [0u8; 4];
                                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                                    }
                                }
                            }
                            self.pos += 4;
                        }
                    }
                    _ => out.push(esc),
                }
            } else {
                out.push(b);
            }
        }
        Err("Unterminated string".to_string())
    }
    fn parse_bool(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        if self.src[self.pos..].starts_with(b"true") {
            self.pos += 4;
            Ok(JVal::Bool(true))
        } else if self.src[self.pos..].starts_with(b"false") {
            self.pos += 5;
            Ok(JVal::Bool(false))
        } else {
            Err(format!("Invalid bool at pos {}", self.pos))
        }
    }
    fn parse_null(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        if self.src[self.pos..].starts_with(b"null") {
            self.pos += 4;
            Ok(JVal::Null)
        } else {
            Err(format!("Invalid null at pos {}", self.pos))
        }
    }
    fn parse_num(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b'-' | b'+' | b'0'..=b'9' | b'.' | b'e' | b'E' => self.pos += 1,
                _ => break,
            }
        }
        let s = std::str::from_utf8(&self.src[start..self.pos])
            .map_err(|e| format!("Invalid UTF-8 in number: {}", e))?;
        if s.is_empty()
            || !s.bytes().any(|b| b.is_ascii_digit())
            || !s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'-' | b'+' | b'.' | b'e' | b'E'))
        {
            return Err(format!("Bad number '{}'", s));
        }
        Ok(JVal::Num(s.to_string()))
    }
}

fn parse_json(s: &str) -> Result<JVal, String> {
    let mut p = JsonParser::new(s);
    p.parse_value()
}

fn json_escape_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c if c.is_ascii() => out.push(c),
            c => {
                // Ensure strict 7-bit ASCII output
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", unit));
                }
            }
        }
    }
    out.push('"');
    out
}

fn fmt_opt_bool(v: Option<bool>) -> &'static str {
    match v {
        Some(true) => "true",
        Some(false) => "false",
        None => "null",
    }
}

fn fmt_opt_usize(v: Option<usize>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn fmt_opt_u8(v: Option<u8>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn write_atomic_ascii(path: &Path, content: &str) -> std::io::Result<()> {
    assert!(
        content.is_ascii(),
        "Attempted to write non-ASCII bytes to {}",
        path.display()
    );
    let tmp = Path::new(&format!("{}.tmp", path.display())).to_path_buf();
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    {
        let mut f = File::create(&tmp)?;
        f.write_all(content.as_bytes())?;
        f.flush()?;
        f.sync_all()?;
    }
    fs::rename(&tmp, path)?;
    Ok(())
}

// ============================================================================
// 2. Core Data Types & Regime Classification
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LiftRegime {
    ChevalleyLiftable,
    ObstructedW2Jacobi,
    NonRestrictedLiftable,
    CorruptedJacobi,
    SkippedNoTensor,
    SkippedDimCap,
    TimeoutExceeded,
}

impl LiftRegime {
    fn as_str(&self) -> &'static str {
        match self {
            LiftRegime::ChevalleyLiftable => "CHEVALLEY_LIFTABLE",
            LiftRegime::ObstructedW2Jacobi => "OBSTRUCTED_W2_JACOBI",
            LiftRegime::NonRestrictedLiftable => "NON_RESTRICTED_LIFTABLE",
            LiftRegime::CorruptedJacobi => "CORRUPTED_JACOBI",
            LiftRegime::SkippedNoTensor => "SKIPPED_NO_TENSOR",
            LiftRegime::SkippedDimCap => "SKIPPED_DIM_CAP",
            LiftRegime::TimeoutExceeded => "TIMEOUT_EXCEEDED",
        }
    }

    fn from_str(s: &str) -> Option<Self> {
        match s {
            "CHEVALLEY_LIFTABLE" => Some(LiftRegime::ChevalleyLiftable),
            "OBSTRUCTED_W2_JACOBI" => Some(LiftRegime::ObstructedW2Jacobi),
            "NON_RESTRICTED_LIFTABLE" => Some(LiftRegime::NonRestrictedLiftable),
            "CORRUPTED_JACOBI" => Some(LiftRegime::CorruptedJacobi),
            "SKIPPED_NO_TENSOR" => Some(LiftRegime::SkippedNoTensor),
            "SKIPPED_DIM_CAP" => Some(LiftRegime::SkippedDimCap),
            "TIMEOUT_EXCEEDED" => Some(LiftRegime::TimeoutExceeded),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
struct SweepResult {
    id: String,
    d: usize,
    w2_jacobi_liftable: Option<bool>,
    h3_bockstein_rank: Option<u8>,
    is_restricted_p2: Option<bool>,
    elapsed_ms: u64,
    lift_regime: LiftRegime,
    tensor_source: String,
    nnz_brackets: usize,
    dim_inn: Option<usize>,
    frob0: Option<usize>,
    dim_b3: Option<usize>,
    omega2_raw_nnz: Option<usize>,
    is_primary_orbit_rep: bool,
    is_desup_new_ord: bool,
}

impl SweepResult {
    fn to_json_line(&self) -> String {
        format!(
            "{{\"id\":{},\"d\":{},\"w2_jacobi_liftable\":{},\"h3_bockstein_rank\":{},\"is_restricted_p2\":{},\"elapsed_ms\":{},\"lift_regime\":{},\"tensor_source\":{},\"nnz_brackets\":{},\"dim_inn\":{},\"frob0\":{},\"dim_b3\":{},\"omega2_raw_nnz\":{},\"is_primary_orbit_rep\":{},\"is_desup_new_ord\":{}}}",
            json_escape_ascii(&self.id),
            self.d,
            fmt_opt_bool(self.w2_jacobi_liftable),
            fmt_opt_u8(self.h3_bockstein_rank),
            fmt_opt_bool(self.is_restricted_p2),
            self.elapsed_ms,
            json_escape_ascii(self.lift_regime.as_str()),
            json_escape_ascii(&self.tensor_source),
            self.nnz_brackets,
            fmt_opt_usize(self.dim_inn),
            fmt_opt_usize(self.frob0),
            fmt_opt_usize(self.dim_b3),
            fmt_opt_usize(self.omega2_raw_nnz),
            if self.is_primary_orbit_rep { "true" } else { "false" },
            if self.is_desup_new_ord { "true" } else { "false" },
        )
    }

    fn from_json_obj(obj: &BTreeMap<String, JVal>) -> Option<Self> {
        let id = obj.get("id")?.as_str()?.to_string();
        let d = obj.get("d")?.as_usize()?;
        let lift_regime = LiftRegime::from_str(obj.get("lift_regime")?.as_str()?)?;
        let w2_jacobi_liftable = match obj.get("w2_jacobi_liftable") {
            Some(JVal::Bool(b)) => Some(*b),
            Some(JVal::Null) | None => None,
            _ => return None,
        };
        let h3_bockstein_rank = match obj.get("h3_bockstein_rank") {
            Some(v @ JVal::Num(_)) => u8::try_from(v.as_usize()?).ok(),
            Some(JVal::Null) | None => None,
            _ => return None,
        };
        let is_restricted_p2 = match obj.get("is_restricted_p2") {
            Some(JVal::Bool(b)) => Some(*b),
            Some(JVal::Null) | None => None,
            _ => return None,
        };
        let elapsed_ms = obj.get("elapsed_ms").and_then(|v| v.as_usize()).unwrap_or(0) as u64;
        let tensor_source = obj
            .get("tensor_source")
            .and_then(|v| v.as_str())
            .unwrap_or("unknown")
            .to_string();
        let nnz_brackets = obj.get("nnz_brackets").and_then(|v| v.as_usize()).unwrap_or(0);
        let dim_inn = obj.get("dim_inn").and_then(|v| v.as_usize());
        let frob0 = obj.get("frob0").and_then(|v| v.as_usize());
        let dim_b3 = obj.get("dim_b3").and_then(|v| v.as_usize());
        let omega2_raw_nnz = obj.get("omega2_raw_nnz").and_then(|v| v.as_usize());
        let is_primary_orbit_rep = matches!(obj.get("is_primary_orbit_rep"), Some(JVal::Bool(true)));
        let is_desup_new_ord = matches!(obj.get("is_desup_new_ord"), Some(JVal::Bool(true)));
        Some(Self {
            id,
            d,
            w2_jacobi_liftable,
            h3_bockstein_rank,
            is_restricted_p2,
            elapsed_ms,
            lift_regime,
            tensor_source,
            nnz_brackets,
            dim_inn,
            frob0,
            dim_b3,
            omega2_raw_nnz,
            is_primary_orbit_rep,
            is_desup_new_ord,
        })
    }
}

// ============================================================================
// 3. Safe 7-Byte Header Binary Tensor Decoder
// ============================================================================

/// Safely decode a packed tensor payload (respecting the 7-byte header:
/// `dimension: u16 LE`, `is_superalgebra: u8`, `count: u32 LE`).
/// Returns `Ok(Some((dim, triples)))` for a valid non-empty ordinary Lie algebra
/// tensor, or `Ok(None)` if empty/missing/truncated/corrupt header so the caller
/// never panics with `UnexpectedEof`.
fn safe_decode_packed_ordinary_triples(
    encoding: TensorEncoding,
    slice: &[u8],
) -> Option<(usize, Vec<(u16, u16, u16)>)> {
    if encoding == TensorEncoding::ProceduralOnly || slice.len() < 7 {
        return None;
    }
    let hdr_dim = u16::from_le_bytes([slice[0], slice[1]]) as usize;
    let hdr_super = slice[2] != 0;
    let hdr_count = u32::from_le_bytes([slice[3], slice[4], slice[5], slice[6]]) as usize;
    if hdr_dim == 0 || hdr_super {
        return None;
    }

    match encoding {
        TensorEncoding::DenseBitPackedU32 => {
            let expected_pairs = hdr_dim * hdr_dim.saturating_sub(1) / 2;
            let expected_len = 7usize.checked_add(hdr_count.checked_mul(4)?)?;
            if slice.len() < expected_len || hdr_count != expected_pairs {
                return None;
            }
        }
        TensorEncoding::SparseTriplesU16 => {
            let expected_len = 7usize.checked_add(hdr_count.checked_mul(6)?)?;
            if slice.len() < expected_len || hdr_count == 0 {
                return None;
            }
        }
        TensorEncoding::ProceduralOnly => return None,
    }

    let decoded = decode_tensor_payload(encoding, slice).ok()?;
    match decoded {
        DecodedTensor::ProceduralOnly => None,
        DecodedTensor::DenseBitPackedU32 {
            dimension,
            is_superalgebra,
            pair_masks,
            ..
        } => {
            if is_superalgebra || dimension == 0 {
                return None;
            }
            let d = dimension as usize;
            let mut triples = Vec::new();
            let mut idx = 0usize;
            for a in 0..d {
                for b in (a + 1)..d {
                    let mut mask = *pair_masks.get(idx)?;
                    idx += 1;
                    while mask != 0 {
                        let k = mask.trailing_zeros() as u16;
                        mask &= mask - 1;
                        triples.push((a as u16, b as u16, k));
                    }
                }
            }
            if triples.is_empty() {
                None
            } else {
                Some((d, triples))
            }
        }
        DecodedTensor::SparseTriplesU16 {
            dimension,
            is_superalgebra,
            triples,
        } => {
            if is_superalgebra || dimension == 0 || triples.is_empty() {
                return None;
            }
            Some((dimension as usize, triples))
        }
    }
}

// ============================================================================
// 4. Exact F_2 Lie Axiom Gate, Restricted [2]-Gate, & Mod-4 Lift Solver
// ============================================================================

#[derive(Debug, Clone)]
struct EvalOutput {
    w2_jacobi_liftable: Option<bool>,
    h3_bockstein_rank: Option<u8>,
    is_restricted_p2: Option<bool>,
    lift_regime: LiftRegime,
    dim_inn: Option<usize>,
    frob0: Option<usize>,
    dim_b3: Option<usize>,
    omega2_raw_nnz: Option<usize>,
    elapsed_ms: u64,
}

fn xor_dedup_sorted_u32(v: &mut Vec<u32>) {
    v.sort_unstable();
    let mut wr = 0usize;
    let mut idx = 0usize;
    while idx < v.len() {
        let mut nxt = idx + 1;
        while nxt < v.len() && v[nxt] == v[idx] {
            nxt += 1;
        }
        if ((nxt - idx) & 1) == 1 {
            v[wr] = v[idx];
            wr += 1;
        }
        idx = nxt;
    }
    v.truncate(wr);
}

fn xor_dedup_sorted_u16(v: &mut Vec<u16>) {
    v.sort_unstable();
    let mut wr = 0usize;
    let mut idx = 0usize;
    while idx < v.len() {
        let mut nxt = idx + 1;
        while nxt < v.len() && v[nxt] == v[idx] {
            nxt += 1;
        }
        if ((nxt - idx) & 1) == 1 {
            v[wr] = v[idx];
            wr += 1;
        }
        idx = nxt;
    }
    v.truncate(wr);
}

/// Build validated symmetric F_2 bracket adjacency lists `br[a][b] = sorted Vec<u16>`.
/// Supports both upper-triangular (`i < j` only) and full-tensor (`i != j`) inputs:
///   - Any out-of-range index >= d -> Err (CORRUPTED_JACOBI)
///   - Any nonzero diagonal `[e_i, e_i]` -> Err (CORRUPTED_JACOBI)
///   - If any triple has `i > j`, full symmetry `br[i][j] == br[j][i]` is checked!
fn build_and_validate_brackets(
    d: usize,
    triples: &[(u16, u16, u16)],
) -> Result<Vec<Vec<Vec<u16>>>, ()> {
    let mut has_lower = false;
    let mut diag: Vec<Vec<u16>> = vec![Vec::new(); d];
    let mut raw: Vec<Vec<Vec<u16>>> = vec![vec![Vec::new(); d]; d];

    for &(iu, ju, ku) in triples {
        let (i, j, k) = (iu as usize, ju as usize, ku as usize);
        if i >= d || j >= d || k >= d {
            return Err(());
        }
        if i == j {
            diag[i].push(ku);
        } else {
            if i > j {
                has_lower = true;
            }
            raw[i][j].push(ku);
        }
    }

    for i in 0..d {
        xor_dedup_sorted_u16(&mut diag[i]);
        if !diag[i].is_empty() {
            return Err(());
        }
    }

    for i in 0..d {
        for j in 0..d {
            if !raw[i][j].is_empty() {
                xor_dedup_sorted_u16(&mut raw[i][j]);
            }
        }
    }

    if has_lower {
        // Full-tensor representation: verify strict symmetry c_{ij}^k == c_{ji}^k
        for i in 0..d {
            for j in (i + 1)..d {
                if raw[i][j] != raw[j][i] {
                    return Err(());
                }
            }
        }
    } else {
        // Upper-triangular representation: mirror i < j to j > i
        for i in 0..d {
            for j in (i + 1)..d {
                let v = raw[i][j].clone();
                raw[j][i] = v;
            }
        }
    }

    Ok(raw)
}

/// Evaluate Jacobson [2]-restrictedness: `(ad e_i)^2 in Inn(L)` for all `0 <= i < d`.
/// Works for any dimension `d` using packed `u64` bitvectors over `d^2` coordinates.
fn check_restricted_p2(d: usize, br: &[Vec<Vec<u16>>]) -> (bool, usize, usize) {
    let total_bits = d * d;
    let words = (total_bits + 63) / 64;

    // Build F_2 echelon basis of Inn(L) = span { ad(e_i) : 0 <= i < d }
    let mut inn_pivots: Vec<Option<Vec<u64>>> = vec![None; total_bits];
    let mut dim_inn = 0usize;

    for i in 0..d {
        let mut vec = vec![0u64; words];
        for j in 0..d {
            for &l in &br[i][j] {
                let bit = j * d + (l as usize);
                vec[bit >> 6] ^= 1u64 << (bit & 63);
            }
        }
        // Reduce against existing Inn pivots
        let mut lead = None;
        'scan_inn: for w in 0..words {
            while vec[w] != 0 {
                let bit = (w << 6) + (vec[w].trailing_zeros() as usize);
                if let Some(ref piv) = inn_pivots[bit] {
                    for ww in w..words {
                        vec[ww] ^= piv[ww];
                    }
                } else {
                    lead = Some(bit);
                    break 'scan_inn;
                }
            }
        }
        if let Some(lp) = lead {
            inn_pivots[lp] = Some(vec);
            dim_inn += 1;
        }
    }

    // Check (ad e_i)^2 modulo Inn(L), also tracking frob0 = dim(Inn + span{(ad e_i)^2}) - dim(Inn)
    let mut ext_pivots: Vec<Option<Vec<u64>>> = vec![None; total_bits];
    let mut frob0 = 0usize;
    let mut is_restricted = true;

    for i in 0..d {
        let mut vec = vec![0u64; words];
        for j in 0..d {
            for &m in &br[i][j] {
                for &l in &br[i][m as usize] {
                    let bit = j * d + (l as usize);
                    vec[bit >> 6] ^= 1u64 << (bit & 63);
                }
            }
        }
        // Reduce against Inn(L) first
        let mut outside_inn = false;
        let mut lead = None;
        'scan_sq: for w in 0..words {
            while vec[w] != 0 {
                let bit = (w << 6) + (vec[w].trailing_zeros() as usize);
                if let Some(ref piv) = inn_pivots[bit] {
                    for ww in w..words {
                        vec[ww] ^= piv[ww];
                    }
                } else {
                    outside_inn = true;
                    if let Some(ref epiv) = ext_pivots[bit] {
                        for ww in w..words {
                            vec[ww] ^= epiv[ww];
                        }
                    } else {
                        lead = Some(bit);
                        break 'scan_sq;
                    }
                }
            }
        }
        if outside_inn {
            is_restricted = false;
        }
        if let Some(lp) = lead {
            ext_pivots[lp] = Some(vec);
            frob0 += 1;
        }
    }

    (is_restricted, dim_inn, frob0)
}

/// Core exact evaluator for an ordinary F_2 Lie algebra with dimension `d` and triples.
/// Enforces per-algebra `timeout` cleanly inside every O(d^3) / elimination loop.
fn evaluate_algebra(d: usize, triples: &[(u16, u16, u16)], timeout: Duration) -> EvalOutput {
    let t0 = Instant::now();
    let timed_out = |t0: Instant| -> EvalOutput {
        EvalOutput {
            w2_jacobi_liftable: None,
            h3_bockstein_rank: None,
            is_restricted_p2: None,
            lift_regime: LiftRegime::TimeoutExceeded,
            dim_inn: None,
            frob0: None,
            dim_b3: None,
            omega2_raw_nnz: None,
            elapsed_ms: t0.elapsed().as_millis() as u64,
        }
    };
    let corrupted = |t0: Instant| -> EvalOutput {
        EvalOutput {
            w2_jacobi_liftable: None,
            h3_bockstein_rank: None,
            is_restricted_p2: None,
            lift_regime: LiftRegime::CorruptedJacobi,
            dim_inn: None,
            frob0: None,
            dim_b3: None,
            omega2_raw_nnz: None,
            elapsed_ms: t0.elapsed().as_millis() as u64,
        }
    };

    if timeout.is_zero() {
        return timed_out(t0);
    }

    let Ok(br) = build_and_validate_brackets(d, triples) else {
        return corrupted(t0);
    };

    // Handle trivial low dimensions d < 3 cleanly (zero ordered triples -> Jacobi and Omega_2 vanish)
    if d < 3 {
        let (is_restricted_p2, dim_inn, frob0) = check_restricted_p2(d, &br);
        let lift_regime = if is_restricted_p2 {
            LiftRegime::ChevalleyLiftable
        } else {
            LiftRegime::NonRestrictedLiftable
        };
        return EvalOutput {
            w2_jacobi_liftable: Some(true),
            h3_bockstein_rank: Some(0),
            is_restricted_p2: Some(is_restricted_p2),
            lift_regime,
            dim_inn: Some(dim_inn),
            frob0: Some(frob0),
            dim_b3: Some(0),
            omega2_raw_nnz: Some(0),
            elapsed_ms: t0.elapsed().as_millis() as u64,
        };
    }

    // Enumerate ordered pairs (0 <= p < q < d) and ordered triples (0 <= i < j < k < d)
    let num_pairs = d * (d - 1) / 2;
    let num_tri = d * (d - 1) * (d - 2) / 6;

    let mut pairs: Vec<(u16, u16)> = Vec::with_capacity(num_pairs);
    let mut pair_id = vec![u32::MAX; d * d];
    for i in 0..d {
        for j in (i + 1)..d {
            let pid = pairs.len() as u32;
            pairs.push((i as u16, j as u16));
            pair_id[i * d + j] = pid;
            pair_id[j * d + i] = pid;
        }
    }

    let mut triples_ord: Vec<(u16, u16, u16)> = Vec::with_capacity(num_tri);
    let mut tri_id = vec![u32::MAX; d * d * d];
    for i in 0..d {
        for j in (i + 1)..d {
            for k in (j + 1)..d {
                let tid = triples_ord.len() as u32;
                triples_ord.push((i as u16, j as u16, k as u16));
                tri_id[(i * d + j) * d + k] = tid;
            }
        }
    }

    // ------------------------------------------------------------------------
    // Step 1: Joint F_2 Jacobi Verification + Signed Mod-4 Carry Cocycle Omega_2
    // ------------------------------------------------------------------------
    // For each ordered triple (i < j < k), compute:
    //   J_s(e_i, e_j, e_k) = [[e_i, e_j]_s, e_k]_s + [[e_j, e_k]_s, e_i]_s + [[e_k, e_i]_s, e_j]_s (mod 4)
    // where s_{ab}^c = +1 if a < b, 3 (-1 mod 4) if a > b, 0 if a == b or c_{ab}^c == 0.
    // Notice:
    //   - J_s mod 2 == F_2 Jacobiator! If (acc[l] & 1) != 0 -> F_2 Jacobi FAILS (CORRUPTED_JACOBI)!
    //   - Otherwise (acc[l] & 3) == 2 <-> Omega_2(s)_{ijk}^l = 1 in F_2!
    let mut omega2: Vec<u32> = Vec::new();
    let mut acc = vec![0u8; d];
    for (tid, &(iu, ju, ku)) in triples_ord.iter().enumerate() {
        if (tid & 255) == 0 && t0.elapsed() >= timeout {
            return timed_out(t0);
        }
        acc.fill(0u8);
        let i = iu as usize;
        let j = ju as usize;
        let k = ku as usize;

        // Term 1: [[e_i, e_j]_s, e_k]_s  (i < j => sign1 = +1)
        for &m_u in &br[i][j] {
            let m = m_u as usize;
            if m != k {
                let s2 = if m < k { 1u8 } else { 3u8 };
                for &l_u in &br[m][k] {
                    acc[l_u as usize] = acc[l_u as usize].wrapping_add(s2) & 3;
                }
            }
        }
        // Term 2: [[e_j, e_k]_s, e_i]_s  (j < k => sign1 = +1)
        for &m_u in &br[j][k] {
            let m = m_u as usize;
            if m != i {
                let s2 = if m < i { 1u8 } else { 3u8 };
                for &l_u in &br[m][i] {
                    acc[l_u as usize] = acc[l_u as usize].wrapping_add(s2) & 3;
                }
            }
        }
        // Term 3: [[e_k, e_i]_s, e_j]_s  (k > i => sign1 = 3 = -1 mod 4)
        for &m_u in &br[k][i] {
            let m = m_u as usize;
            if m != j {
                let s2 = if m < j { 3u8 } else { 1u8 }; // 3 * 1 = 3, 3 * 3 = 1 (mod 4)
                for &l_u in &br[m][j] {
                    acc[l_u as usize] = acc[l_u as usize].wrapping_add(s2) & 3;
                }
            }
        }

        for l in 0..d {
            let v = acc[l] & 3;
            if (v & 1) != 0 {
                return corrupted(t0);
            }
            if v == 2 {
                omega2.push((tid * d + l) as u32);
            }
        }
    }
    let omega2_raw_nnz = omega2.len();

    if t0.elapsed() >= timeout {
        return timed_out(t0);
    }

    // ------------------------------------------------------------------------
    // Step 2: Jacobson [2]-Restrictedness Gate (`(ad e_i)^2 in Inn(L)`)
    // ------------------------------------------------------------------------
    let (is_restricted_p2, dim_inn, frob0) = check_restricted_p2(d, &br);

    if t0.elapsed() >= timeout {
        return timed_out(t0);
    }

    // ------------------------------------------------------------------------
    // Step 3: Sparse Column-Space Generation & F_2 Gaussian Elimination for A*x = b
    // ------------------------------------------------------------------------
    // Precompute bracket_hits_pid[pid]: triples where x([e_a, e_b], e_c) hits pair pid
    let mut bracket_hits_pid: Vec<Vec<u32>> = vec![Vec::new(); num_pairs];
    for (tid, &(iu, ju, ku)) in triples_ord.iter().enumerate() {
        let tid32 = tid as u32;
        let i = iu as usize;
        let j = ju as usize;
        let k = ku as usize;
        for &m_u in &br[i][j] {
            let m = m_u as usize;
            if m != k {
                let pid = pair_id[m * d + k] as usize;
                bracket_hits_pid[pid].push(tid32);
            }
        }
        for &m_u in &br[j][k] {
            let m = m_u as usize;
            if m != i {
                let pid = pair_id[m * d + i] as usize;
                bracket_hits_pid[pid].push(tid32);
            }
        }
        for &m_u in &br[k][i] {
            let m = m_u as usize;
            if m != j {
                let pid = pair_id[m * d + j] as usize;
                bracket_hits_pid[pid].push(tid32);
            }
        }
    }
    for v in &mut bracket_hits_pid {
        xor_dedup_sorted_u32(v);
    }

    let build_d2 = |pid: usize, m: usize, row: &mut Vec<u32>| {
        row.clear();
        let (pu, qu) = pairs[pid];
        let p = pu as usize;
        let q = qu as usize;
        for r in 0..d {
            if r == p || r == q {
                continue;
            }
            let mr = &br[m][r];
            if mr.is_empty() {
                continue;
            }
            let mut a = p;
            let mut b = q;
            let mut c = r;
            if a > b { std::mem::swap(&mut a, &mut b); }
            if b > c { std::mem::swap(&mut b, &mut c); }
            if a > b { std::mem::swap(&mut a, &mut b); }
            let tid = tri_id[(a * d + b) * d + c] as usize;
            for &oc in mr {
                row.push((tid * d + (oc as usize)) as u32);
            }
        }
        for &tid in &bracket_hits_pid[pid] {
            row.push(tid * (d as u32) + (m as u32));
        }
        xor_dedup_sorted_u32(row);
    };

    let raw_c3_bits = num_tri * d;
    let dim_c2 = num_pairs * d;

    // Pass 1: Active-column frequency census & minimum-degree column ordering
    let mut col_freq = vec![0u32; raw_c3_bits];
    let mut order: Vec<(u32, u32, u16)> = Vec::with_capacity(dim_c2);
    let mut tmp_row: Vec<u32> = Vec::with_capacity(256);

    for pid in 0..num_pairs {
        if (pid & 63) == 0 && t0.elapsed() >= timeout {
            return timed_out(t0);
        }
        for m in 0..d {
            build_d2(pid, m, &mut tmp_row);
            for &col in &tmp_row {
                col_freq[col as usize] += 1;
            }
            if !tmp_row.is_empty() {
                order.push((tmp_row.len() as u32, pid as u32, m as u16));
            }
        }
    }
    order.sort_unstable();

    // Map active coordinates sorted by ascending column frequency (minimum fill-in)
    let mut active_list: Vec<(u32, u32)> = Vec::new();
    for (raw, &freq) in col_freq.iter().enumerate() {
        if freq > 0 {
            active_list.push((freq, raw as u32));
        }
    }
    drop(col_freq);
    active_list.sort_unstable();

    let c3_active_cols = active_list.len();
    let mut col_map = vec![u32::MAX; raw_c3_bits];
    for (cid, &(_freq, raw)) in active_list.iter().enumerate() {
        col_map[raw as usize] = cid as u32;
    }
    drop(active_list);

    if t0.elapsed() >= timeout {
        return timed_out(t0);
    }

    // Pass 2: Sparse bitset/CSR F_2 Gaussian elimination over active coordinates
    let act_words = (c3_active_cols + 63) / 64;
    let mut work = vec![0u64; act_words.max(1)];
    let mut pivots: Vec<Box<[u32]>> = (0..c3_active_cols)
        .map(|_| Vec::new().into_boxed_slice())
        .collect();
    let mut b3_dim = 0usize;

    for (step, &(_nnz, pid_u32, m_u16)) in order.iter().enumerate() {
        if (step & 63) == 0 && t0.elapsed() >= timeout {
            return timed_out(t0);
        }
        build_d2(pid_u32 as usize, m_u16 as usize, &mut tmp_row);
        if tmp_row.is_empty() {
            continue;
        }
        let mut min_w = work.len();
        let mut max_w = 0usize;
        for &raw_c in &tmp_row {
            let c = col_map[raw_c as usize] as usize;
            let w = c >> 6;
            if w < min_w { min_w = w; }
            if w > max_w { max_w = w; }
            work[w] ^= 1u64 << (c & 63);
        }

        let mut cur_w = min_w;
        while cur_w <= max_w {
            let val = work[cur_w];
            if val == 0 {
                cur_w += 1;
                continue;
            }
            let lead = (cur_w << 6) + (val.trailing_zeros() as usize);
            if pivots[lead].is_empty() {
                let mut ext = Vec::new();
                for (offset, slot) in work[cur_w..=max_w].iter_mut().enumerate() {
                    let w = cur_w + offset;
                    let mut bits = *slot;
                    *slot = 0u64;
                    while bits != 0 {
                        ext.push(((w << 6) + (bits.trailing_zeros() as usize)) as u32);
                        bits &= bits - 1;
                    }
                }
                pivots[lead] = ext.into_boxed_slice();
                b3_dim += 1;
                break;
            }
            for &pc in pivots[lead].iter() {
                let pw = (pc as usize) >> 6;
                if pw > max_w { max_w = pw; }
                work[pw] ^= 1u64 << (pc & 63);
            }
        }
    }

    if t0.elapsed() >= timeout {
        return timed_out(t0);
    }

    // Pass 3: Reduce b = Omega_2(s) against the B^3 pivot basis
    let mut obstructed = false;
    if !omega2.is_empty() {
        for &raw_c in &omega2 {
            if col_map[raw_c as usize] == u32::MAX {
                obstructed = true;
                break;
            }
        }
        if !obstructed {
            let mut min_w = work.len();
            let mut max_w = 0usize;
            for &raw_c in &omega2 {
                let c = col_map[raw_c as usize] as usize;
                let w = c >> 6;
                if w < min_w { min_w = w; }
                if w > max_w { max_w = w; }
                work[w] ^= 1u64 << (c & 63);
            }
            let mut cur_w = min_w;
            let mut red_steps = 0usize;
            while cur_w <= max_w {
                if (red_steps & 63) == 0 && t0.elapsed() >= timeout {
                    return timed_out(t0);
                }
                red_steps += 1;
                let val = work[cur_w];
                if val == 0 {
                    cur_w += 1;
                    continue;
                }
                let lead = (cur_w << 6) + (val.trailing_zeros() as usize);
                if pivots[lead].is_empty() {
                    obstructed = true;
                    break;
                }
                for &pc in pivots[lead].iter() {
                    let pw = (pc as usize) >> 6;
                    if pw > max_w { max_w = pw; }
                    work[pw] ^= 1u64 << (pc & 63);
                }
            }
            // Clean remaining work words
            let wlen = work.len();
            if cur_w <= max_w && cur_w < wlen {
                let hi = max_w.min(wlen - 1);
                for slot in &mut work[cur_w..=hi] {
                    *slot = 0u64;
                }
            }
        }
    }

    let w2_jacobi_liftable = !obstructed;
    let h3_bockstein_rank = if obstructed { 1u8 } else { 0u8 };
    let lift_regime = if obstructed {
        LiftRegime::ObstructedW2Jacobi
    } else if is_restricted_p2 {
        LiftRegime::ChevalleyLiftable
    } else {
        LiftRegime::NonRestrictedLiftable
    };

    EvalOutput {
        w2_jacobi_liftable: Some(w2_jacobi_liftable),
        h3_bockstein_rank: Some(h3_bockstein_rank),
        is_restricted_p2: Some(is_restricted_p2),
        lift_regime,
        dim_inn: Some(dim_inn),
        frob0: Some(frob0),
        dim_b3: Some(b3_dim),
        omega2_raw_nnz: Some(omega2_raw_nnz),
        elapsed_ms: t0.elapsed().as_millis() as u64,
    }
}

// ============================================================================
// 5. Built-in Self-Test Suite (LA2_001..004, W(1;3)', 7-Byte Header, Guardrails)
// ============================================================================

struct UnitTestCaseReport {
    name: String,
    passed: bool,
    detail: String,
}

fn build_w1_3_prime_triples() -> (usize, Vec<(u16, u16, u16)>) {
    // W(1;3)' of dimension d = 7: basis e_k = x^{(k+1)} d/dx (k = 0..6),
    // [e_i, e_j] = (C(i+j+1, i+1) + C(i+j+1, j+1)) e_{i+j} mod 2
    // Wait: exact Zassenhaus W(1;3)' has basis x^{(a)} d/dx for a=0..6 (dim 7):
    // [x^{(a)} d, x^{(b)} d] = (C(a+b-1, a) + C(a+b-1, b)) x^{(a+b-1)} d (mod 2)
    let d = 7usize;
    let binom_odd = |n: usize, k: usize| -> bool {
        char2_kernel::hasse_schmidt::lucas_binom_mod2_u64(n as u64, k as u64) != 0
    };
    let mut triples = Vec::new();
    for a in 0..d {
        for b in (a + 1)..d {
            if a + b == 0 {
                continue;
            }
            let c = a + b - 1;
            if c < d {
                let coeff = (binom_odd(c, a) as u8) ^ (binom_odd(c, b) as u8);
                if coeff == 1 {
                    triples.push((a as u16, b as u16, c as u16));
                }
            }
        }
    }
    (d, triples)
}

fn run_builtin_unit_tests() -> Vec<UnitTestCaseReport> {
    let mut reports = Vec::new();
    let timeout = Duration::from_secs(10);

    // 1. LA2_001_Simple_Kaplansky3: [e0,e1]=e2, [e1,e2]=e0, [e2,e0]=e1
    {
        let triples = vec![(0u16, 1u16, 2u16), (1, 2, 0), (0, 2, 1)];
        let res = evaluate_algebra(3, &triples, timeout);
        let ok = res.w2_jacobi_liftable == Some(true)
            && res.h3_bockstein_rank == Some(0)
            && res.is_restricted_p2 == Some(false)
            && res.lift_regime == LiftRegime::NonRestrictedLiftable
            && res.dim_b3 == Some(3)
            && res.dim_inn == Some(3)
            && res.frob0 == Some(2);
        reports.push(UnitTestCaseReport {
            name: "LA2_001_Simple_Kaplansky3".to_string(),
            passed: ok,
            detail: format!(
                "lift={:?} h3={:?} restr={:?} regime={} dim_b3={:?} dim_inn={:?} frob0={:?}",
                res.w2_jacobi_liftable,
                res.h3_bockstein_rank,
                res.is_restricted_p2,
                res.lift_regime.as_str(),
                res.dim_b3,
                res.dim_inn,
                res.frob0
            ),
        });
    }

    // 2. LA2_002_Classical_sl2_F2: [e1,e2]=e0 (e0 central)
    {
        let triples = vec![(1u16, 2u16, 0u16)];
        let res = evaluate_algebra(3, &triples, timeout);
        let ok = res.w2_jacobi_liftable == Some(true)
            && res.h3_bockstein_rank == Some(0)
            && res.is_restricted_p2 == Some(true)
            && res.lift_regime == LiftRegime::ChevalleyLiftable
            && res.dim_b3 == Some(1)
            && res.dim_inn == Some(2)
            && res.frob0 == Some(0);
        reports.push(UnitTestCaseReport {
            name: "LA2_002_Classical_sl2_F2".to_string(),
            passed: ok,
            detail: format!(
                "lift={:?} h3={:?} restr={:?} regime={} dim_b3={:?} dim_inn={:?} frob0={:?}",
                res.w2_jacobi_liftable,
                res.h3_bockstein_rank,
                res.is_restricted_p2,
                res.lift_regime.as_str(),
                res.dim_b3,
                res.dim_inn,
                res.frob0
            ),
        });
    }

    // 3. LA2_003_Jordan_Borel3_F2: [e0,e1]=e2, [e0,e2]=e1+e2
    {
        let triples = vec![(0u16, 1u16, 2u16), (0, 2, 1), (0, 2, 2)];
        let res = evaluate_algebra(3, &triples, timeout);
        let ok = res.w2_jacobi_liftable == Some(true)
            && res.h3_bockstein_rank == Some(0)
            && res.is_restricted_p2 == Some(false)
            && res.lift_regime == LiftRegime::NonRestrictedLiftable
            && res.dim_b3 == Some(3)
            && res.dim_inn == Some(3)
            && res.frob0 == Some(1);
        reports.push(UnitTestCaseReport {
            name: "LA2_003_Jordan_Borel3_F2".to_string(),
            passed: ok,
            detail: format!(
                "lift={:?} h3={:?} restr={:?} regime={} dim_b3={:?} dim_inn={:?} frob0={:?}",
                res.w2_jacobi_liftable,
                res.h3_bockstein_rank,
                res.is_restricted_p2,
                res.lift_regime.as_str(),
                res.dim_b3,
                res.dim_inn,
                res.frob0
            ),
        });
    }

    // 4. LA2_004_CORRUPTED_JACOBI: [e0,e1]=e2, [e0,e2]=e0 (breaks Jacobi)
    {
        let triples = vec![(0u16, 1u16, 2u16), (0, 2, 0)];
        let res = evaluate_algebra(3, &triples, timeout);
        let ok = res.w2_jacobi_liftable.is_none()
            && res.h3_bockstein_rank.is_none()
            && res.is_restricted_p2.is_none()
            && res.lift_regime == LiftRegime::CorruptedJacobi;
        reports.push(UnitTestCaseReport {
            name: "LA2_004_CORRUPTED_JACOBI".to_string(),
            passed: ok,
            detail: format!("regime={}", res.lift_regime.as_str()),
        });
    }

    // 5. W(1;3)' (d=7): obstructed mod-4 lift (H^3 Bockstein rank = 1, dim B^3 = 101)
    {
        let (d, triples) = build_w1_3_prime_triples();
        let res = evaluate_algebra(d, &triples, timeout);
        let ok = res.w2_jacobi_liftable == Some(false)
            && res.h3_bockstein_rank == Some(1)
            && res.is_restricted_p2 == Some(false)
            && res.lift_regime == LiftRegime::ObstructedW2Jacobi
            && res.dim_b3 == Some(101);
        reports.push(UnitTestCaseReport {
            name: "Cartan_W1_3_prime_d7".to_string(),
            passed: ok,
            detail: format!(
                "lift={:?} h3={:?} restr={:?} regime={} dim_b3={:?} omega2_nnz={:?}",
                res.w2_jacobi_liftable,
                res.h3_bockstein_rank,
                res.is_restricted_p2,
                res.lift_regime.as_str(),
                res.dim_b3,
                res.omega2_raw_nnz
            ),
        });
    }

    // 6. 7-byte header SparseTriplesU16 round-trip & truncated payload guard
    {
        let mut buf = Vec::new();
        buf.extend_from_slice(&3u16.to_le_bytes()); // dim = 3
        buf.push(0u8); // is_superalgebra = false
        buf.extend_from_slice(&3u32.to_le_bytes()); // count = 3
        for &(i, j, k) in &[(0u16, 1u16, 2u16), (0, 2, 1), (1, 2, 0)] {
            buf.extend_from_slice(&i.to_le_bytes());
            buf.extend_from_slice(&j.to_le_bytes());
            buf.extend_from_slice(&k.to_le_bytes());
        }
        let decoded_ok = safe_decode_packed_ordinary_triples(TensorEncoding::SparseTriplesU16, &buf);
        let truncated_none =
            safe_decode_packed_ordinary_triples(TensorEncoding::SparseTriplesU16, &buf[..10]);
        let empty_none =
            safe_decode_packed_ordinary_triples(TensorEncoding::SparseTriplesU16, &[]);
        let ok = matches!(decoded_ok, Some((3, ref t)) if t.len() == 3)
            && truncated_none.is_none()
            && empty_none.is_none();
        reports.push(UnitTestCaseReport {
            name: "SparseTriplesU16_7ByteHeader_And_MissingTensorGuard".to_string(),
            passed: ok,
            detail: format!(
                "valid_len={} truncated_none={} empty_none={}",
                decoded_ok.as_ref().map(|(_, t)| t.len()).unwrap_or(0),
                truncated_none.is_none(),
                empty_none.is_none()
            ),
        });
    }

    // 7. Per-algebra timeout guardrail (0 ms budget -> TIMEOUT_EXCEEDED)
    {
        let (d, triples) = build_w1_3_prime_triples();
        let res = evaluate_algebra(d, &triples, Duration::from_secs(0));
        let ok = res.lift_regime == LiftRegime::TimeoutExceeded
            && res.w2_jacobi_liftable.is_none()
            && res.h3_bockstein_rank.is_none();
        reports.push(UnitTestCaseReport {
            name: "TimeoutGuard_ZeroBudget".to_string(),
            passed: ok,
            detail: format!("regime={}", res.lift_regime.as_str()),
        });
    }

    reports
}

// ============================================================================
// 6. Target Record Loading & Catalog Sweep Orchestration
// ============================================================================

struct TargetRecord {
    id: String,
    d: usize,
    json_triples: Option<(String, Vec<(u16, u16, u16)>)>,
    is_primary_orbit_rep: bool,
    is_desup_new_ord: bool,
}

fn extract_json_triples(obj: &BTreeMap<String, JVal>) -> Option<(String, Vec<(u16, u16, u16)>)> {
    for field in &["brackets", "structure_constants"] {
        if let Some(arr) = obj.get(*field).and_then(|v| v.as_array()) {
            let mut triples = Vec::with_capacity(arr.len());
            for item in arr {
                if let Some(t) = item.as_array() {
                    if t.len() >= 3 {
                        if let (Some(i), Some(j), Some(k)) =
                            (t[0].as_usize(), t[1].as_usize(), t[2].as_usize())
                        {
                            if i <= u16::MAX as usize
                                && j <= u16::MAX as usize
                                && k <= u16::MAX as usize
                            {
                                triples.push((i as u16, j as u16, k as u16));
                            }
                        }
                    }
                }
            }
            if !triples.is_empty() {
                return Some((format!("json_{}", field), triples));
            }
        }
    }
    None
}

struct CliConfig {
    max_dim: usize,
    timeout_sec: u64,
    checkpoint_path: String,
    out_json_path: String,
    catalog_json_path: String,
    index_bin_path: String,
    tensors_dir: String,
    ledger_json_path: String,
    self_test_only: bool,
    no_resume: bool,
}

fn parse_cli() -> CliConfig {
    let mut cfg = CliConfig {
        max_dim: DEFAULT_MAX_DIM,
        timeout_sec: DEFAULT_TIMEOUT_SEC,
        checkpoint_path: "w2_lift_wave/results_03_checkpoint.jsonl".to_string(),
        out_json_path: "w2_lift_wave/results_03_lift_sweep.json".to_string(),
        catalog_json_path: "canonical_catalog/canonical_master_catalog.json".to_string(),
        index_bin_path: "assets/catalog_index.bin".to_string(),
        tensors_dir: "assets/tensors".to_string(),
        ledger_json_path: "discoveries/gl_global_canonical_orbit_ledger_2535.json".to_string(),
        self_test_only: false,
        no_resume: false,
    };

    let args: Vec<String> = env::args().collect();
    let mut idx = 1usize;
    while idx < args.len() {
        match args[idx].as_str() {
            "--max-dim" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.max_dim = v.parse::<usize>().expect("Invalid --max-dim");
                }
            }
            "--timeout-sec" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.timeout_sec = v.parse::<u64>().expect("Invalid --timeout-sec");
                }
            }
            "--checkpoint" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.checkpoint_path = v.clone();
                }
            }
            "--out-json" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.out_json_path = v.clone();
                }
            }
            "--catalog-json" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.catalog_json_path = v.clone();
                }
            }
            "--index-bin" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.index_bin_path = v.clone();
                }
            }
            "--tensors-dir" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.tensors_dir = v.clone();
                }
            }
            "--ledger-json" => {
                idx += 1;
                if let Some(v) = args.get(idx) {
                    cfg.ledger_json_path = v.clone();
                }
            }
            "--self-test" => {
                cfg.self_test_only = true;
            }
            "--no-resume" => {
                cfg.no_resume = true;
            }
            "--help" | "-h" => {
                println!(
                    "Usage: w2_lift_sweep [--max-dim 63] [--timeout-sec 30] [--checkpoint PATH] [--out-json PATH] [--self-test] [--no-resume]"
                );
                std::process::exit(0);
            }
            other => {
                eprintln!("Unknown argument: {}", other);
                std::process::exit(2);
            }
        }
        idx += 1;
    }
    cfg
}

fn main() {
    let cfg = parse_cli();

    // Always run unit tests first as a strict pre-flight validation gate
    let unit_reports = run_builtin_unit_tests();
    let mut all_unit_passed = true;
    println!("[UNIT TESTS] Running built-in validation suite:");
    for rep in &unit_reports {
        println!(
            "  [{}] {} :: {}",
            if rep.passed { "PASS" } else { "FAIL" },
            rep.name,
            rep.detail
        );
        if !rep.passed {
            all_unit_passed = false;
        }
    }
    if !all_unit_passed {
        eprintln!("[ERROR] Built-in unit tests failed. Aborting sweep.");
        std::process::exit(1);
    }
    if cfg.self_test_only {
        println!("[OK] All {} unit tests passed.", unit_reports.len());
        return;
    }

    let sweep_t0 = Instant::now();
    println!(
        "[SWEEP] Starting W_2(F_2) mod-4 liftability sweep (MAX_DIM={}, TIMEOUT_SEC={})",
        cfg.max_dim, cfg.timeout_sec
    );

    // 1. Load packed binary catalog index + stage shards
    let mut bin_index_map: HashMap<String, catalog_schema::AlgebraMeta> = HashMap::new();
    let mut bin_ordinary_list: Vec<(String, usize)> = Vec::new();
    if Path::new(&cfg.index_bin_path).exists() {
        let raw_idx = fs::read(&cfg.index_bin_path).expect("Failed to read catalog_index.bin");
        let idx = CatalogIndex::read_from_slice(&raw_idx)
            .expect("Failed to parse catalog_index.bin");
        println!(
            "[LOAD] Loaded {} records from {} (version={}, stages={})",
            idx.records.len(),
            cfg.index_bin_path,
            idx.version,
            idx.total_stages
        );
        for rec in idx.records {
            if !rec.is_superalgebra {
                bin_ordinary_list.push((rec.id.clone(), rec.dimension as usize));
            }
            bin_index_map.insert(rec.id.clone(), rec);
        }
    } else {
        println!(
            "[WARN] {} not found; relying solely on JSON catalog",
            cfg.index_bin_path
        );
    }

    let mut stage_packs: BTreeMap<u8, Vec<u8>> = BTreeMap::new();
    for s in 1..=99u8 {
        let p = format!("{}/stage_{:02}.bin", cfg.tensors_dir, s);
        if Path::new(&p).exists() {
            if let Ok(bytes) = fs::read(&p) {
                stage_packs.insert(s, bytes);
            }
        }
    }
    println!("[LOAD] Preloaded {} binary tensor stage shards", stage_packs.len());

    // 2. Load 1,501 PRIMARY_ORBIT_REP ledger IDs (read-only)
    let mut primary_orbit_ids: HashSet<String> = HashSet::new();
    if Path::new(&cfg.ledger_json_path).exists() {
        let raw_leg = fs::read_to_string(&cfg.ledger_json_path)
            .expect("Failed to read gl_global_canonical_orbit_ledger_2535.json");
        let leg_val = parse_json(&raw_leg).expect("Failed to parse orbit ledger JSON");
        if let Some(arr) = leg_val
            .as_object()
            .and_then(|o| o.get("records"))
            .and_then(|v| v.as_array())
        {
            for item in arr {
                if let Some(obj) = item.as_object() {
                    if obj.get("canonicalStatus").and_then(|v| v.as_str())
                        == Some("PRIMARY_ORBIT_REP")
                    {
                        if let Some(rid) = obj.get("id").and_then(|v| v.as_str()) {
                            primary_orbit_ids.insert(rid.to_string());
                        }
                    }
                }
            }
        }
        println!(
            "[LOAD] Loaded {} PRIMARY_ORBIT_REP IDs from {}",
            primary_orbit_ids.len(),
            cfg.ledger_json_path
        );
    }

    // 3. Load canonical_master_catalog.json (read-only) and build alias map for 1,501 audit
    let raw_cat = fs::read_to_string(&cfg.catalog_json_path)
        .expect("Failed to read canonical_master_catalog.json");
    let cat_val = parse_json(&raw_cat).expect("Failed to parse canonical_master_catalog.json");
    let cat_obj = cat_val.as_object().expect("Catalog root is not an object");

    let mut targets: Vec<TargetRecord> = Vec::new();
    let mut seen_ids: HashSet<String> = HashSet::new();
    let mut alias_to_canonical: HashMap<String, String> = HashMap::new();

    if let Some(real_arr) = cat_obj.get("records").and_then(|v| v.as_array()) {
        for item in real_arr {
            let Some(obj) = item.as_object() else { continue; };
            let Some(rid) = obj.get("id").and_then(|v| v.as_str()) else { continue; };
            let d = obj.get("d").and_then(|v| v.as_usize()).unwrap_or(0);
            if let Some(al) = obj.get("aliases").and_then(|v| v.as_array()) {
                for a in al {
                    if let Some(s) = a.as_str() {
                        alias_to_canonical.insert(s.to_string(), rid.to_string());
                    }
                }
            }
            for copy_key in &["proven_isomorphic_copies", "non_real_alias_copies"] {
                if let Some(copies) = obj.get(*copy_key).and_then(|v| v.as_array()) {
                    for c in copies {
                        if let Some(cid) = c.as_object().and_then(|co| co.get("id")).and_then(|v| v.as_str()) {
                            alias_to_canonical.insert(cid.to_string(), rid.to_string());
                        }
                    }
                }
            }
            if seen_ids.insert(rid.to_string()) {
                targets.push(TargetRecord {
                    id: rid.to_string(),
                    d,
                    json_triples: extract_json_triples(obj),
                    is_primary_orbit_rep: primary_orbit_ids.contains(rid),
                    is_desup_new_ord: rid.starts_with("DESUP_NEW_ORD_"),
                });
            }
        }
    }

    if let Some(proc_arr) = cat_obj
        .get("procedural_and_metadata_records")
        .and_then(|v| v.as_array())
    {
        for item in proc_arr {
            let Some(obj) = item.as_object() else { continue; };
            let Some(rid) = obj.get("id").and_then(|v| v.as_str()) else { continue; };
            let d = obj.get("d").and_then(|v| v.as_usize()).unwrap_or(0);
            if let Some(al) = obj.get("aliases").and_then(|v| v.as_array()) {
                for a in al {
                    if let Some(s) = a.as_str() {
                        alias_to_canonical.entry(s.to_string()).or_insert_with(|| rid.to_string());
                    }
                }
            }
            if seen_ids.insert(rid.to_string()) {
                targets.push(TargetRecord {
                    id: rid.to_string(),
                    d,
                    json_triples: extract_json_triples(obj),
                    is_primary_orbit_rep: primary_orbit_ids.contains(rid),
                    is_desup_new_ord: rid.starts_with("DESUP_NEW_ORD_"),
                });
            }
        }
    }

    // Include any disambiguated effective_id ordinary records present in assets/catalog_index.bin
    for (rid, d) in bin_ordinary_list {
        if seen_ids.insert(rid.clone()) {
            targets.push(TargetRecord {
                is_primary_orbit_rep: primary_orbit_ids.contains(&rid),
                is_desup_new_ord: rid.starts_with("DESUP_NEW_ORD_"),
                id: rid,
                d,
                json_triples: None,
            });
        }
    }

    // Sort target records by ascending dimension d (tie-broken by id)
    targets.sort_by(|a, b| a.d.cmp(&b.d).then_with(|| a.id.cmp(&b.id)));
    println!(
        "[TARGET] Prepared {} deduplicated ordinary catalog records sorted by ascending d",
        targets.len()
    );

    // 4. Load existing checkpoint for clean resumability
    let mut completed_map: HashMap<String, SweepResult> = HashMap::new();
    let ckpt_path = Path::new(&cfg.checkpoint_path);
    if !cfg.no_resume && ckpt_path.exists() {
        if let Ok(raw_ckpt) = fs::read_to_string(ckpt_path) {
            for line in raw_ckpt.lines() {
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                if let Ok(val) = parse_json(trimmed) {
                    if let Some(obj) = val.as_object() {
                        if let Some(sr) = SweepResult::from_json_obj(obj) {
                            completed_map.insert(sr.id.clone(), sr);
                        }
                    }
                }
            }
        }
        println!(
            "[RESUME] Loaded {} already-completed records from {}",
            completed_map.len(),
            cfg.checkpoint_path
        );
    } else if cfg.no_resume && ckpt_path.exists() {
        let _ = fs::remove_file(ckpt_path);
    }

    if let Some(parent) = ckpt_path.parent() {
        fs::create_dir_all(parent).expect("Failed to create checkpoint parent dir");
    }
    let ckpt_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(ckpt_path)
        .expect("Failed to open checkpoint file");
    let mut ckpt_writer = BufWriter::new(ckpt_file);

    let timeout = Duration::from_secs(cfg.timeout_sec);
    let mut results: Vec<SweepResult> = Vec::with_capacity(targets.len());
    let mut newly_written = 0usize;
    let mut bin_json_cross_verified = 0usize;
    let mut bin_json_mismatches = 0usize;

    for target in &targets {
        if let Some(prev) = completed_map.get(&target.id) {
            results.push(prev.clone());
            continue;
        }

        let rec_t0 = Instant::now();
        let res = if target.d > cfg.max_dim {
            SweepResult {
                id: target.id.clone(),
                d: target.d,
                w2_jacobi_liftable: None,
                h3_bockstein_rank: None,
                is_restricted_p2: None,
                elapsed_ms: rec_t0.elapsed().as_millis() as u64,
                lift_regime: LiftRegime::SkippedDimCap,
                tensor_source: "dim_cap_bypass".to_string(),
                nnz_brackets: 0,
                dim_inn: None,
                frob0: None,
                dim_b3: None,
                omega2_raw_nnz: None,
                is_primary_orbit_rep: target.is_primary_orbit_rep,
                is_desup_new_ord: target.is_desup_new_ord,
            }
        } else {
            // Try packed binary payload first (respecting 7-byte header)
            let mut chosen: Option<(usize, String, Vec<(u16, u16, u16)>)> = None;
            if let Some(meta) = bin_index_map.get(&target.id) {
                if meta.encoding != TensorEncoding::ProceduralOnly && meta.byte_len >= 7 {
                    if let Some(pack) = stage_packs.get(&meta.stage_chunk_id) {
                        let start = meta.byte_offset as usize;
                        let end = start.saturating_add(meta.byte_len as usize);
                        if end <= pack.len() {
                            if let Some((bdim, btriples)) =
                                safe_decode_packed_ordinary_triples(meta.encoding, &pack[start..end])
                            {
                                let src_label = match meta.encoding {
                                    TensorEncoding::SparseTriplesU16 => "packed_SparseTriplesU16",
                                    TensorEncoding::DenseBitPackedU32 => "packed_DenseBitPackedU32",
                                    TensorEncoding::ProceduralOnly => "none",
                                };
                                // Cross-verify against JSON brackets if also present
                                if let Some((_, ref jtriples)) = target.json_triples {
                                    let mut bnorm: Vec<(u16, u16, u16)> = btriples
                                        .iter()
                                        .map(|&(i, j, k)| if i < j { (i, j, k) } else { (j, i, k) })
                                        .collect();
                                    let mut jnorm: Vec<(u16, u16, u16)> = jtriples
                                        .iter()
                                        .map(|&(i, j, k)| if i < j { (i, j, k) } else { (j, i, k) })
                                        .collect();
                                    bnorm.sort_unstable();
                                    jnorm.sort_unstable();
                                    if bnorm == jnorm && bdim == target.d {
                                        bin_json_cross_verified += 1;
                                    } else {
                                        bin_json_mismatches += 1;
                                        eprintln!(
                                            "[WARN] Binary vs JSON tensor mismatch on {}",
                                            target.id
                                        );
                                    }
                                }
                                chosen = Some((bdim, src_label.to_string(), btriples));
                            }
                        }
                    }
                }
            }

            // Fallback to JSON brackets / structure_constants if no valid packed binary payload
            if chosen.is_none() {
                if let Some((ref src_label, ref jtriples)) = target.json_triples {
                    if !jtriples.is_empty() && target.d > 0 {
                        chosen = Some((target.d, src_label.clone(), jtriples.clone()));
                    }
                }
            }

            match chosen {
                None => SweepResult {
                    id: target.id.clone(),
                    d: target.d,
                    w2_jacobi_liftable: None,
                    h3_bockstein_rank: None,
                    is_restricted_p2: None,
                    elapsed_ms: rec_t0.elapsed().as_millis() as u64,
                    lift_regime: LiftRegime::SkippedNoTensor,
                    tensor_source: "none".to_string(),
                    nnz_brackets: 0,
                    dim_inn: None,
                    frob0: None,
                    dim_b3: None,
                    omega2_raw_nnz: None,
                    is_primary_orbit_rep: target.is_primary_orbit_rep,
                    is_desup_new_ord: target.is_desup_new_ord,
                },
                Some((eval_d, src_label, triples)) => {
                    let nnz = triples.len();
                    let ev = evaluate_algebra(eval_d, &triples, timeout);
                    println!(
                        "  [EVAL] d={:2} {:<44} src={:<24} regime={:<24} w2={:<5} restr={:<5} b3={:<7} {}ms",
                        eval_d,
                        target.id,
                        src_label,
                        ev.lift_regime.as_str(),
                        fmt_opt_bool(ev.w2_jacobi_liftable),
                        fmt_opt_bool(ev.is_restricted_p2),
                        fmt_opt_usize(ev.dim_b3),
                        ev.elapsed_ms
                    );
                    SweepResult {
                        id: target.id.clone(),
                        d: eval_d,
                        w2_jacobi_liftable: ev.w2_jacobi_liftable,
                        h3_bockstein_rank: ev.h3_bockstein_rank,
                        is_restricted_p2: ev.is_restricted_p2,
                        elapsed_ms: ev.elapsed_ms,
                        lift_regime: ev.lift_regime,
                        tensor_source: src_label,
                        nnz_brackets: nnz,
                        dim_inn: ev.dim_inn,
                        frob0: ev.frob0,
                        dim_b3: ev.dim_b3,
                        omega2_raw_nnz: ev.omega2_raw_nnz,
                        is_primary_orbit_rep: target.is_primary_orbit_rep,
                        is_desup_new_ord: target.is_desup_new_ord,
                    }
                }
            }
        };

        writeln!(ckpt_writer, "{}", res.to_json_line())
            .expect("Failed to write checkpoint line");
        newly_written += 1;
        if newly_written % CHECKPOINT_FSYNC_INTERVAL == 0 {
            ckpt_writer.flush().expect("Failed to flush checkpoint");
            ckpt_writer
                .get_ref()
                .sync_all()
                .expect("Failed to fsync checkpoint");
        }
        results.push(res);
    }

    ckpt_writer.flush().expect("Failed to final-flush checkpoint");
    ckpt_writer
        .get_ref()
        .sync_all()
        .expect("Failed to final-fsync checkpoint");

    // 5. Aggregate summaries and 1,501 PRIMARY_ORBIT_REP coverage audit
    let mut regime_counts: BTreeMap<&'static str, usize> = BTreeMap::new();
    for reg in &[
        "CHEVALLEY_LIFTABLE",
        "OBSTRUCTED_W2_JACOBI",
        "NON_RESTRICTED_LIFTABLE",
        "CORRUPTED_JACOBI",
        "SKIPPED_NO_TENSOR",
        "SKIPPED_DIM_CAP",
        "TIMEOUT_EXCEEDED",
    ] {
        regime_counts.insert(*reg, 0);
    }
    let mut source_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_id_res: HashMap<&str, &SweepResult> = HashMap::with_capacity(results.len());
    let mut desup_ids: Vec<&SweepResult> = Vec::new();
    let mut total_eval_ms = 0u64;
    let mut max_eval_ms = 0u64;
    let mut max_eval_id = String::new();

    for r in &results {
        *regime_counts.entry(r.lift_regime.as_str()).or_insert(0) += 1;
        *source_counts.entry(r.tensor_source.clone()).or_insert(0) += 1;
        by_id_res.insert(r.id.as_str(), r);
        if r.is_desup_new_ord {
            desup_ids.push(r);
        }
        total_eval_ms += r.elapsed_ms;
        if r.elapsed_ms >= max_eval_ms && r.tensor_source != "none" && r.tensor_source != "dim_cap_bypass" {
            max_eval_ms = r.elapsed_ms;
            max_eval_id = r.id.clone();
        }
    }

    // Audit all 1,501 PRIMARY_ORBIT_REP classes (direct + proven GL(d,F_2) alias collapse)
    let mut prim_direct = 0usize;
    let mut prim_alias_resolved = 0usize;
    let mut prim_unmapped = 0usize;
    let mut prim_regime_counts: BTreeMap<&'static str, usize> = BTreeMap::new();
    for reg in &[
        "CHEVALLEY_LIFTABLE",
        "OBSTRUCTED_W2_JACOBI",
        "NON_RESTRICTED_LIFTABLE",
        "CORRUPTED_JACOBI",
        "SKIPPED_NO_TENSOR",
        "SKIPPED_DIM_CAP",
        "TIMEOUT_EXCEEDED",
    ] {
        prim_regime_counts.insert(*reg, 0);
    }
    for pid in &primary_orbit_ids {
        if let Some(r) = by_id_res.get(pid.as_str()) {
            prim_direct += 1;
            *prim_regime_counts.entry(r.lift_regime.as_str()).or_insert(0) += 1;
        } else if let Some(canon_id) = alias_to_canonical.get(pid) {
            if let Some(r) = by_id_res.get(canon_id.as_str()) {
                prim_alias_resolved += 1;
                *prim_regime_counts.entry(r.lift_regime.as_str()).or_insert(0) += 1;
            } else {
                prim_unmapped += 1;
            }
        } else {
            prim_unmapped += 1;
        }
    }

    // 6. Emit results_03_lift_sweep.json atomically in strict 7-bit ASCII
    let mut out = String::with_capacity(results.len() * 240);
    out.push_str("{\n");
    out.push_str("  \"schema_version\": \"w2_lift_sweep_v1\",\n");
    out.push_str("  \"subtask\": \"subtask_03_sparse_triples_sweep\",\n");
    out.push_str(&format!("  \"max_dim\": {},\n", cfg.max_dim));
    out.push_str(&format!("  \"timeout_sec\": {},\n", cfg.timeout_sec));
    out.push_str(&format!(
        "  \"checkpoint_fsync_interval\": {},\n",
        CHECKPOINT_FSYNC_INTERVAL
    ));
    out.push_str(&format!("  \"total_records\": {},\n", results.len()));
    out.push_str(&format!(
        "  \"total_wall_ms\": {},\n",
        sweep_t0.elapsed().as_millis()
    ));
    out.push_str(&format!("  \"total_eval_ms\": {},\n", total_eval_ms));
    out.push_str(&format!("  \"max_single_eval_ms\": {},\n", max_eval_ms));
    out.push_str(&format!(
        "  \"max_single_eval_id\": {},\n",
        json_escape_ascii(&max_eval_id)
    ));
    out.push_str(&format!(
        "  \"binary_vs_json_cross_verified\": {},\n",
        bin_json_cross_verified
    ));
    out.push_str(&format!(
        "  \"binary_vs_json_mismatches\": {},\n",
        bin_json_mismatches
    ));

    out.push_str("  \"regime_counts\": {\n");
    for (i, (k, v)) in regime_counts.iter().enumerate() {
        let comma = if i + 1 < regime_counts.len() { "," } else { "" };
        out.push_str(&format!("    {}: {}{}\n", json_escape_ascii(k), v, comma));
    }
    out.push_str("  },\n");

    out.push_str("  \"tensor_source_counts\": {\n");
    for (i, (k, v)) in source_counts.iter().enumerate() {
        let comma = if i + 1 < source_counts.len() { "," } else { "" };
        out.push_str(&format!("    {}: {}{}\n", json_escape_ascii(k), v, comma));
    }
    out.push_str("  },\n");

    out.push_str("  \"primary_orbit_rep_1501_coverage\": {\n");
    out.push_str(&format!("    \"total_primary_orbit_reps\": {},\n", primary_orbit_ids.len()));
    out.push_str(&format!("    \"direct_canonical_matches\": {},\n", prim_direct));
    out.push_str(&format!("    \"gl_f2_alias_resolved_to_canonical\": {},\n", prim_alias_resolved));
    out.push_str(&format!("    \"unmapped\": {},\n", prim_unmapped));
    out.push_str("    \"regime_counts_across_1501\": {\n");
    for (i, (k, v)) in prim_regime_counts.iter().enumerate() {
        let comma = if i + 1 < prim_regime_counts.len() { "," } else { "" };
        out.push_str(&format!("      {}: {}{}\n", json_escape_ascii(k), v, comma));
    }
    out.push_str("    }\n");
    out.push_str("  },\n");

    out.push_str("  \"desup_new_ord_records\": [\n");
    for (i, r) in desup_ids.iter().enumerate() {
        let comma = if i + 1 < desup_ids.len() { "," } else { "" };
        out.push_str(&format!("    {}{}\n", r.to_json_line(), comma));
    }
    out.push_str("  ],\n");

    out.push_str("  \"unit_test_validation\": [\n");
    for (i, rep) in unit_reports.iter().enumerate() {
        let comma = if i + 1 < unit_reports.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"name\":{},\"passed\":{},\"detail\":{}}}{}\n",
            json_escape_ascii(&rep.name),
            if rep.passed { "true" } else { "false" },
            json_escape_ascii(&rep.detail),
            comma
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"records\": [\n");
    for (i, r) in results.iter().enumerate() {
        let comma = if i + 1 < results.len() { "," } else { "" };
        out.push_str(&format!("    {}{}\n", r.to_json_line(), comma));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");

    write_atomic_ascii(Path::new(&cfg.out_json_path), &out)
        .expect("Failed to atomically write results_03_lift_sweep.json");

    println!(
        "[DONE] Swept {} records in {}s. Regime counts: {:?}",
        results.len(),
        {
            let ms = sweep_t0.elapsed().as_millis();
            format!("{}.{:02}", ms / 1000, (ms % 1000) / 10)
        },
        regime_counts
    );
    println!(
        "[DONE] 1,501 PRIMARY_ORBIT_REP coverage: direct={}, alias_resolved={}, unmapped={}",
        prim_direct, prim_alias_resolved, prim_unmapped
    );
    println!("[DONE] Wrote {}", cfg.out_json_path);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_la2_001_simple_kaplansky3() {
        let triples = vec![(0u16, 1u16, 2u16), (1, 2, 0), (0, 2, 1)];
        let res = evaluate_algebra(3, &triples, Duration::from_secs(10));
        assert_eq!(res.w2_jacobi_liftable, Some(true));
        assert_eq!(res.h3_bockstein_rank, Some(0));
        assert_eq!(res.is_restricted_p2, Some(false));
        assert_eq!(res.lift_regime, LiftRegime::NonRestrictedLiftable);
        assert_eq!(res.dim_b3, Some(3));
        assert_eq!(res.dim_inn, Some(3));
        assert_eq!(res.frob0, Some(2));
    }

    #[test]
    fn test_la2_002_classical_sl2_f2() {
        let triples = vec![(1u16, 2u16, 0u16)];
        let res = evaluate_algebra(3, &triples, Duration::from_secs(10));
        assert_eq!(res.w2_jacobi_liftable, Some(true));
        assert_eq!(res.h3_bockstein_rank, Some(0));
        assert_eq!(res.is_restricted_p2, Some(true));
        assert_eq!(res.lift_regime, LiftRegime::ChevalleyLiftable);
        assert_eq!(res.dim_b3, Some(1));
        assert_eq!(res.dim_inn, Some(2));
        assert_eq!(res.frob0, Some(0));
    }

    #[test]
    fn test_la2_003_jordan_borel3_f2() {
        let triples = vec![(0u16, 1u16, 2u16), (0, 2, 1), (0, 2, 2)];
        let res = evaluate_algebra(3, &triples, Duration::from_secs(10));
        assert_eq!(res.w2_jacobi_liftable, Some(true));
        assert_eq!(res.h3_bockstein_rank, Some(0));
        assert_eq!(res.is_restricted_p2, Some(false));
        assert_eq!(res.lift_regime, LiftRegime::NonRestrictedLiftable);
        assert_eq!(res.dim_b3, Some(3));
        assert_eq!(res.dim_inn, Some(3));
        assert_eq!(res.frob0, Some(1));
    }

    #[test]
    fn test_la2_004_corrupted_jacobi_and_w13_obstructed() {
        let bad = vec![(0u16, 1u16, 2u16), (0, 2, 0)];
        let r_bad = evaluate_algebra(3, &bad, Duration::from_secs(10));
        assert_eq!(r_bad.lift_regime, LiftRegime::CorruptedJacobi);
        assert_eq!(r_bad.w2_jacobi_liftable, None);

        let (d, w13) = build_w1_3_prime_triples();
        let r_w13 = evaluate_algebra(d, &w13, Duration::from_secs(10));
        assert_eq!(r_w13.lift_regime, LiftRegime::ObstructedW2Jacobi);
        assert_eq!(r_w13.w2_jacobi_liftable, Some(false));
        assert_eq!(r_w13.h3_bockstein_rank, Some(1));
        assert_eq!(r_w13.is_restricted_p2, Some(false));
        assert_eq!(r_w13.dim_b3, Some(101));
    }

    #[test]
    fn test_7byte_header_codec_and_guardrails() {
        let reports = run_builtin_unit_tests();
        for rep in &reports {
            assert!(rep.passed, "Failed unit test {}: {}", rep.name, rep.detail);
        }
    }
}

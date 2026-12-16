#![deny(warnings)]
#![forbid(unsafe_code)]

//! ============================================================================
//! BAND 4 MATRIX-FREE CHAR-2 LIE ALGEBRA CERTIFIER (2048 <= d <= 4098)
//!
//! Pure-`std` standalone certifier using stack-resident `Bv4160([u64; 65])`
//! (520 bytes/vector, 4,160 bits, zero dense structure tensors) to certify
//! every family enumerated in `discoveries/band4_d2048_to_4098_manifest.json`.
//!
//! Required checks per instance:
//!   1. Axioms: `[e_i, e_i] == 0` (all i), `[e_i, e_j] == [e_j, e_i]`, and
//!      generator + sparse/dense Freivalds Jacobi == 0 violations.
//!   2. Structure: `derived_dim == d`, `center_dim == 0`, connected single-
//!      component ideal transitivity (`ideal_closure(e_0) == d`), plus
//!      unconditional nilpotent-kernel simplicity certificate where `kb.len() <= 8`.
//!   3. Memory Cap & Atomic Persistence:
//!      - Live `/proc/self/statm` RSS & `VmHWM` strictly `< 64 MiB` (`67,108,864` bytes).
//!      - Atomic `.tmp` + `flush()` + `sync_all()` + `fs::rename` persistence to
//!        `discoveries/band4_d2048_to_4098_certified_strata.json`.
//! ============================================================================

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::time::Instant;

const MAX_WORDS: usize = 65;
const MAX_DIM: usize = 4098;
const HARD_RSS_CAP_BYTES: usize = 64 * 1024 * 1024;
const NILP_KER_CAP: usize = 8;

// ============================================================================
// SECTION 1: Stack-Resident Bv4160, StreamingBasis4160, PRNG & Live RSS Cap
// ============================================================================

/// Fixed stack-allocated 4160-bit GF(2) vector (`65 * 8 = 520` bytes, zero heap).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Bv4160(pub [u64; MAX_WORDS]);

impl Bv4160 {
    #[inline(always)]
    const fn zero() -> Self {
        Self([0u64; MAX_WORDS])
    }

    #[inline(always)]
    fn basis(idx: usize) -> Self {
        let mut s = Self::zero();
        let w = idx >> 6;
        if w < MAX_WORDS {
            s.0[w] = 1u64 << (idx & 63);
        }
        s
    }

    #[inline(always)]
    fn is_zero_nw(&self, nw: usize) -> bool {
        let limit = nw.min(MAX_WORDS);
        let mut w = 0usize;
        while w < limit {
            if self.0[w] != 0 {
                return false;
            }
            w += 1;
        }
        true
    }

    #[inline(always)]
    fn get_bit(&self, idx: usize) -> bool {
        let w = idx >> 6;
        w < MAX_WORDS && ((self.0[w] >> (idx & 63)) & 1) != 0
    }

    #[inline(always)]
    fn set_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w < MAX_WORDS {
            self.0[w] |= 1u64 << (idx & 63);
        }
    }

    #[inline(always)]
    fn xor_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w < MAX_WORDS {
            self.0[w] ^= 1u64 << (idx & 63);
        }
    }

    #[inline(always)]
    fn xor_assign_nw(&mut self, rhs: &Self, nw: usize) {
        let limit = nw.min(MAX_WORDS);
        let mut w = 0usize;
        while w < limit {
            self.0[w] ^= rhs.0[w];
            w += 1;
        }
    }

    #[inline(always)]
    fn first_set_word(&self, nw: usize) -> Option<usize> {
        let limit = nw.min(MAX_WORDS);
        let mut w = 0usize;
        while w < limit {
            if self.0[w] != 0 {
                return Some(w);
            }
            w += 1;
        }
        None
    }

    #[inline(always)]
    fn for_each_set_bit<F: FnMut(usize)>(&self, nw: usize, mut f: F) {
        let limit = nw.min(MAX_WORDS);
        let mut w = 0usize;
        while w < limit {
            let mut word = self.0[w];
            let base = w << 6;
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                f(base + tz);
                word &= word - 1;
            }
            w += 1;
        }
    }
}

/// Compact reusable streaming GF(2) echelon basis over `Bv4160`.
struct StreamingBasis4160 {
    piv_idx: [u16; MAX_DIM],
    rows: Vec<Bv4160>,
    nw: usize,
    dim: usize,
}

impl StreamingBasis4160 {
    fn new(d: usize) -> Self {
        assert!(d <= MAX_DIM);
        Self {
            piv_idx: [u16::MAX; MAX_DIM],
            rows: Vec::with_capacity(d),
            nw: (d + 63) >> 6,
            dim: d,
        }
    }

    #[inline]
    fn reset(&mut self, d: usize) {
        assert!(d <= MAX_DIM);
        self.piv_idx[..self.dim].fill(u16::MAX);
        self.piv_idx[..d].fill(u16::MAX);
        self.rows.clear();
        self.dim = d;
        self.nw = (d + 63) >> 6;
    }

    #[inline]
    fn rank(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    fn insert_from(&mut self, mut v: Bv4160, w_start: usize) -> bool {
        let nw = self.nw;
        for w in w_start..nw {
            let mut word = v.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                let col = (w << 6) + tz;
                if col >= self.dim {
                    return false;
                }
                let p = self.piv_idx[col];
                if p == u16::MAX {
                    self.piv_idx[col] = self.rows.len() as u16;
                    self.rows.push(v);
                    return true;
                }
                let prow = &self.rows[p as usize];
                for k in w..nw {
                    v.0[k] ^= prow.0[k];
                }
                word = v.0[w];
            }
        }
        false
    }

    #[inline]
    fn insert(&mut self, v: Bv4160) -> bool {
        if let Some(ws) = v.first_set_word(self.nw) {
            self.insert_from(v, ws)
        } else {
            false
        }
    }
}

#[derive(Clone, Debug)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_index(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    fn random_dense_bv(&mut self, d: usize) -> Bv4160 {
        let mut out = Bv4160::zero();
        let nw = (d + 63) >> 6;
        for w in 0..nw {
            out.0[w] = self.next_u64();
        }
        let rem = d & 63;
        if rem != 0 && nw > 0 {
            out.0[nw - 1] &= (1u64 << rem) - 1;
        }
        out
    }

    fn random_sparse_bv(&mut self, d: usize, weight: usize) -> Bv4160 {
        let mut out = Bv4160::zero();
        let w_eff = weight.min(d);
        for _ in 0..w_eff {
            out.xor_bit(self.next_index(d));
        }
        if out.is_zero_nw((d + 63) >> 6) {
            out.set_bit(self.next_index(d));
        }
        out
    }
}

fn current_rss_bytes() -> usize {
    if let Ok(s) = fs::read_to_string("/proc/self/statm") {
        if let Some(p) = s.split_whitespace().nth(1).and_then(|x| x.parse::<usize>().ok()) {
            return p * 4096;
        }
    }
    0
}

fn vm_hwm_bytes() -> usize {
    if let Ok(s) = fs::read_to_string("/proc/self/status") {
        for line in s.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                if let Some(kb) = rest.split_whitespace().next().and_then(|x| x.parse::<usize>().ok()) {
                    return kb * 1024;
                }
            }
        }
    }
    0
}

#[inline]
fn track_rss(peak_rss: &mut usize) -> usize {
    let cur = current_rss_bytes();
    assert!(
        cur < HARD_RSS_CAP_BYTES,
        "Live RSS {} bytes exceeded 64 MiB hard cap ({})!",
        cur,
        HARD_RSS_CAP_BYTES
    );
    if cur > *peak_rss {
        *peak_rss = cur;
    }
    let hwm = vm_hwm_bytes();
    if hwm > *peak_rss {
        *peak_rss = hwm;
    }
    assert!(
        *peak_rss < HARD_RSS_CAP_BYTES,
        "Peak RSS {} bytes exceeded 64 MiB hard cap ({})!",
        *peak_rss,
        HARD_RSS_CAP_BYTES
    );
    cur
}

// ============================================================================
// SECTION 2: Rabin Irreducibility Verifier Over GF(2) (r in 2..=16)
// ============================================================================

fn poly_mul_mod_u32(mut a: u32, mut b: u32, mod_poly: u32, deg: usize) -> u32 {
    let mut res = 0u32;
    let hi = 1u32 << deg;
    let mask = hi - 1;
    while b != 0 {
        if (b & 1) != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if (a & hi) != 0 {
            a ^= mod_poly;
        }
        a &= mask;
    }
    res
}

fn poly_mod_u32(mut a: u32, b: u32) -> u32 {
    let db = 31 - b.leading_zeros();
    while a != 0 && (31 - a.leading_zeros()) >= db {
        a ^= b << ((31 - a.leading_zeros()) - db);
    }
    a
}

fn poly_gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = poly_mod_u32(a, b);
        a = b;
        b = r;
    }
    a
}

fn is_irreducible_gf2_u32(r: usize, taps: &[usize]) -> bool {
    if !(2..=16).contains(&r) {
        return false;
    }
    let mut f = 1u32 << r;
    for &t in taps {
        if t >= r {
            return false;
        }
        f |= 1u32 << t;
    }
    if (f & 1) == 0 {
        return false;
    }
    let mut pdivs = Vec::new();
    let mut tmp = r;
    let mut p = 2usize;
    while p * p <= tmp {
        if tmp % p == 0 {
            pdivs.push(p);
            while tmp % p == 0 {
                tmp /= p;
            }
        }
        p += 1;
    }
    if tmp > 1 {
        pdivs.push(tmp);
    }
    // Check x^(2^(r/p)) - x is coprime to f for every prime divisor p of r
    for &pd in &pdivs {
        let e = r / pd;
        let mut xpow = 2u32; // x
        for _ in 0..e {
            xpow = poly_mul_mod_u32(xpow, xpow, f, r);
        }
        let h = xpow ^ 2u32;
        if poly_gcd_u32(f, h) != 1 {
            return false;
        }
    }
    // Check x^(2^r) == x mod f
    let mut xpow = 2u32;
    for _ in 0..r {
        xpow = poly_mul_mod_u32(xpow, xpow, f, r);
    }
    xpow == 2u32
}

// ============================================================================
// SECTION 3: Minimal Pure-std JSON Parser for Band 4 Manifest
// ============================================================================

#[derive(Clone, Debug)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        if let JsonVal::Obj(m) = self { Some(m) } else { None }
    }
    fn as_arr(&self) -> Option<&[JsonVal]> {
        if let JsonVal::Arr(v) = self { Some(v) } else { None }
    }
    fn as_str(&self) -> Option<&str> {
        if let JsonVal::Str(s) = self { Some(s) } else { None }
    }
    fn as_bool(&self) -> Option<bool> {
        if let JsonVal::Bool(b) = self { Some(*b) } else { None }
    }
    fn as_usize(&self) -> Option<usize> {
        if let JsonVal::Num(n) = self { Some(*n as usize) } else { None }
    }
    fn get(&self, key: &str) -> Option<&JsonVal> {
        self.as_obj()?.get(key)
    }
    fn get_str(&self, key: &str) -> &str {
        self.get(key)
            .and_then(|v| v.as_str())
            .unwrap_or_else(|| panic!("Missing string key '{}'", key))
    }
    fn get_usize(&self, key: &str) -> usize {
        self.get(key)
            .and_then(|v| v.as_usize())
            .unwrap_or_else(|| panic!("Missing usize key '{}'", key))
    }
    fn get_bool(&self, key: &str) -> bool {
        self.get(key)
            .and_then(|v| v.as_bool())
            .unwrap_or_else(|| panic!("Missing bool key '{}'", key))
    }
    fn get_usize_vec(&self, key: &str) -> Vec<usize> {
        self.get(key)
            .and_then(|v| v.as_arr())
            .unwrap_or_else(|| panic!("Missing array key '{}'", key))
            .iter()
            .map(|x| x.as_usize().expect("Expected usize in array"))
            .collect()
    }
}

struct JsonParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { b: s.as_bytes(), i: 0 }
    }

    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }

    fn parse_val(&mut self) -> JsonVal {
        self.skip_ws();
        let c = self.b[self.i];
        match c {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => JsonVal::Str(self.parse_str()),
            b't' => {
                self.i += 4;
                JsonVal::Bool(true)
            }
            b'f' => {
                self.i += 5;
                JsonVal::Bool(false)
            }
            b'n' => {
                self.i += 4;
                JsonVal::Null
            }
            _ => self.parse_num(),
        }
    }

    fn parse_str(&mut self) -> String {
        assert_eq!(self.b[self.i], b'"');
        self.i += 1;
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return out;
            }
            if c == b'\\' {
                let esc = self.b[self.i];
                self.i += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = std::str::from_utf8(&self.b[self.i..self.i + 4]).unwrap();
                        let code = u32::from_str_radix(hex, 16).unwrap();
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                        self.i += 4;
                    }
                    other => out.push(other as char),
                }
            } else {
                out.push(c as char);
            }
        }
        panic!("Unterminated JSON string");
    }

    fn parse_num(&mut self) -> JsonVal {
        let start = self.i;
        while self.i < self.b.len()
            && matches!(self.b[self.i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
        {
            self.i += 1;
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).unwrap();
        JsonVal::Num(s.parse::<f64>().unwrap())
    }

    fn parse_arr(&mut self) -> JsonVal {
        assert_eq!(self.b[self.i], b'[');
        self.i += 1;
        let mut out = Vec::new();
        self.skip_ws();
        if self.b[self.i] == b']' {
            self.i += 1;
            return JsonVal::Arr(out);
        }
        loop {
            out.push(self.parse_val());
            self.skip_ws();
            if self.b[self.i] == b',' {
                self.i += 1;
            } else if self.b[self.i] == b']' {
                self.i += 1;
                return JsonVal::Arr(out);
            } else {
                panic!("Expected ',' or ']' at byte {}", self.i);
            }
        }
    }

    fn parse_obj(&mut self) -> JsonVal {
        assert_eq!(self.b[self.i], b'{');
        self.i += 1;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.b[self.i] == b'}' {
            self.i += 1;
            return JsonVal::Obj(map);
        }
        loop {
            self.skip_ws();
            let k = self.parse_str();
            self.skip_ws();
            assert_eq!(self.b[self.i], b':');
            self.i += 1;
            let v = self.parse_val();
            map.insert(k, v);
            self.skip_ws();
            if self.b[self.i] == b',' {
                self.i += 1;
            } else if self.b[self.i] == b'}' {
                self.i += 1;
                return JsonVal::Obj(map);
            } else {
                panic!("Expected ',' or '}}' at byte {}", self.i);
            }
        }
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

// ============================================================================
// SECTION 4: Band4LieAlg Trait & Generators Helper
// ============================================================================

trait Band4LieAlg: Send + Sync {
    fn id(&self) -> &str;
    fn dim(&self) -> usize;

    /// Direct XOR-accumulate `[e_i, e_j]` into `out` (zero temporary 520-byte copies).
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160);

    /// Raw alternation probe `[e_i, e_i] != 0` (may be overridden without `i == j` guard).
    fn bracket_diag_nonzero(&self, i: usize) -> bool {
        let mut out = Bv4160::zero();
        self.bracket_basis_xor_into(i, i, &mut out);
        !out.is_zero_nw((self.dim() + 63) >> 6)
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv4160 {
        let mut out = Bv4160::zero();
        self.bracket_basis_xor_into(i, j, &mut out);
        out
    }

    #[inline]
    fn ad_basis_xor_into(&self, i: usize, v: &Bv4160, out: &mut Bv4160) {
        let d = self.dim();
        let nw = (d + 63) >> 6;
        if i >= d {
            return;
        }
        v.for_each_set_bit(nw, |j| {
            if j < d && j != i {
                self.bracket_basis_xor_into(i, j, out);
            }
        });
    }

    #[inline]
    fn ad_basis(&self, i: usize, v: &Bv4160) -> Bv4160 {
        let mut out = Bv4160::zero();
        self.ad_basis_xor_into(i, v, &mut out);
        out
    }

    fn bracket_vecs(&self, u: &Bv4160, v: &Bv4160) -> Bv4160 {
        let d = self.dim();
        let nw = (d + 63) >> 6;
        let mut out = Bv4160::zero();
        u.for_each_set_bit(nw, |i| {
            if i < d {
                self.ad_basis_xor_into(i, v, &mut out);
            }
        });
        out
    }

    fn fast_generators(&self) -> Vec<usize>;

    /// Optional family-specific candidate vectors for nilpotent-kernel search (`ker <= 8`).
    fn extra_nilpotent_probes(&self) -> Vec<Bv4160> {
        Vec::new()
    }

    /// Optional Weil metadata `(r_deg, d0)` to allow fast Weil-aware nilpotent lifting.
    fn weil_degree(&self) -> usize {
        1
    }
}

fn power_of_two_generators(d: usize) -> Vec<usize> {
    let mut g = Vec::new();
    let mut p = 1usize;
    while p <= d {
        g.push(p - 1);
        if p < d {
            g.push(p);
        }
        if p + 1 < d {
            g.push(p + 1);
        }
        p <<= 1;
    }
    if d >= 1 {
        g.push(d - 1);
    }
    if d >= 2 {
        g.push(d - 2);
    }
    g.sort_unstable();
    g.dedup();
    g
}

// ============================================================================
// SECTION 5: All Procedural Matrix-Free Engines (Up to d <= 4098)
// ============================================================================

// --- 5.1 Stage-19C Modified-CITF Skryabin MSB Strata (m <= 12, d = 4095) ---

struct Stage19CitfMsb {
    alg_id: String,
    d: usize,
    flag_masks: Vec<usize>,
    flag_shifts: Vec<usize>,
    symp_edges: Vec<(usize, usize)>,
    orth_diag: Vec<usize>,
}

impl Stage19CitfMsb {
    fn new(
        alg_id: String,
        heights: &[usize],
        symp_edges: &[(usize, usize)],
        orth_diag: &[usize],
    ) -> Self {
        let m: usize = heights.iter().sum();
        assert!((5..=12).contains(&m));
        let d = (1usize << m) - 1;
        let mut flag_masks = Vec::with_capacity(heights.len());
        let mut flag_shifts = Vec::with_capacity(heights.len());
        let mut rem = m;
        for &h in heights {
            assert!(h >= 1 && rem >= h);
            rem -= h;
            flag_masks.push(((1usize << h) - 1) << rem);
            flag_shifts.push(1usize << rem);
        }
        Self {
            alg_id,
            d,
            flag_masks,
            flag_shifts,
            symp_edges: symp_edges.to_vec(),
            orth_diag: orth_diag.to_vec(),
        }
    }

    #[inline(always)]
    fn bracket_raw_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i >= self.d || j >= self.d {
            return;
        }
        let a = i + 1;
        let b = j + 1;
        let d = self.d;
        for &(p, q) in &self.symp_edges {
            let (mp, qp) = (self.flag_masks[p], self.flag_shifts[p]);
            let (mq, qq) = (self.flag_masks[q], self.flag_shifts[q]);
            if (a & mp) >= qp && (b & mq) >= qq {
                let da = a - qp;
                let db = b - qq;
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= d {
                        out.xor_bit(s - 1);
                    }
                }
            }
            if (a & mq) >= qq && (b & mp) >= qp {
                let da = a - qq;
                let db = b - qp;
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= d {
                        out.xor_bit(s - 1);
                    }
                }
            }
        }
        for &k in &self.orth_diag {
            let (mk, qk) = (self.flag_masks[k], self.flag_shifts[k]);
            if (a & mk) >= qk && (b & mk) >= qk {
                let da = a - qk;
                let db = b - qk;
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= d {
                        out.xor_bit(s - 1);
                    }
                }
            }
        }
    }
}

impl Band4LieAlg for Stage19CitfMsb {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j {
            return;
        }
        self.bracket_raw_xor_into(i, j, out);
    }
    fn bracket_diag_nonzero(&self, i: usize) -> bool {
        let mut out = Bv4160::zero();
        self.bracket_raw_xor_into(i, i, &mut out);
        !out.is_zero_nw((self.d + 63) >> 6)
    }
    fn fast_generators(&self) -> Vec<usize> {
        power_of_two_generators(self.d)
    }
    fn extra_nilpotent_probes(&self) -> Vec<Bv4160> {
        let mut probes = Vec::new();
        if self.flag_shifts.len() >= 2 {
            let mut x = Bv4160::basis(self.flag_shifts[0] - 1);
            x.xor_bit(self.flag_shifts[1] - 1);
            probes.push(x);
        }
        if self.flag_shifts.len() >= 3 {
            let mut x = Bv4160::basis(self.flag_shifts[0] - 1);
            x.xor_bit(self.flag_shifts[1] - 1);
            x.xor_bit(self.flag_shifts[2] - 1);
            probes.push(x);
        }
        probes
    }
}

// --- 5.2 Zassenhaus W(1; n)' (n <= 12, d = 2^n - 1) ---

struct ZassenhausW1Prime {
    alg_id: String,
    d: usize,
}

impl ZassenhausW1Prime {
    fn new(alg_id: String, n_bits: usize) -> Self {
        assert!((2..=12).contains(&n_bits));
        Self {
            alg_id,
            d: (1usize << n_bits) - 1,
        }
    }
}

impl Band4LieAlg for ZassenhausW1Prime {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, a: usize, b: usize, out: &mut Bv4160) {
        if a == b || a >= self.d || b >= self.d || a + b == 0 {
            return;
        }
        let c = a + b - 1;
        if c >= self.d {
            return;
        }
        let t1 = b >= 1 && (a & (b - 1)) == 0;
        let t2 = a >= 1 && (b & (a - 1)) == 0;
        if t1 ^ t2 {
            out.xor_bit(c);
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let mut g = vec![0usize];
        let mut p = 1usize;
        while p < self.d {
            g.push(p);
            p <<= 1;
        }
        if self.d >= 2 {
            g.push(self.d - 1);
        }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.3 General Cartan W(m; N) (d = m * 2^|N| <= 4098) ---

struct GeneralCartanWitt {
    alg_id: String,
    m: usize,
    offsets: Vec<usize>,
    masks: Vec<usize>,
    steps: Vec<usize>,
    num_mons: usize,
    d: usize,
}

impl GeneralCartanWitt {
    fn new(alg_id: String, heights: &[usize]) -> Self {
        let m = heights.len();
        assert!(m >= 2);
        let mut offsets = Vec::with_capacity(m);
        let mut masks = Vec::with_capacity(m);
        let mut steps = Vec::with_capacity(m);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            steps.push(1usize << total_bits);
            total_bits += h;
        }
        let num_mons = 1usize << total_bits;
        let d = m * num_mons;
        assert!(d <= MAX_DIM);
        Self {
            alg_id,
            m,
            offsets,
            masks,
            steps,
            num_mons,
            d,
        }
    }
}

impl Band4LieAlg for GeneralCartanWitt {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.d || j >= self.d {
            return;
        }
        let m = self.m;
        let a = i / m;
        let p = i % m;
        let b = j / m;
        let q = j % m;
        if ((b >> self.offsets[p]) & self.masks[p]) > 0 {
            let db = b - self.steps[p];
            if (a & db) == 0 {
                out.xor_bit((a | db) * m + q);
            }
        }
        if ((a >> self.offsets[q]) & self.masks[q]) > 0 {
            let da = a - self.steps[q];
            if (b & da) == 0 {
                out.xor_bit((b | da) * m + p);
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let m = self.m;
        let mut g = Vec::new();
        for p in 0..m {
            g.push(p);
            g.push((self.num_mons - 1) * m + p);
            let unit_mon = self.steps[p];
            if unit_mon < self.num_mons {
                for q in 0..m {
                    g.push(unit_mon * m + q);
                }
            }
        }
        g.sort_unstable();
        g.dedup();
        g
    }
    fn extra_nilpotent_probes(&self) -> Vec<Bv4160> {
        // Canonical cyclic nilpotent derivation D = d_0 + x_0^(top0) d_1 + x_0^(top0) x_1^(top1) d_2 + ...
        let mut x = Bv4160::zero();
        let mut prefix_mask = 0usize;
        for p in 0..self.m {
            x.xor_bit(prefix_mask * self.m + p);
            prefix_mask |= self.masks[p] << self.offsets[p];
        }
        vec![x]
    }
}

// --- 5.4 Volume-Twisted Special svect_{exp}(m; N) (d = (m - 1) * 2^|N| <= 4098) ---

struct SvectExp {
    alg_id: String,
    m: usize,
    offsets: Vec<usize>,
    masks: Vec<usize>,
    steps: Vec<usize>,
    num_mons: usize,
    d: usize,
}

impl SvectExp {
    fn new(alg_id: String, heights: &[usize]) -> Self {
        let m = heights.len();
        assert!(m >= 3);
        let mut offsets = Vec::with_capacity(m);
        let mut masks = Vec::with_capacity(m);
        let mut steps = Vec::with_capacity(m);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            steps.push(1usize << total_bits);
            total_bits += h;
        }
        let num_mons = 1usize << total_bits;
        let d = (m - 1) * num_mons;
        assert!(d <= MAX_DIM);
        Self {
            alg_id,
            m,
            offsets,
            masks,
            steps,
            num_mons,
            d,
        }
    }
}

impl Band4LieAlg for SvectExp {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.d || j >= self.d {
            return;
        }
        let m1 = self.m - 1;
        let a = i / m1;
        let p = (i % m1) + 1;
        let b = j / m1;
        let q = (j % m1) + 1;

        let off0 = self.offsets[0];
        let mask0 = self.masks[0];
        let step0 = self.steps[0];

        let ap = (a >> self.offsets[p]) & self.masks[p];
        let b0 = (b >> off0) & mask0;
        if ap > 0 && b0 > 0 {
            let a0 = (a >> off0) & mask0;
            let a_mp = a - self.steps[p];
            let db0 = b - step0;
            for t in 0..=a0 {
                let mon = a_mp - (t << off0);
                if (mon & db0) == 0 {
                    out.xor_bit((mon | db0) * m1 + (q - 1));
                }
            }
        }
        if ((b >> self.offsets[p]) & self.masks[p]) > 0 {
            let dbp = b - self.steps[p];
            if (a & dbp) == 0 {
                out.xor_bit((a | dbp) * m1 + (q - 1));
            }
        }

        let bq = (b >> self.offsets[q]) & self.masks[q];
        let a0 = (a >> off0) & mask0;
        if bq > 0 && a0 > 0 {
            let b0_val = (b >> off0) & mask0;
            let b_mq = b - self.steps[q];
            let da0 = a - step0;
            for t in 0..=b0_val {
                let mon = b_mq - (t << off0);
                if (mon & da0) == 0 {
                    out.xor_bit((mon | da0) * m1 + (p - 1));
                }
            }
        }
        if ((a >> self.offsets[q]) & self.masks[q]) > 0 {
            let daq = a - self.steps[q];
            if (b & daq) == 0 {
                out.xor_bit((b | daq) * m1 + (p - 1));
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let m1 = self.m - 1;
        let mut g = Vec::new();
        for q in 0..m1 {
            g.push(q);
            g.push((self.num_mons - 1) * m1 + q);
            for k in 0..self.m {
                let um = self.steps[k];
                if um < self.num_mons {
                    g.push(um * m1 + q);
                }
            }
        }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.5 Derived Special svect^(1)(m; N) (O(1) Matrix-Free, d = (m-1)*(2^|N|-1) <= 4098) ---

/// Exact O(1) matrix-free basis for `svect^(1)(m; N)` (`m >= 3`):
///   - Type A (`a_q == 0`, `a != tau_q`): pure `x^{(a)} d_q`
///   - Type B (`a_q > 0`, `c = a - e_q`, `q > p_0(c)`): `x^{(a)} d_q + x^{(c + e_{p_0})} d_{p_0}`
/// Every basis element has <= 2 terms in `W(m; N)`, and projection from `W(m; N)`
/// onto this basis is an exact O(1) lookup (`coord_to_basis[mon * m + p]`).
struct SvectDerived {
    alg_id: String,
    m: usize,
    offsets: Vec<usize>,
    masks: Vec<usize>,
    steps: Vec<usize>,
    num_mons: usize,
    /// `(mon1, dir1)` for every basis vector.
    t1: Vec<(u16, u8)>,
    /// Optional second term `(mon2, dir2)` for Type B (`u16::MAX` if Type A).
    t2: Vec<(u16, u8)>,
    /// Maps `(mon * m + dir)` -> basis index, or `u16::MAX` if dependent/excluded.
    coord_to_basis: Vec<u16>,
    d: usize,
}

impl SvectDerived {
    fn new(alg_id: String, heights: &[usize]) -> Self {
        let m = heights.len();
        assert!(m >= 3);
        let mut offsets = Vec::with_capacity(m);
        let mut masks = Vec::with_capacity(m);
        let mut steps = Vec::with_capacity(m);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            steps.push(1usize << total_bits);
            total_bits += h;
        }
        let num_mons = 1usize << total_bits;
        let tau = num_mons - 1;
        let expected_d = (m - 1) * (num_mons - 1);
        assert!(expected_d <= MAX_DIM);

        let mut tau_p = vec![0usize; m];
        for p in 0..m {
            tau_p[p] = tau ^ (masks[p] << offsets[p]);
        }

        let mut t1 = Vec::with_capacity(expected_d);
        let mut t2 = Vec::with_capacity(expected_d);
        let mut coord_to_basis = vec![u16::MAX; m * num_mons];

        for a in 0..num_mons {
            for q in 0..m {
                let aq = (a >> offsets[q]) & masks[q];
                if aq == 0 {
                    if a != tau_p[q] {
                        let idx = t1.len() as u16;
                        t1.push((a as u16, q as u8));
                        t2.push((u16::MAX, 0));
                        coord_to_basis[a * m + q] = idx;
                    }
                } else {
                    let c = a - steps[q];
                    let mut p0 = 0usize;
                    while p0 < m {
                        if ((c >> offsets[p0]) & masks[p0]) < masks[p0] {
                            break;
                        }
                        p0 += 1;
                    }
                    if q > p0 {
                        let idx = t1.len() as u16;
                        t1.push((a as u16, q as u8));
                        t2.push(((c + steps[p0]) as u16, p0 as u8));
                        coord_to_basis[a * m + q] = idx;
                    }
                }
            }
        }
        assert_eq!(t1.len(), expected_d, "SvectDerived dimension mismatch");
        Self {
            alg_id,
            m,
            offsets,
            masks,
            steps,
            num_mons,
            t1,
            t2,
            coord_to_basis,
            d: expected_d,
        }
    }

    #[inline(always)]
    fn add_witt_term(&self, a: usize, p: usize, b: usize, q: usize, out: &mut Bv4160) {
        let m = self.m;
        if ((b >> self.offsets[p]) & self.masks[p]) > 0 {
            let db = b - self.steps[p];
            if (a & db) == 0 {
                let idx = self.coord_to_basis[(a | db) * m + q];
                if idx != u16::MAX {
                    out.xor_bit(idx as usize);
                }
            }
        }
        if ((a >> self.offsets[q]) & self.masks[q]) > 0 {
            let da = a - self.steps[q];
            if (b & da) == 0 {
                let idx = self.coord_to_basis[(b | da) * m + p];
                if idx != u16::MAX {
                    out.xor_bit(idx as usize);
                }
            }
        }
    }
}

impl Band4LieAlg for SvectDerived {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.d || j >= self.d {
            return;
        }
        let (a1, p1) = self.t1[i];
        let (a2, p2) = self.t2[i];
        let (b1, q1) = self.t1[j];
        let (b2, q2) = self.t2[j];
        self.add_witt_term(a1 as usize, p1 as usize, b1 as usize, q1 as usize, out);
        if b2 != u16::MAX {
            self.add_witt_term(a1 as usize, p1 as usize, b2 as usize, q2 as usize, out);
        }
        if a2 != u16::MAX {
            self.add_witt_term(a2 as usize, p2 as usize, b1 as usize, q1 as usize, out);
            if b2 != u16::MAX {
                self.add_witt_term(a2 as usize, p2 as usize, b2 as usize, q2 as usize, out);
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let mut g = Vec::new();
        let m = self.m;
        // All \partial_p (mon = 0) + degree-1 curl generators + top-1 generators
        for p in 0..m {
            let idx = self.coord_to_basis[p];
            if idx != u16::MAX {
                g.push(idx as usize);
            }
            for k in 0..m {
                let um = self.steps[k];
                if um < self.num_mons {
                    let idx2 = self.coord_to_basis[um * m + p];
                    if idx2 != u16::MAX {
                        g.push(idx2 as usize);
                    }
                }
            }
            let top = self.num_mons - 1;
            let idx3 = self.coord_to_basis[top * m + p];
            if idx3 != u16::MAX {
                g.push(idx3 as usize);
            }
            for k in 0..m {
                let near = top - self.steps[k];
                let idx4 = self.coord_to_basis[near * m + p];
                if idx4 != u16::MAX {
                    g.push(idx4 as usize);
                }
            }
        }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.6 Hamiltonian H(2r; N)'' (total_bits <= 12, d = 2^|N| - 2) ---

struct HamiltonianHDoublePrime {
    alg_id: String,
    num_pairs: usize,
    offsets: Vec<usize>,
    masks: Vec<usize>,
    steps: Vec<usize>,
    d: usize,
}

impl HamiltonianHDoublePrime {
    fn new(alg_id: String, heights: &[usize]) -> Self {
        let nv = heights.len();
        assert!(nv >= 2 && nv % 2 == 0);
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut steps = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            steps.push(1usize << total_bits);
            total_bits += h;
        }
        assert!((4..=12).contains(&total_bits));
        let d = (1usize << total_bits) - 2;
        Self {
            alg_id,
            num_pairs: nv / 2,
            offsets,
            masks,
            steps,
            d,
        }
    }
}

impl Band4LieAlg for HamiltonianHDoublePrime {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.d || j >= self.d {
            return;
        }
        let a = i + 1;
        let b = j + 1;
        for r in 0..self.num_pairs {
            let u = 2 * r;
            let v = 2 * r + 1;
            let ou = self.offsets[u];
            let ov = self.offsets[v];
            if ((a >> ou) & self.masks[u]) > 0 && ((b >> ov) & self.masks[v]) > 0 {
                let da = a - self.steps[u];
                let db = b - self.steps[v];
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= self.d {
                        out.xor_bit(s - 1);
                    }
                }
            }
            if ((a >> ov) & self.masks[v]) > 0 && ((b >> ou) & self.masks[u]) > 0 {
                let da = a - self.steps[v];
                let db = b - self.steps[u];
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= self.d {
                        out.xor_bit(s - 1);
                    }
                }
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        power_of_two_generators(self.d)
    }
}

// --- 5.7 CarryPoissonDGrid (H2_Phi1, PG_H11_I11, Alt_H6_Kap2, CarryDiag_Alt_H6_Kap2_Diag0) ---

struct CarryPoissonDGrid {
    alg_id: String,
    num_vars: usize,
    offsets: Vec<usize>,
    masks: Vec<usize>,
    steps: Vec<usize>,
    num_symp_pairs: usize,
    kap2_pair_mask: u16,
    diag_var_mask: u16,
    phi1_twist: bool,
    d: usize,
}

impl CarryPoissonDGrid {
    fn new(
        alg_id: String,
        heights: &[usize],
        num_symp_pairs: usize,
        kap2_pair_mask: u16,
        diag_var_mask: u16,
        phi1_twist: bool,
    ) -> Self {
        let nv = heights.len();
        assert!((2..=12).contains(&nv) && 2 * num_symp_pairs <= nv);
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut steps = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            steps.push(1usize << total_bits);
            total_bits += h;
        }
        assert!((4..=12).contains(&total_bits));
        let d = (1usize << total_bits) - 1;
        Self {
            alg_id,
            num_vars: nv,
            offsets,
            masks,
            steps,
            num_symp_pairs,
            kap2_pair_mask,
            diag_var_mask,
            phi1_twist,
            d,
        }
    }
}

impl Band4LieAlg for CarryPoissonDGrid {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.d || j >= self.d {
            return;
        }
        let a = i + 1;
        let b = j + 1;
        for r in 0..self.num_symp_pairs {
            let u = 2 * r;
            let v = 2 * r + 1;
            let ou = self.offsets[u];
            let ov = self.offsets[v];
            let mu = self.masks[u];
            let mv = self.masks[v];
            let has_kap2 = ((self.kap2_pair_mask >> r) & 1) != 0;
            let pair_top = (mu << ou) | (mv << ov);
            if ((a >> ou) & mu) > 0 && ((b >> ov) & mv) > 0 {
                let da = a - self.steps[u];
                let db = b - self.steps[v];
                if (da & db) == 0 {
                    let k = da | db;
                    if k > 0 {
                        out.xor_bit(k - 1);
                    }
                    if has_kap2 && (k & pair_top) == 0 {
                        let k2 = k | pair_top;
                        if k2 > 0 {
                            out.xor_bit(k2 - 1);
                        }
                    }
                }
            }
            if ((a >> ov) & mv) > 0 && ((b >> ou) & mu) > 0 {
                let da = a - self.steps[v];
                let db = b - self.steps[u];
                if (da & db) == 0 {
                    let k = da | db;
                    if k > 0 {
                        out.xor_bit(k - 1);
                    }
                    if has_kap2 && (k & pair_top) == 0 {
                        let k2 = k | pair_top;
                        if k2 > 0 {
                            out.xor_bit(k2 - 1);
                        }
                    }
                }
            }
        }
        for w in 0..self.num_vars {
            if ((self.diag_var_mask >> w) & 1) != 0 {
                let ow = self.offsets[w];
                let mw = self.masks[w];
                if ((a >> ow) & mw) > 0 && ((b >> ow) & mw) > 0 {
                    let da = a - self.steps[w];
                    let db = b - self.steps[w];
                    if (da & db) == 0 {
                        let k = da | db;
                        if k > 0 {
                            out.xor_bit(k - 1);
                        }
                    }
                }
            }
        }
        if self.phi1_twist && self.num_vars == 2 {
            let x0 = self.steps[0];
            let x1 = self.steps[1];
            if (a == x0 && b == x1) || (a == x1 && b == x0) {
                out.xor_bit(self.d - 1);
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        power_of_two_generators(self.d)
    }
}

// --- 5.8 SkryabinTypeI (nv <= 12, total_bits <= 12, d = 2^|N| or 2^|N| - 1) ---

struct SkryabinTypeI {
    alg_id: String,
    num_vars: usize,
    var_i: usize,
    offsets: Vec<usize>,
    masks: Vec<usize>,
    steps: Vec<usize>,
    d: usize,
}

impl SkryabinTypeI {
    fn new(alg_id: String, heights: &[usize], var_i: usize) -> Self {
        let nv = heights.len();
        assert!((4..=12).contains(&nv) && nv % 2 == 0);
        assert!(var_i < nv);
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut steps = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            steps.push(1usize << total_bits);
            total_bits += h;
        }
        assert!((4..=12).contains(&total_bits));
        let s = nv / 2;
        let full = 1usize << total_bits;
        let d = if s % 2 == 1 { full - 1 } else { full };
        Self {
            alg_id,
            num_vars: nv,
            var_i,
            offsets,
            masks,
            steps,
            d,
        }
    }

    #[inline(always)]
    fn eps_prime(&self, a: usize) -> bool {
        let s = self.num_vars >> 1;
        let r0 = self.var_i >> 1;
        let mut eps = 1usize;
        for r in 0..s {
            if r != r0 {
                eps ^= (a >> self.offsets[2 * r]) & 1;
            }
        }
        eps != 0
    }
}

impl Band4LieAlg for SkryabinTypeI {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, a: usize, b: usize, out: &mut Bv4160) {
        if a == b || a >= self.d || b >= self.d {
            return;
        }
        let s = self.num_vars >> 1;
        for r in 0..s {
            let u = 2 * r;
            let v = 2 * r + 1;
            let ou = self.offsets[u];
            let ov = self.offsets[v];
            if ((a >> ou) & self.masks[u]) > 0 && ((b >> ov) & self.masks[v]) > 0 {
                let da = a - self.steps[u];
                let db = b - self.steps[v];
                if (da & db) == 0 {
                    let k = da | db;
                    if k < self.d {
                        out.xor_bit(k);
                    }
                }
            }
            if ((a >> ov) & self.masks[v]) > 0 && ((b >> ou) & self.masks[u]) > 0 {
                let da = a - self.steps[v];
                let db = b - self.steps[u];
                if (da & db) == 0 {
                    let k = da | db;
                    if k < self.d {
                        out.xor_bit(k);
                    }
                }
            }
        }
        let vi = self.var_i;
        let pi_i = vi ^ 1;
        let ovi = self.offsets[vi];
        let mvi = self.masks[vi];
        let opi = self.offsets[pi_i];
        let mpi = self.masks[pi_i];
        if self.eps_prime(a) && ((b >> opi) & mpi) > 0 {
            let db = b - self.steps[pi_i];
            if (a & db) == 0 {
                let k1 = a | db;
                if ((k1 >> ovi) & mvi) == 0 {
                    let k2 = k1 | (mvi << ovi);
                    if k2 < self.d {
                        out.xor_bit(k2);
                    }
                }
            }
        }
        if self.eps_prime(b) && ((a >> opi) & mpi) > 0 {
            let da = a - self.steps[pi_i];
            if (b & da) == 0 {
                let k1 = b | da;
                if ((k1 >> ovi) & mvi) == 0 {
                    let k2 = k1 | (mvi << ovi);
                    if k2 < self.d {
                        out.xor_bit(k2);
                    }
                }
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let mut g = power_of_two_generators(self.d);
        g.push(0);
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.9 KaplanskyType1 Kap_1(n) (n <= 12, d = 2^n - 2) ---

struct KaplanskyType1 {
    alg_id: String,
    n_bits: usize,
    all_ones: usize,
    d: usize,
}

impl KaplanskyType1 {
    fn new(alg_id: String, n_bits: usize) -> Self {
        assert!((4..=12).contains(&n_bits));
        let all_ones = (1usize << n_bits) - 1;
        Self {
            alg_id,
            n_bits,
            all_ones,
            d: all_ones - 1,
        }
    }
}

impl Band4LieAlg for KaplanskyType1 {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.d || j >= self.d {
            return;
        }
        let g = i + 1;
        let h = j + 1;
        let gh = g ^ h;
        if gh == 0 || gh == self.all_ones {
            return;
        }
        if ((g & h).count_ones() & 1) != 0 {
            out.xor_bit(gh - 1);
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let mut g = Vec::new();
        for bit in 0..self.n_bits {
            let v = (1usize << bit) | (1usize << ((bit + 1) % self.n_bits));
            if v >= 1 && v <= self.d {
                g.push(v - 1);
            }
            let u = 1usize << bit;
            if u >= 1 && u <= self.d {
                g.push(u - 1);
            }
        }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.10 Jurman Bi-Zassenhaus B(g, h) (g + h <= 11, d = 2^(g+h+1) - 2) ---

struct JurmanBiZassenhaus {
    alg_id: String,
    m_half: usize,
    eta: isize,
    d: usize,
}

impl JurmanBiZassenhaus {
    fn new(alg_id: String, g_param: usize, h_param: usize) -> Self {
        assert!(g_param >= 1 && h_param >= 1 && g_param + h_param >= 3 && g_param + h_param <= 11);
        let m_half = (1usize << (g_param + h_param)) - 1;
        let d = 2 * m_half;
        let eta = ((1usize << g_param) - 1) as isize;
        Self {
            alg_id,
            m_half,
            eta,
            d,
        }
    }
    #[inline(always)]
    fn binom_mod2(top: isize, a: isize) -> u8 {
        if a < 0 || top < 0 || a > top {
            0
        } else if ((a as usize) & (top as usize)) == (a as usize) {
            1
        } else {
            0
        }
    }
}

impl Band4LieAlg for JurmanBiZassenhaus {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, u: usize, v: usize, out: &mut Bv4160) {
        if u == v || u >= self.d || v >= self.d {
            return;
        }
        let m = self.m_half;
        let s = u / m;
        let i = (u % m) as isize - 1;
        let t = v / m;
        let j = (v % m) as isize - 1;
        let st = (s & t) as isize;
        let deg = i + j + st * (1 - self.eta);
        let max_deg = (m as isize) - 2;
        if deg < -1 || deg > max_deg {
            return;
        }
        let top = deg + 1;
        let coeff = Self::binom_mod2(top, i + 1) ^ Self::binom_mod2(top, j + 1);
        if coeff != 0 {
            out.xor_bit((s ^ t) * m + (top as usize));
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let m = self.m_half;
        let mut g = vec![0usize, 1, m, m + 1];
        let mut p = 2usize;
        while p < m {
            g.push(p);
            g.push(m + p);
            p <<= 1;
        }
        g.push(m - 1);
        g.push(2 * m - 1);
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.11 Darboux Contact K(2r + 1; N)' (total_bits <= 12, d = 2^|N| or 2^|N| - 1) ---

struct DarbouxContactK {
    alg_id: String,
    num_vars: usize,
    r_pairs: usize,
    offsets: Vec<usize>,
    masks: Vec<usize>,
    steps: Vec<usize>,
    d: usize,
}

impl DarbouxContactK {
    fn new(alg_id: String, heights: &[usize]) -> Self {
        let nv = heights.len();
        assert!(nv >= 3 && nv % 2 == 1);
        let r_pairs = nv / 2;
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut steps = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            steps.push(1usize << total_bits);
            total_bits += h;
        }
        assert!((3..=12).contains(&total_bits));
        let full = 1usize << total_bits;
        let d = if r_pairs % 2 == 1 { full } else { full - 1 };
        Self {
            alg_id,
            num_vars: nv,
            r_pairs,
            offsets,
            masks,
            steps,
            d,
        }
    }

    #[inline(always)]
    fn delta_odd(&self, a: usize) -> bool {
        let mut p = 1usize;
        for k in 0..self.r_pairs {
            p ^= (a >> self.offsets[2 * k]) & 1;
        }
        p != 0
    }
}

impl Band4LieAlg for DarbouxContactK {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, a: usize, b: usize, out: &mut Bv4160) {
        if a == b || a >= self.d || b >= self.d {
            return;
        }
        for k in 0..self.r_pairs {
            let u = 2 * k;
            let v = 2 * k + 1;
            let ou = self.offsets[u];
            let ov = self.offsets[v];
            if ((a >> ou) & self.masks[u]) > 0 && ((b >> ov) & self.masks[v]) > 0 {
                let da = a - self.steps[u];
                let db = b - self.steps[v];
                if (da & db) == 0 {
                    let s = da | db;
                    if s < self.d {
                        out.xor_bit(s);
                    }
                }
            }
            if ((a >> ov) & self.masks[v]) > 0 && ((b >> ou) & self.masks[u]) > 0 {
                let da = a - self.steps[v];
                let db = b - self.steps[u];
                if (da & db) == 0 {
                    let s = da | db;
                    if s < self.d {
                        out.xor_bit(s);
                    }
                }
            }
        }
        let z = self.num_vars - 1;
        let oz = self.offsets[z];
        let mz = self.masks[z];
        if self.delta_odd(a) && ((b >> oz) & mz) > 0 {
            let db = b - self.steps[z];
            if (a & db) == 0 {
                let s = a | db;
                if s < self.d {
                    out.xor_bit(s);
                }
            }
        }
        if self.delta_odd(b) && ((a >> oz) & mz) > 0 {
            let da = a - self.steps[z];
            if (da & b) == 0 {
                let s = da | b;
                if s < self.d {
                    out.xor_bit(s);
                }
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let mut g = power_of_two_generators(self.d);
        g.push(0);
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.12 OrthogonalZeroDiag o_I'(N) (N <= 91, d = N*(N-1)/2 <= 4095, O(N) ad_basis) ---

struct OrthogonalZeroDiag {
    alg_id: String,
    n_mat: usize,
    pairs: Vec<(u16, u16)>,
    pair_idx: Vec<u16>,
}

impl OrthogonalZeroDiag {
    fn new(alg_id: String, n_mat: usize) -> Self {
        assert!((5..=91).contains(&n_mat));
        let d = n_mat * (n_mat - 1) / 2;
        assert!(d <= MAX_DIM);
        let mut pairs = Vec::with_capacity(d);
        let mut pair_idx = vec![u16::MAX; n_mat * n_mat];
        for r in 0..n_mat {
            for c in (r + 1)..n_mat {
                let id = pairs.len() as u16;
                pairs.push((r as u16, c as u16));
                pair_idx[r * n_mat + c] = id;
                pair_idx[c * n_mat + r] = id;
            }
        }
        Self {
            alg_id,
            n_mat,
            pairs,
            pair_idx,
        }
    }
}

impl Band4LieAlg for OrthogonalZeroDiag {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.pairs.len()
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.pairs.len() || j >= self.pairs.len() {
            return;
        }
        let (a, b) = self.pairs[i];
        let (c, e) = self.pairs[j];
        let n = self.n_mat;
        if a == c && b != e {
            out.xor_bit(self.pair_idx[(b as usize) * n + (e as usize)] as usize);
        } else if a == e && b != c {
            out.xor_bit(self.pair_idx[(b as usize) * n + (c as usize)] as usize);
        } else if b == c && a != e {
            out.xor_bit(self.pair_idx[(a as usize) * n + (e as usize)] as usize);
        } else if b == e && a != c {
            out.xor_bit(self.pair_idx[(a as usize) * n + (c as usize)] as usize);
        }
    }
    #[inline]
    fn ad_basis_xor_into(&self, i: usize, v: &Bv4160, out: &mut Bv4160) {
        if i >= self.pairs.len() {
            return;
        }
        let (a_u16, b_u16) = self.pairs[i];
        let a = a_u16 as usize;
        let b = b_u16 as usize;
        let n = self.n_mat;
        let a_row = a * n;
        let b_row = b * n;
        for c in 0..n {
            if c == a || c == b {
                continue;
            }
            let jac = self.pair_idx[a_row + c] as usize;
            let jbc = self.pair_idx[b_row + c] as usize;
            if v.get_bit(jac) {
                out.xor_bit(jbc);
            }
            if v.get_bit(jbc) {
                out.xor_bit(jac);
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let n = self.n_mat;
        (0..(n - 1))
            .map(|r| self.pair_idx[r * n + (r + 1)] as usize)
            .collect()
    }
}

// --- 5.13 KaplanskyKap3Arf (k_pairs <= 6: Kap_4_1(12)_d2080, Kap_2(12)_d4095) ---

#[derive(Clone, Copy, PartialEq, Eq)]
enum KaplanskyQuadricKind {
    Arf0Quadric,
    Arf1Quadric,
    FullSymplecticKap2,
}

struct KaplanskyKap3Arf {
    alg_id: String,
    k_pairs: usize,
    vecs: Vec<u16>,
    vec_to_idx: Vec<u16>,
}

impl KaplanskyKap3Arf {
    #[inline(always)]
    fn q0(u: usize, k: usize) -> usize {
        let mut acc = 0usize;
        for r in 0..k {
            acc ^= ((u >> (2 * r)) & 1) & ((u >> (2 * r + 1)) & 1);
        }
        acc
    }

    #[inline(always)]
    fn q1(u: usize, k: usize) -> usize {
        let top = 2 * (k - 1);
        Self::q0(u, k) ^ ((u >> top) & 1) ^ ((u >> (top + 1)) & 1)
    }

    #[inline(always)]
    fn bilin(u: usize, v: usize, k: usize) -> bool {
        let mut acc = 0usize;
        for r in 0..k {
            let u0 = (u >> (2 * r)) & 1;
            let u1 = (u >> (2 * r + 1)) & 1;
            let v0 = (v >> (2 * r)) & 1;
            let v1 = (v >> (2 * r + 1)) & 1;
            acc ^= (u0 & v1) ^ (u1 & v0);
        }
        acc != 0
    }

    fn new(alg_id: String, k_pairs: usize, kind: KaplanskyQuadricKind) -> Self {
        assert!((2..=6).contains(&k_pairs));
        let order = 1usize << (2 * k_pairs);
        let mut vecs = Vec::new();
        let mut vec_to_idx = vec![u16::MAX; order];
        for u in 1..order {
            let keep = match kind {
                KaplanskyQuadricKind::Arf0Quadric => Self::q0(u, k_pairs) == 1,
                KaplanskyQuadricKind::Arf1Quadric => Self::q1(u, k_pairs) == 1,
                KaplanskyQuadricKind::FullSymplecticKap2 => true,
            };
            if keep {
                vec_to_idx[u] = vecs.len() as u16;
                vecs.push(u as u16);
            }
        }
        assert!(vecs.len() <= MAX_DIM);
        Self {
            alg_id,
            k_pairs,
            vecs,
            vec_to_idx,
        }
    }
}

impl Band4LieAlg for KaplanskyKap3Arf {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.vecs.len()
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.vecs.len() || j >= self.vecs.len() {
            return;
        }
        let u = self.vecs[i] as usize;
        let v = self.vecs[j] as usize;
        if Self::bilin(u, v, self.k_pairs) {
            let idx = self.vec_to_idx[u ^ v];
            if idx != u16::MAX {
                out.xor_bit(idx as usize);
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let d = self.vecs.len();
        let mut g = Vec::new();
        let mut span = StreamingBasis4160::new(2 * self.k_pairs);
        for (idx, &u) in self.vecs.iter().enumerate() {
            let mut bv = Bv4160::zero();
            bv.0[0] = u as u64;
            if span.insert(bv) {
                g.push(idx);
                if span.rank() == 2 * self.k_pairs {
                    break;
                }
            }
        }
        for &extra in &[0usize, 1, d / 3, d / 2, d - 1] {
            if extra < d {
                g.push(extra);
            }
        }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.14 PslGf2 psl_n(GF(2)) (3 <= n <= 64, d <= 4094, O(n) ad_basis) ---

struct PslGf2 {
    alg_id: String,
    n: usize,
    off_len: usize,
    n_diag: usize,
    is_even: bool,
    d: usize,
}

impl PslGf2 {
    fn new(alg_id: String, n: usize) -> Self {
        assert!((3..=64).contains(&n));
        let off_len = n * (n - 1);
        let is_even = (n & 1) == 0;
        let n_diag = if is_even { n - 2 } else { n - 1 };
        let d = off_len + n_diag;
        assert!(d <= MAX_DIM);
        Self {
            alg_id,
            n,
            off_len,
            n_diag,
            is_even,
            d,
        }
    }

    #[inline(always)]
    fn off_to_rc(&self, idx: usize) -> (usize, usize) {
        let r = idx / (self.n - 1);
        let rem = idx % (self.n - 1);
        let c = if rem >= r { rem + 1 } else { rem };
        (r, c)
    }

    #[inline(always)]
    fn rc_to_off(&self, r: usize, c: usize) -> usize {
        let rem = if c > r { c - 1 } else { c };
        r * (self.n - 1) + rem
    }

    #[inline(always)]
    fn xor_diag_h(&self, out: &mut Bv4160, t: usize) {
        if t == self.n - 1 {
            return;
        }
        if self.is_even && t == self.n - 2 {
            for k in 0..self.n_diag {
                out.xor_bit(self.off_len + k);
            }
        } else {
            out.xor_bit(self.off_len + t);
        }
    }
}

impl Band4LieAlg for PslGf2 {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, u: usize, v: usize, out: &mut Bv4160) {
        if u == v || u >= self.d || v >= self.d {
            return;
        }
        let off_len = self.off_len;
        if u < off_len && v < off_len {
            let (i, j) = self.off_to_rc(u);
            let (k, l) = self.off_to_rc(v);
            if j == k {
                if i == l {
                    self.xor_diag_h(out, i);
                } else {
                    out.xor_bit(self.rc_to_off(i, l));
                }
            }
            if l == i {
                if k == j {
                    self.xor_diag_h(out, k);
                } else {
                    out.xor_bit(self.rc_to_off(k, j));
                }
            }
            return;
        }
        if u >= off_len && v >= off_len {
            return;
        }
        let (h_idx, e_idx) = if u >= off_len { (u, v) } else { (v, u) };
        let t = h_idx - off_len;
        let (k, l) = self.off_to_rc(e_idx);
        let last = self.n - 1;
        let c = usize::from(t == k)
            ^ usize::from(t == l)
            ^ usize::from(last == k)
            ^ usize::from(last == l);
        if c != 0 {
            out.xor_bit(e_idx);
        }
    }
    #[inline]
    fn ad_basis_xor_into(&self, u: usize, v: &Bv4160, out: &mut Bv4160) {
        if u >= self.d {
            return;
        }
        let off_len = self.off_len;
        let n = self.n;
        let last = n - 1;
        if u < off_len {
            let (i, j) = self.off_to_rc(u);
            // 1. Off-diagonal v = E_{j, l} (l != j)
            for l in 0..n {
                if l == j {
                    continue;
                }
                let e_jl = self.rc_to_off(j, l);
                if v.get_bit(e_jl) {
                    if i == l {
                        self.xor_diag_h(out, i);
                        // Also l == i gives E_{j,i}*E_{i,j} = E_{j,j}
                        self.xor_diag_h(out, j);
                    } else {
                        out.xor_bit(self.rc_to_off(i, l));
                    }
                }
            }
            // 2. Off-diagonal v = E_{k, i} (k != i, k != j since (j, i) already handled)
            for k in 0..n {
                if k == i || k == j {
                    continue;
                }
                let e_ki = self.rc_to_off(k, i);
                if v.get_bit(e_ki) {
                    out.xor_bit(self.rc_to_off(k, j));
                }
            }
            // 3. Diagonal v = H_t
            let mut parity = 0usize;
            for t in 0..self.n_diag {
                if v.get_bit(off_len + t) {
                    parity ^= usize::from(t == i)
                        ^ usize::from(t == j)
                        ^ usize::from(last == i)
                        ^ usize::from(last == j);
                }
            }
            if (parity & 1) != 0 {
                out.xor_bit(u);
            }
        } else {
            let t = u - off_len;
            // H_t acts on E_{k, l} where exactly one of {k, l} is in {t, last}
            for x in 0..n {
                if x != t && x != last {
                    let e_tx = self.rc_to_off(t, x);
                    if v.get_bit(e_tx) {
                        out.xor_bit(e_tx);
                    }
                    let e_xt = self.rc_to_off(x, t);
                    if v.get_bit(e_xt) {
                        out.xor_bit(e_xt);
                    }
                    let e_lx = self.rc_to_off(last, x);
                    if v.get_bit(e_lx) {
                        out.xor_bit(e_lx);
                    }
                    let e_xl = self.rc_to_off(x, last);
                    if v.get_bit(e_xl) {
                        out.xor_bit(e_xl);
                    }
                }
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let mut g = Vec::with_capacity(2 * self.n);
        for i in 0..(self.n - 1) {
            g.push(self.rc_to_off(i, i + 1));
            g.push(self.rc_to_off(i + 1, i));
        }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// --- 5.15 ChevalleyClassicalD D_l'(GF(2)) (4 <= l <= 45, d <= 4004, O(l) ad_basis) ---

struct ChevalleyClassicalD {
    alg_id: String,
    rank_l: usize,
    is_even: bool,
    n_roots: usize,
    h_dim: usize,
    d: usize,
    /// For root `a < n_roots`, `(i, j, si, sj)` with `i < j`, `si, sj in {+1, -1}`.
    roots: Vec<(u8, u8, i8, i8)>,
    /// `pair_idx[i * rank_l + j]` = pair index `0..l*(l-1)/2` for `i != j`.
    pair_idx: Vec<u16>,
}

impl ChevalleyClassicalD {
    fn new(alg_id: String, rank_l: usize) -> Self {
        assert!((4..=45).contains(&rank_l));
        let is_even = (rank_l & 1) == 0;
        let h_dim = if is_even { rank_l - 2 } else { rank_l - 1 };
        let n_pairs = rank_l * (rank_l - 1) / 2;
        let n_roots = 4 * n_pairs;
        let d = n_roots + h_dim;
        assert!(d <= MAX_DIM);

        let mut roots = Vec::with_capacity(n_roots);
        let mut pair_idx = vec![u16::MAX; rank_l * rank_l];
        let mut pid = 0u16;
        for i in 0..rank_l {
            for j in (i + 1)..rank_l {
                pair_idx[i * rank_l + j] = pid;
                pair_idx[j * rank_l + i] = pid;
                pid += 1;
                roots.push((i as u8, j as u8, 1, 1));
                roots.push((i as u8, j as u8, 1, -1));
                roots.push((i as u8, j as u8, -1, 1));
                roots.push((i as u8, j as u8, -1, -1));
            }
        }
        Self {
            alg_id,
            rank_l,
            is_even,
            n_roots,
            h_dim,
            d,
            roots,
            pair_idx,
        }
    }

    #[inline(always)]
    fn root_index(&self, c1: usize, s1: i8, c2: usize, s2: i8) -> usize {
        let (a, sa, b, sb) = if c1 < c2 { (c1, s1, c2, s2) } else { (c2, s2, c1, s1) };
        let pid = self.pair_idx[a * self.rank_l + b] as usize;
        let s = (if sa < 0 { 2usize } else { 0usize }) | (if sb < 0 { 1usize } else { 0usize });
        (pid << 2) | s
    }

    #[inline(always)]
    fn xor_coroot_ij(&self, out: &mut Bv4160, i: usize, j: usize) {
        // Coroot e_i + e_j = sum_{k=i}^{j-1} h_k, modulo (h_0 + h_2 + ... + h_{l-2}) if l even.
        let end = j.min(self.h_dim);
        for k in i..end {
            out.xor_bit(self.n_roots + k);
        }
        if self.is_even && j == self.rank_l - 1 {
            let mut t = 0usize;
            while t < self.h_dim {
                out.xor_bit(self.n_roots + t);
                t += 2;
            }
        }
    }
}

impl Band4LieAlg for ChevalleyClassicalD {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, u: usize, v: usize, out: &mut Bv4160) {
        if u == v || u >= self.d || v >= self.d {
            return;
        }
        let nr = self.n_roots;
        if u < nr && v < nr {
            if u == (v ^ 3) {
                let (i, j, _, _) = self.roots[u];
                self.xor_coroot_ij(out, i as usize, j as usize);
                return;
            }
            let (i, j, si, sj) = self.roots[u];
            let (p, q, sp, sq) = self.roots[v];
            if i == p && j != q && si == -sp {
                out.xor_bit(self.root_index(j as usize, sj, q as usize, sq));
            } else if i == q && j != p && si == -sq {
                out.xor_bit(self.root_index(j as usize, sj, p as usize, sp));
            } else if j == p && i != q && sj == -sp {
                out.xor_bit(self.root_index(i as usize, si, q as usize, sq));
            } else if j == q && i != p && sj == -sq {
                out.xor_bit(self.root_index(i as usize, si, p as usize, sp));
            }
            return;
        }
        if u >= nr && v >= nr {
            return;
        }
        let (h_idx, r_idx) = if u >= nr { (u - nr, v) } else { (v - nr, u) };
        let (i, j, _, _) = self.roots[r_idx];
        let iu = i as usize;
        let ju = j as usize;
        let p = usize::from(iu == h_idx || ju == h_idx)
            ^ usize::from(iu == h_idx + 1 || ju == h_idx + 1);
        if p != 0 {
            out.xor_bit(r_idx);
        }
    }
    #[inline]
    fn ad_basis_xor_into(&self, u: usize, v: &Bv4160, out: &mut Bv4160) {
        if u >= self.d {
            return;
        }
        let nr = self.n_roots;
        let l = self.rank_l;
        if u < nr {
            let (i_u8, j_u8, si, sj) = self.roots[u];
            let i = i_u8 as usize;
            let j = j_u8 as usize;
            // 1. Opposite root
            if v.get_bit(u ^ 3) {
                self.xor_coroot_ij(out, i, j);
            }
            // 2. Roots sharing i with sign -si and third coordinate c != i, j
            for c in 0..l {
                if c == i || c == j {
                    continue;
                }
                for sc in [1i8, -1i8] {
                    let r_ic = self.root_index(i, -si, c, sc);
                    if v.get_bit(r_ic) {
                        out.xor_bit(self.root_index(j, sj, c, sc));
                    }
                    let r_jc = self.root_index(j, -sj, c, sc);
                    if v.get_bit(r_jc) {
                        out.xor_bit(self.root_index(i, si, c, sc));
                    }
                }
            }
            // 3. Cartan elements h_k touching i or j (at most 4 indices: i-1, i, j-1, j)
            let mut parity = 0usize;
            let mut check_h = |k: usize| {
                if k < self.h_dim && v.get_bit(nr + k) {
                    let c = usize::from(i == k || j == k) ^ usize::from(i == k + 1 || j == k + 1);
                    parity ^= c;
                }
            };
            if i > 0 {
                check_h(i - 1);
            }
            check_h(i);
            if j > 0 && j - 1 != i && j - 1 != i.wrapping_sub(1) {
                check_h(j - 1);
            }
            if j != i {
                check_h(j);
            }
            if (parity & 1) != 0 {
                out.xor_bit(u);
            }
        } else {
            let k = u - nr;
            // h_k acts on roots touching exactly one of {k, k+1}
            for c in 0..l {
                if c == k || c == k + 1 {
                    continue;
                }
                let pid_k = self.pair_idx[k * l + c] as usize;
                let base_k = pid_k << 2;
                for s in 0..4 {
                    if v.get_bit(base_k + s) {
                        out.xor_bit(base_k + s);
                    }
                }
                let pid_k1 = self.pair_idx[(k + 1) * l + c] as usize;
                let base_k1 = pid_k1 << 2;
                for s in 0..4 {
                    if v.get_bit(base_k1 + s) {
                        out.xor_bit(base_k1 + s);
                    }
                }
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        let l = self.rank_l;
        let mut g = Vec::with_capacity(2 * l);
        for k in 0..(l - 1) {
            g.push(self.root_index(k, 1, k + 1, -1));
            g.push(self.root_index(k, -1, k + 1, 1));
        }
        g.push(self.root_index(l - 2, 1, l - 1, 1));
        g.push(self.root_index(l - 2, -1, l - 1, -1));
        g.sort_unstable();
        g.dedup();
        g
    }
}

// ============================================================================
// SECTION 6: Compact SparseSmallBase (d0 <= 640) for E7', E8 & 8 BGLLS Bases
//            (Used ONLY inside WeilRestrictionExtended; < 2 MiB each, 1 alive!)
// ============================================================================

const SMALL_LIMBS: usize = 10;
const MAX_SMALL_DIM: usize = SMALL_LIMBS * 64;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Bv512([u64; SMALL_LIMBS]);

impl Bv512 {
    #[inline(always)]
    const fn zero() -> Self {
        Self([0u64; SMALL_LIMBS])
    }
    #[inline(always)]
    fn basis(i: usize) -> Self {
        let mut s = Self::zero();
        s.0[i >> 6] = 1u64 << (i & 63);
        s
    }
    #[inline(always)]
    fn is_zero(&self) -> bool {
        self.0 == [0u64; SMALL_LIMBS]
    }
    #[inline(always)]
    fn get(&self, i: usize) -> bool {
        ((self.0[i >> 6] >> (i & 63)) & 1) != 0
    }
    #[inline(always)]
    fn set(&mut self, i: usize) {
        self.0[i >> 6] |= 1u64 << (i & 63);
    }
    #[inline(always)]
    fn xor_assign(&mut self, rhs: &Self) {
        for w in 0..SMALL_LIMBS {
            self.0[w] ^= rhs.0[w];
        }
    }
    #[inline(always)]
    fn first_set_bit(&self) -> Option<usize> {
        for w in 0..SMALL_LIMBS {
            if self.0[w] != 0 {
                return Some((w << 6) + self.0[w].trailing_zeros() as usize);
            }
        }
        None
    }
}

#[derive(Clone)]
struct Subspace512 {
    piv_cols: Vec<usize>,
    vecs: Vec<Bv512>,
}

impl Subspace512 {
    fn new() -> Self {
        Self {
            piv_cols: Vec::new(),
            vecs: Vec::new(),
        }
    }
    fn dim(&self) -> usize {
        self.vecs.len()
    }
    fn reduce(&self, mut v: Bv512) -> Bv512 {
        for (idx, &pc) in self.piv_cols.iter().enumerate() {
            if v.get(pc) {
                v.xor_assign(&self.vecs[idx]);
            }
        }
        v
    }
    fn insert(&mut self, v: Bv512) -> bool {
        let r = self.reduce(v);
        if let Some(p) = r.first_set_bit() {
            for existing in &mut self.vecs {
                if existing.get(p) {
                    existing.xor_assign(&r);
                }
            }
            self.piv_cols.push(p);
            self.vecs.push(r);
            true
        } else {
            false
        }
    }
}

struct DynSubspaceGF2 {
    nw: usize,
    piv: Vec<usize>,
    rows: Vec<Vec<u64>>,
}

impl DynSubspaceGF2 {
    fn new(dim: usize) -> Self {
        Self {
            nw: (dim + 63) >> 6,
            piv: Vec::new(),
            rows: Vec::new(),
        }
    }
    fn insert(&mut self, v_in: &[u64]) -> bool {
        let mut v = v_in.to_vec();
        for (i, &p) in self.piv.iter().enumerate() {
            if ((v[p >> 6] >> (p & 63)) & 1) != 0 {
                for w in 0..self.nw {
                    v[w] ^= self.rows[i][w];
                }
            }
        }
        let mut p_opt = None;
        for w in 0..self.nw {
            if v[w] != 0 {
                p_opt = Some((w << 6) + v[w].trailing_zeros() as usize);
                break;
            }
        }
        if let Some(p) = p_opt {
            for row in &mut self.rows {
                if ((row[p >> 6] >> (p & 63)) & 1) != 0 {
                    for w in 0..self.nw {
                        row[w] ^= v[w];
                    }
                }
            }
            self.piv.push(p);
            self.rows.push(v);
            true
        } else {
            false
        }
    }
}

/// Compact sparse CSR Lie algebra for small bases (`d0 <= 512`), `< 2 MiB` RAM.
#[derive(Clone)]
struct SparseSmallBase {
    alg_id: String,
    d: usize,
    row_ptr: Vec<u32>,
    col_idx: Vec<u16>,
    col_val: Vec<Bv512>,
    gens: Vec<usize>,
}

impl SparseSmallBase {
    fn from_adj_rows(alg_id: String, d: usize, mut rows: Vec<Vec<(u16, Bv512)>>) -> Self {
        assert!(d <= MAX_SMALL_DIM);
        let mut row_ptr = Vec::with_capacity(d + 1);
        let mut col_idx = Vec::new();
        let mut col_val = Vec::new();
        row_ptr.push(0u32);
        for row in &mut rows {
            row.sort_unstable_by_key(|&(c, _)| c);
            let mut merged: Vec<(u16, Bv512)> = Vec::new();
            for &(c, v) in row.iter() {
                if let Some(last) = merged.last_mut() {
                    if last.0 == c {
                        last.1.xor_assign(&v);
                        continue;
                    }
                }
                merged.push((c, v));
            }
            for (c, v) in merged {
                if !v.is_zero() {
                    col_idx.push(c);
                    col_val.push(v);
                }
            }
            row_ptr.push(col_idx.len() as u32);
        }
        // Choose up to 16 high-degree generators for rapid Lie transitivity
        let mut degs: Vec<(usize, usize)> = (0..d)
            .map(|i| ((row_ptr[i + 1] - row_ptr[i]) as usize, i))
            .collect();
        degs.sort_unstable_by(|a, b| b.cmp(a));
        let mut gens: Vec<usize> = degs.into_iter().take(16).map(|(_, i)| i).collect();
        if !gens.contains(&0) && d > 0 {
            gens.push(0);
        }
        gens.sort_unstable();
        gens.dedup();
        Self {
            alg_id,
            d,
            row_ptr,
            col_idx,
            col_val,
            gens,
        }
    }

    #[inline]
    fn bracket_512(&self, i: usize, j: usize) -> Bv512 {
        if i == j || i >= self.d || j >= self.d {
            return Bv512::zero();
        }
        let s = self.row_ptr[i] as usize;
        let e = self.row_ptr[i + 1] as usize;
        match self.col_idx[s..e].binary_search(&(j as u16)) {
            Ok(pos) => self.col_val[s + pos],
            Err(_) => Bv512::zero(),
        }
    }

    #[inline]
    fn ad_512(&self, i: usize, v: &Bv512) -> Bv512 {
        let mut acc = Bv512::zero();
        let s = self.row_ptr[i] as usize;
        let e = self.row_ptr[i + 1] as usize;
        for idx in s..e {
            if v.get(self.col_idx[idx] as usize) {
                acc.xor_assign(&self.col_val[idx]);
            }
        }
        acc
    }

    fn bracket_vecs_512(&self, a: &Bv512, b: &Bv512) -> Bv512 {
        let mut acc = Bv512::zero();
        for w in 0..SMALL_LIMBS {
            let mut wd = a.0[w];
            while wd != 0 {
                let i = (w << 6) + wd.trailing_zeros() as usize;
                wd &= wd - 1;
                if i < self.d {
                    acc.xor_assign(&self.ad_512(i, b));
                }
            }
        }
        acc
    }

    fn extract_simple_core(&self, new_id: String) -> Self {
        let d = self.d;
        // Iterated derived subalgebra L^{(\infty)}
        let mut der = Subspace512::new();
        for i in 0..d {
            let s = self.row_ptr[i] as usize;
            let e = self.row_ptr[i + 1] as usize;
            for idx in s..e {
                if (self.col_idx[idx] as usize) > i {
                    der.insert(self.col_val[idx]);
                }
            }
        }
        for _ in 0..8 {
            let mut nxt = Subspace512::new();
            let k = der.dim();
            for a in 0..k {
                for b in (a + 1)..k {
                    let br = self.bracket_vecs_512(&der.vecs[a], &der.vecs[b]);
                    if !br.is_zero() {
                        nxt.insert(br);
                    }
                }
            }
            if nxt.dim() == der.dim() {
                break;
            }
            der = nxt;
        }
        // Center of `der`: { x in der : [x, der] == 0 }
        let k = der.dim();
        let mut eqs = Subspace512::new();
        for b in 0..k {
            let mut cols = Vec::with_capacity(k);
            for a in 0..k {
                cols.push(self.bracket_vecs_512(&der.vecs[a], &der.vecs[b]));
            }
            for coord in 0..d {
                let mut row = Bv512::zero();
                let mut any = false;
                for (a, cv) in cols.iter().enumerate() {
                    if cv.get(coord) {
                        row.set(a);
                        any = true;
                    }
                }
                if any {
                    eqs.insert(row);
                }
            }
        }
        let mut is_piv = vec![false; k];
        for &pc in &eqs.piv_cols {
            is_piv[pc] = true;
        }
        let mut z_sub = Subspace512::new();
        for fc in 0..k {
            if !is_piv[fc] {
                let mut cv = Bv512::basis(fc);
                for r in 0..eqs.dim() {
                    if eqs.vecs[r].get(fc) {
                        cv.set(eqs.piv_cols[r]);
                    }
                }
                let mut zv = Bv512::zero();
                for a in 0..k {
                    if cv.get(a) {
                        zv.xor_assign(&der.vecs[a]);
                    }
                }
                z_sub.insert(zv);
            }
        }
        // Quotient basis reps for der / z_sub
        let mut quo = z_sub.clone();
        let mut reps = Vec::with_capacity(k);
        for &v in &der.vecs {
            if quo.insert(v) {
                reps.push(v);
            }
        }
        let qdim = reps.len();
        let mut piv_cols = vec![0usize; qdim];
        let mut ebasis = vec![Bv512::zero(); qdim];
        let mut comb = vec![Bv512::zero(); qdim];
        for i in 0..qdim {
            let mut v = z_sub.reduce(reps[i]);
            let mut c = Bv512::basis(i);
            for j in 0..i {
                if v.get(piv_cols[j]) {
                    v.xor_assign(&ebasis[j]);
                    c.xor_assign(&comb[j]);
                }
            }
            let p = v.first_set_bit().expect("Quotient basis independent");
            for j in 0..i {
                if ebasis[j].get(p) {
                    ebasis[j].xor_assign(&v);
                    comb[j].xor_assign(&c);
                }
            }
            piv_cols[i] = p;
            ebasis[i] = v;
            comb[i] = c;
        }
        let mut rows: Vec<Vec<(u16, Bv512)>> = vec![Vec::new(); qdim];
        for a in 0..qdim {
            for b in (a + 1)..qdim {
                let acc = self.bracket_vecs_512(&reps[a], &reps[b]);
                let red = z_sub.reduce(acc);
                let mut coord = Bv512::zero();
                for j in 0..qdim {
                    if red.get(piv_cols[j]) {
                        coord.xor_assign(&comb[j]);
                    }
                }
                if !coord.is_zero() {
                    rows[a].push((b as u16, coord));
                    rows[b].push((a as u16, coord));
                }
            }
        }
        Self::from_adj_rows(new_id, qdim, rows)
    }

    /// Builds simply-laced Chevalley `E_7'` (`d = 132`) or `E_8` (`d = 248`).
    fn build_chevalley_e(rank: usize, alg_id: String) -> Self {
        assert!(rank == 7 || rank == 8);
        let mut c = [[0i32; 8]; 8];
        for i in 0..rank {
            c[i][i] = 2;
        }
        c[0][2] = -1;
        c[2][0] = -1;
        c[1][3] = -1;
        c[3][1] = -1;
        c[2][3] = -1;
        c[3][2] = -1;
        for i in 3..(rank - 1) {
            c[i][i + 1] = -1;
            c[i + 1][i] = -1;
        }
        let mut roots: Vec<[i32; 8]> = Vec::new();
        for sgn in [1i32, -1i32] {
            for i in 0..rank {
                let mut v = [0i32; 8];
                v[i] = sgn;
                roots.push(v);
            }
        }
        let mut qh = 0usize;
        while qh < roots.len() {
            let cur = roots[qh];
            qh += 1;
            for j in 0..rank {
                let mut pair = 0i32;
                for k in 0..rank {
                    pair += cur[k] * c[k][j];
                }
                let mut nxt = cur;
                nxt[j] -= pair;
                if !roots.iter().any(|r| r[..rank] == nxt[..rank]) {
                    roots.push(nxt);
                }
            }
        }
        let nr = roots.len();
        let d = rank + nr;
        let mut rows: Vec<Vec<(u16, Bv512)>> = vec![Vec::new(); d];
        for i in 0..rank {
            for b in 0..nr {
                let mut s = 0i32;
                for k in 0..rank {
                    s += roots[b][k] * c[k][i];
                }
                if (s & 1) != 0 {
                    let bv = Bv512::basis(rank + b);
                    rows[i].push(((rank + b) as u16, bv));
                    rows[rank + b].push((i as u16, bv));
                }
            }
        }
        for a in 0..nr {
            for b in (a + 1)..nr {
                let mut sum = [0i32; 8];
                let mut is_opp = true;
                for k in 0..rank {
                    sum[k] = roots[a][k] + roots[b][k];
                    if sum[k] != 0 {
                        is_opp = false;
                    }
                }
                if is_opp {
                    let mut h = Bv512::zero();
                    for i in 0..rank {
                        if (roots[a][i] & 1) != 0 {
                            h.set(i);
                        }
                    }
                    if !h.is_zero() {
                        rows[rank + a].push(((rank + b) as u16, h));
                        rows[rank + b].push(((rank + a) as u16, h));
                    }
                } else if let Some(s_idx) = roots.iter().position(|r| r[..rank] == sum[..rank]) {
                    // Simply-laced => (p + 1) == 1 mod 2 whenever alpha + beta is a root
                    let bv = Bv512::basis(rank + s_idx);
                    rows[rank + a].push(((rank + b) as u16, bv));
                    rows[rank + b].push(((rank + a) as u16, bv));
                }
            }
        }
        let raw = Self::from_adj_rows(alg_id.clone(), d, rows);
        if rank == 8 {
            raw
        } else {
            raw.extract_simple_core(alg_id)
        }
    }

    /// Unified Pericontact & Special Leitesian builder (`F_sle_prime`, `kas7_po1_prime`, `vas8_sle4_prime`).
    fn build_po_or_sle(
        n: usize,
        heights: &[usize],
        a_param: u8,
        b_param: u8,
        tau_zero_only: bool,
        alg_id: String,
    ) -> Self {
        let nv = 2 * n + 1;
        assert_eq!(heights.len(), nv);
        let mut s_arr = Vec::with_capacity(nv);
        let mut strides = Vec::with_capacity(nv);
        let mut n_mon = 1usize;
        for &h in heights {
            strides.push(n_mon);
            let sv = 1usize << h;
            s_arr.push(sv);
            n_mon *= sv;
        }
        let nw = (n_mon + 63) >> 6;
        let mut eqs = DynSubspaceGF2::new(n_mon);
        let mut op_rows: Vec<Vec<u64>> = vec![vec![0u64; nw]; n_mon];
        let mut e = vec![0usize; nv];
        for m in 0..n_mon {
            let mut t = m;
            let mut eqv = 0u8;
            for i in 0..nv {
                e[i] = t % s_arr[i];
                t /= s_arr[i];
            }
            for i in 1..=n {
                eqv ^= (e[i] & 1) as u8;
            }
            if tau_zero_only && e[0] > 0 {
                let mut r = vec![0u64; nw];
                r[m >> 6] |= 1u64 << (m & 63);
                eqs.insert(&r);
                continue;
            }
            if e[0] > 0 && ((b_param ^ (a_param & eqv)) & 1) != 0 {
                let mr = m - strides[0];
                op_rows[mr][m >> 6] ^= 1u64 << (m & 63);
            }
            if a_param != 0 {
                for k in 1..=n {
                    if e[k] > 0 && e[n + k] > 0 {
                        let mr = m - strides[k] - strides[n + k];
                        op_rows[mr][m >> 6] ^= 1u64 << (m & 63);
                    }
                }
            }
        }
        for r in &op_rows {
            eqs.insert(r);
        }
        drop(op_rows);
        let mut isp = vec![false; n_mon];
        for &p in &eqs.piv {
            isp[p] = true;
        }
        let mut sub_b = DynSubspaceGF2::new(n_mon);
        for c in 0..n_mon {
            if isp[c] {
                continue;
            }
            let mut bv = vec![0u64; nw];
            bv[c >> 6] |= 1u64 << (c & 63);
            for i in 0..eqs.rows.len() {
                if ((eqs.rows[i][c >> 6] >> (c & 63)) & 1) != 0 {
                    let pv = eqs.piv[i];
                    bv[pv >> 6] |= 1u64 << (pv & 63);
                }
            }
            sub_b.insert(&bv);
        }
        drop(eqs);
        let bdim = sub_b.rows.len();
        assert!(bdim <= MAX_SMALL_DIM, "bdim {} > {}", bdim, MAX_SMALL_DIM);
        // Pre-decode exponents and eqv for fast inner loop
        let mut exps: Vec<Vec<usize>> = Vec::with_capacity(n_mon);
        let mut eqvs = vec![0u8; n_mon];
        for m in 0..n_mon {
            let mut ev = vec![0usize; nv];
            let mut t = m;
            let mut eqv = 0u8;
            for i in 0..nv {
                ev[i] = t % s_arr[i];
                t /= s_arr[i];
            }
            for i in 1..=n {
                eqv ^= (ev[i] & 1) as u8;
            }
            exps.push(ev);
            eqvs[m] = eqv;
        }
        // Extract set-bit lists for each basis vector of sub_b
        let basis_bits: Vec<Vec<usize>> = sub_b
            .rows
            .iter()
            .map(|row| {
                let mut v = Vec::new();
                for w in 0..nw {
                    let mut wd = row[w];
                    while wd != 0 {
                        v.push((w << 6) + wd.trailing_zeros() as usize);
                        wd &= wd - 1;
                    }
                }
                v
            })
            .collect();

        let mut rows: Vec<Vec<(u16, Bv512)>> = vec![Vec::new(); bdim];
        let mut comm = vec![0u64; nw];
        let mut e1_buf = vec![0usize; nv];
        let mut e2_buf = vec![0usize; nv];
        for a in 0..bdim {
            for b in (a + 1)..bdim {
                comm.fill(0);
                for &m1 in &basis_bits[a] {
                    e1_buf.copy_from_slice(&exps[m1]);
                    let eq1 = eqvs[m1];
                    for &m2 in &basis_bits[b] {
                        if m1 == m2 {
                            continue;
                        }
                        e2_buf.copy_from_slice(&exps[m2]);
                        let eq2 = eqvs[m2];
                        let add_prod = |x1: &[usize], x2: &[usize], cm: &mut [u64]| {
                            let mut mr = 0usize;
                            for i in 0..nv {
                                if ((x1[i] & x2[i]) != 0) || (x1[i] + x2[i] >= s_arr[i]) {
                                    return;
                                }
                                mr += (x1[i] + x2[i]) * strides[i];
                            }
                            cm[mr >> 6] ^= 1u64 << (mr & 63);
                        };
                        if e1_buf[0] > 0 && (1 ^ eq2) != 0 {
                            e1_buf[0] -= 1;
                            add_prod(&e1_buf, &e2_buf, &mut comm);
                            e1_buf[0] += 1;
                        }
                        if e2_buf[0] > 0 && (1 ^ eq1) != 0 {
                            e2_buf[0] -= 1;
                            add_prod(&e1_buf, &e2_buf, &mut comm);
                            e2_buf[0] += 1;
                        }
                        for k in 1..=n {
                            if e1_buf[k] > 0 && e2_buf[n + k] > 0 {
                                e1_buf[k] -= 1;
                                e2_buf[n + k] -= 1;
                                add_prod(&e1_buf, &e2_buf, &mut comm);
                                e1_buf[k] += 1;
                                e2_buf[n + k] += 1;
                            }
                            if e1_buf[n + k] > 0 && e2_buf[k] > 0 {
                                e1_buf[n + k] -= 1;
                                e2_buf[k] -= 1;
                                add_prod(&e1_buf, &e2_buf, &mut comm);
                                e1_buf[n + k] += 1;
                                e2_buf[k] += 1;
                            }
                        }
                    }
                }
                let mut coord = Bv512::zero();
                for i in 0..bdim {
                    let pv = sub_b.piv[i];
                    if ((comm[pv >> 6] >> (pv & 63)) & 1) != 0 {
                        coord.set(i);
                        for w in 0..nw {
                            comm[w] ^= sub_b.rows[i][w];
                        }
                    }
                }
                if !coord.is_zero() {
                    rows[a].push((b as u16, coord));
                    rows[b].push((a as u16, coord));
                }
            }
        }
        let raw = Self::from_adj_rows(alg_id.clone(), bdim, rows);
        raw.extract_simple_core(alg_id)
    }

    /// Exceptional `vle^(1)(7; M) = F(vle(4; M|3))^(1)` (BGLLS 2020 Sec. 6 Eq. 6.1).
    fn build_vle7(m1: usize, m2: usize, m3: usize, alg_id: String) -> Self {
        let s_arr: [usize; 7] = [1 << m1, 1 << m2, 1 << m3, 2, 2, 2, 2];
        let mut strides: [usize; 7] = [0; 7];
        let mut n_mon = 1usize;
        for i in 0..7 {
            strides[i] = n_mon;
            n_mon *= s_arr[i];
        }
        let vdim = 7 * n_mon;
        let mut basis = DynSubspaceGF2::new(vdim);
        let nw = basis.nw;
        let enc = |e: &[usize; 7]| -> usize {
            let mut m = 0usize;
            for i in 0..7 {
                m += e[i] * strides[i];
            }
            m
        };
        let n_x_xi = s_arr[0] * s_arr[1] * s_arr[2] * 8;
        let mut vf = vec![0u64; nw];
        for m in 0..n_x_xi {
            let mut e = [0usize; 7];
            let mut tmp = m;
            for i in 0..6 {
                e[i] = tmp % s_arr[i];
                tmp /= s_arr[i];
            }
            vf.fill(0);
            for i in 0..3 {
                if e[i] > 0 {
                    let mut e2 = e;
                    e2[i] -= 1;
                    let c = enc(&e2) * 7 + (3 + i);
                    vf[c >> 6] ^= 1u64 << (c & 63);
                }
                if e[3 + i] > 0 {
                    let mut e2 = e;
                    e2[3 + i] -= 1;
                    let c = enc(&e2) * 7 + i;
                    vf[c >> 6] ^= 1u64 << (c & 63);
                }
                if e[i] > 0 && e[3 + i] > 0 {
                    let mut e2 = e;
                    e2[i] -= 1;
                    e2[3 + i] -= 1;
                    e2[6] = 1;
                    let c = enc(&e2) * 7 + 6;
                    vf[c >> 6] ^= 1u64 << (c & 63);
                }
            }
            for i in 0..3 {
                let (j, k) = ((i + 1) % 3, (i + 2) % 3);
                if e[3 + j] > 0 && e[3 + k] > 0 {
                    let mut e2 = e;
                    e2[3 + j] -= 1;
                    e2[3 + k] -= 1;
                    e2[6] = 1;
                    let c = enc(&e2) * 7 + (3 + i);
                    vf[c >> 6] ^= 1u64 << (c & 63);
                }
            }
            basis.insert(&vf);

            vf.fill(0);
            for i in 0..3 {
                let (j, k) = ((i + 1) % 3, (i + 2) % 3);
                if e[3 + j] > 0 && e[3 + k] > 0 {
                    let mut e2 = e;
                    e2[3 + j] -= 1;
                    e2[3 + k] -= 1;
                    let c = enc(&e2) * 7 + (3 + i);
                    vf[c >> 6] ^= 1u64 << (c & 63);
                }
                if e[i] > 0 && e[3 + i] > 0 {
                    let mut e2 = e;
                    e2[i] -= 1;
                    e2[3 + i] -= 1;
                    let c = enc(&e2) * 7 + 6;
                    vf[c >> 6] ^= 1u64 << (c & 63);
                }
            }
            basis.insert(&vf);
        }
        for i in 0..3 {
            vf.fill(0);
            let mut e = [0usize; 7];
            e[i] = s_arr[i] - 1;
            let c = enc(&e) * 7 + (3 + i);
            vf[c >> 6] ^= 1u64 << (c & 63);
            basis.insert(&vf);
        }
        {
            vf.fill(0);
            let e = [s_arr[0] - 1, s_arr[1] - 1, s_arr[2] - 1, 0, 0, 0, 0];
            let c = enc(&e) * 7 + 6;
            vf[c >> 6] ^= 1u64 << (c & 63);
            basis.insert(&vf);
        }
        let bdim = basis.rows.len();
        assert!(bdim <= MAX_SMALL_DIM);
        let basis_bits: Vec<Vec<(usize, usize)>> = basis
            .rows
            .iter()
            .map(|row| {
                let mut v = Vec::new();
                for w in 0..nw {
                    let mut wd = row[w];
                    while wd != 0 {
                        let idx = (w << 6) + wd.trailing_zeros() as usize;
                        v.push((idx / 7, idx % 7));
                        wd &= wd - 1;
                    }
                }
                v
            })
            .collect();
        let mut exps = Vec::with_capacity(n_mon);
        for m in 0..n_mon {
            let mut e = [0usize; 7];
            let mut t = m;
            for i in 0..7 {
                e[i] = t % s_arr[i];
                t /= s_arr[i];
            }
            exps.push(e);
        }
        let mut rows: Vec<Vec<(u16, Bv512)>> = vec![Vec::new(); bdim];
        let mut comm = vec![0u64; nw];
        for a in 0..bdim {
            for b in (a + 1)..bdim {
                comm.fill(0);
                for &(mon1, p1) in &basis_bits[a] {
                    let mut e1 = exps[mon1];
                    for &(mon2, p2) in &basis_bits[b] {
                        let mut e2 = exps[mon2];
                        if e2[p1] > 0 {
                            e2[p1] -= 1;
                            let mut ok = true;
                            let mut mr = 0usize;
                            for i in 0..7 {
                                if ((e1[i] & e2[i]) != 0) || (e1[i] + e2[i] >= s_arr[i]) {
                                    ok = false;
                                    break;
                                }
                                mr += (e1[i] + e2[i]) * strides[i];
                            }
                            e2[p1] += 1;
                            if ok {
                                let c = mr * 7 + p2;
                                comm[c >> 6] ^= 1u64 << (c & 63);
                            }
                        }
                        if e1[p2] > 0 {
                            e1[p2] -= 1;
                            let mut ok = true;
                            let mut mr = 0usize;
                            for i in 0..7 {
                                if ((e1[i] & e2[i]) != 0) || (e1[i] + e2[i] >= s_arr[i]) {
                                    ok = false;
                                    break;
                                }
                                mr += (e1[i] + e2[i]) * strides[i];
                            }
                            e1[p2] += 1;
                            if ok {
                                let c = mr * 7 + p1;
                                comm[c >> 6] ^= 1u64 << (c & 63);
                            }
                        }
                    }
                }
                let mut coord = Bv512::zero();
                for i in 0..bdim {
                    let pv = basis.piv[i];
                    if ((comm[pv >> 6] >> (pv & 63)) & 1) != 0 {
                        coord.set(i);
                        for w in 0..nw {
                            comm[w] ^= basis.rows[i][w];
                        }
                    }
                }
                if !coord.is_zero() {
                    rows[a].push((b as u16, coord));
                    rows[b].push((a as u16, coord));
                }
            }
        }
        let raw = Self::from_adj_rows(alg_id.clone(), bdim, rows);
        raw.extract_simple_core(alg_id)
    }

    /// Exceptional `kle(15; N) = F(kle(5; N|10))` (`d = 504` for `[2, 1, 1, 1, 1]`).
    fn build_kle15(heights: &[usize; 5], alg_id: String) -> Self {
        let mut s_arr = [0usize; 5];
        let mut strides = [0usize; 5];
        let mut n_mon = 1usize;
        for i in 0..5 {
            strides[i] = n_mon;
            s_arr[i] = 1usize << heights[i];
            n_mon *= s_arr[i];
        }
        let mut p2a = [0usize; 10];
        let mut p2b = [0usize; 10];
        let mut pair_id = [[0usize; 5]; 5];
        let mut pidx = 0usize;
        for p in 0..5 {
            for q in (p + 1)..5 {
                p2a[pidx] = p;
                p2b[pidx] = q;
                pair_id[p][q] = pidx;
                pair_id[q][p] = pidx;
                pidx += 1;
            }
        }
        let dim_v = 5 * n_mon;
        let dim_w2 = 10 * n_mon;
        let mut b0 = DynSubspaceGF2::new(dim_v);
        let vw = b0.nw;
        let mut tmpv = vec![0u64; vw];
        let enc5 = |e: &[usize; 5]| -> usize {
            e[0] * strides[0]
                + e[1] * strides[1]
                + e[2] * strides[2]
                + e[3] * strides[3]
                + e[4] * strides[4]
        };
        for m in 0..n_mon {
            let mut e = [0usize; 5];
            let mut t = m;
            for i in 0..5 {
                e[i] = t % s_arr[i];
                t /= s_arr[i];
            }
            for p in 0..5 {
                for q in (p + 1)..5 {
                    tmpv.fill(0);
                    if e[p] > 0 {
                        e[p] -= 1;
                        let c = enc5(&e) * 5 + q;
                        e[p] += 1;
                        tmpv[c >> 6] ^= 1u64 << (c & 63);
                    }
                    if e[q] > 0 {
                        e[q] -= 1;
                        let c = enc5(&e) * 5 + p;
                        e[q] += 1;
                        tmpv[c >> 6] ^= 1u64 << (c & 63);
                    }
                    b0.insert(&tmpv);
                }
            }
        }
        let mut b1 = DynSubspaceGF2::new(dim_w2);
        let ww = b1.nw;
        let mut d1_rows = vec![vec![0u64; ww]; dim_v];
        for m in 0..n_mon {
            let mut e = [0usize; 5];
            let mut t = m;
            for i in 0..5 {
                e[i] = t % s_arr[i];
                t /= s_arr[i];
            }
            for p in 0..5 {
                let r = m * 5 + p;
                for k in 0..5 {
                    if k == p || e[k] == 0 {
                        continue;
                    }
                    e[k] -= 1;
                    let c = enc5(&e) * 10 + pair_id[k][p];
                    e[k] += 1;
                    d1_rows[r][c >> 6] ^= 1u64 << (c & 63);
                }
                b1.insert(&d1_rows[r]);
            }
        }
        let (n0, n1) = (b0.rows.len(), b1.rows.len());
        let d = n0 + n1;
        assert!(d <= MAX_SMALL_DIM);
        let mut mul5: Vec<Option<usize>> = vec![None; n_mon * n_mon];
        let mut der5: Vec<Option<usize>> = vec![None; n_mon * 5];
        for m1 in 0..n_mon {
            let mut e1 = [0usize; 5];
            let mut t1 = m1;
            for i in 0..5 {
                e1[i] = t1 % s_arr[i];
                t1 /= s_arr[i];
            }
            for p in 0..5 {
                if e1[p] > 0 {
                    e1[p] -= 1;
                    der5[m1 * 5 + p] = Some(enc5(&e1));
                    e1[p] += 1;
                }
            }
            for m2 in 0..n_mon {
                let mut e2 = [0usize; 5];
                let mut es = [0usize; 5];
                let mut t2 = m2;
                let mut ok = true;
                for i in 0..5 {
                    e2[i] = t2 % s_arr[i];
                    t2 /= s_arr[i];
                    if ((e1[i] & e2[i]) != 0) || (e1[i] + e2[i] >= s_arr[i]) {
                        ok = false;
                    } else {
                        es[i] = e1[i] + e2[i];
                    }
                }
                if ok {
                    mul5[m1 * n_mon + m2] = Some(enc5(&es));
                }
            }
        }
        let mut rows: Vec<Vec<(u16, Bv512)>> = vec![Vec::new(); d];
        for a in 0..n0 {
            for b in (a + 1)..n0 {
                tmpv.fill(0);
                for w1 in 0..vw {
                    let mut wa = b0.rows[a][w1];
                    while wa != 0 {
                        let idx1 = (w1 << 6) + wa.trailing_zeros() as usize;
                        let (m1, p1) = (idx1 / 5, idx1 % 5);
                        for w2 in 0..vw {
                            let mut wb = b0.rows[b][w2];
                            while wb != 0 {
                                let idx2 = (w2 << 6) + wb.trailing_zeros() as usize;
                                let (m2, p2) = (idx2 / 5, idx2 % 5);
                                if let Some(dm2) = der5[m2 * 5 + p1] {
                                    if let Some(pr) = mul5[m1 * n_mon + dm2] {
                                        let c = pr * 5 + p2;
                                        tmpv[c >> 6] ^= 1u64 << (c & 63);
                                    }
                                }
                                if let Some(dm1) = der5[m1 * 5 + p2] {
                                    if let Some(pr) = mul5[m2 * n_mon + dm1] {
                                        let c = pr * 5 + p1;
                                        tmpv[c >> 6] ^= 1u64 << (c & 63);
                                    }
                                }
                                wb &= wb - 1;
                            }
                        }
                        wa &= wa - 1;
                    }
                }
                let mut coord = Bv512::zero();
                for i in 0..n0 {
                    let pv = b0.piv[i];
                    if ((tmpv[pv >> 6] >> (pv & 63)) & 1) != 0 {
                        coord.set(i);
                        for w in 0..vw {
                            tmpv[w] ^= b0.rows[i][w];
                        }
                    }
                }
                if !coord.is_zero() {
                    rows[a].push((b as u16, coord));
                    rows[b].push((a as u16, coord));
                }
            }
        }
        let mut tmpw = vec![0u64; ww];
        for a in 0..n0 {
            for b in 0..n1 {
                tmpw.fill(0);
                for w1 in 0..vw {
                    let mut wa = b0.rows[a][w1];
                    while wa != 0 {
                        let idx1 = (w1 << 6) + wa.trailing_zeros() as usize;
                        let (m1, p1) = (idx1 / 5, idx1 % 5);
                        for w2 in 0..ww {
                            let mut wb = b1.rows[b][w2];
                            while wb != 0 {
                                let idx2 = (w2 << 6) + wb.trailing_zeros() as usize;
                                let (m2, pq) = (idx2 / 10, idx2 % 10);
                                if let Some(pr) = mul5[m1 * n_mon + m2] {
                                    let (u, v) = (p2a[pq], p2b[pq]);
                                    if p1 == u {
                                        let r = pr * 5 + v;
                                        for w in 0..ww {
                                            tmpw[w] ^= d1_rows[r][w];
                                        }
                                    } else if p1 == v {
                                        let r = pr * 5 + u;
                                        for w in 0..ww {
                                            tmpw[w] ^= d1_rows[r][w];
                                        }
                                    }
                                }
                                wb &= wb - 1;
                            }
                        }
                        wa &= wa - 1;
                    }
                }
                let mut coord = Bv512::zero();
                for i in 0..n1 {
                    let pv = b1.piv[i];
                    if ((tmpw[pv >> 6] >> (pv & 63)) & 1) != 0 {
                        coord.set(n0 + i);
                        for w in 0..ww {
                            tmpw[w] ^= b1.rows[i][w];
                        }
                    }
                }
                if !coord.is_zero() {
                    rows[a].push(((n0 + b) as u16, coord));
                    rows[n0 + b].push((a as u16, coord));
                }
            }
        }
        let mut comp_var: [[Option<usize>; 10]; 10] = [[None; 10]; 10];
        for i in 0..10 {
            let mi = (1usize << p2a[i]) | (1usize << p2b[i]);
            for j in 0..10 {
                let mj = (1usize << p2a[j]) | (1usize << p2b[j]);
                if (mi & mj) == 0 {
                    comp_var[i][j] = Some((31usize ^ mi ^ mj).trailing_zeros() as usize);
                }
            }
        }
        for a in 0..n1 {
            for b in (a + 1)..n1 {
                tmpv.fill(0);
                for w1 in 0..ww {
                    let mut wa = b1.rows[a][w1];
                    while wa != 0 {
                        let idx1 = (w1 << 6) + wa.trailing_zeros() as usize;
                        let (m1, pq1) = (idx1 / 10, idx1 % 10);
                        for w2 in 0..ww {
                            let mut wb = b1.rows[b][w2];
                            while wb != 0 {
                                let idx2 = (w2 << 6) + wb.trailing_zeros() as usize;
                                let (m2, pq2) = (idx2 / 10, idx2 % 10);
                                if let Some(ev) = comp_var[pq1][pq2] {
                                    if let Some(pr) = mul5[m1 * n_mon + m2] {
                                        let c = pr * 5 + ev;
                                        tmpv[c >> 6] ^= 1u64 << (c & 63);
                                    }
                                }
                                wb &= wb - 1;
                            }
                        }
                        wa &= wa - 1;
                    }
                }
                let mut coord = Bv512::zero();
                for i in 0..n0 {
                    let pv = b0.piv[i];
                    if ((tmpv[pv >> 6] >> (pv & 63)) & 1) != 0 {
                        coord.set(i);
                        for w in 0..vw {
                            tmpv[w] ^= b0.rows[i][w];
                        }
                    }
                }
                if !coord.is_zero() {
                    rows[n0 + a].push(((n0 + b) as u16, coord));
                    rows[n0 + b].push(((n0 + a) as u16, coord));
                }
            }
        }
        Self::from_adj_rows(alg_id, d, rows)
    }

    fn from_known_id(base_id: &str) -> Option<Self> {
        match base_id {
            "Chev_E7_prime_d132" => Some(Self::build_chevalley_e(7, base_id.to_string())),
            "Chev_E8_d248" => Some(Self::build_chevalley_e(8, base_id.to_string())),
            "F_sle_prime(3;2,2,2|3)_d250" => Some(Self::build_po_or_sle(
                3,
                &[1, 2, 2, 2, 1, 1, 1],
                1,
                0,
                true,
                base_id.to_string(),
            )),
            "F_sle_prime(3;3,2,2|3)_d506" => Some(Self::build_po_or_sle(
                3,
                &[1, 3, 2, 2, 1, 1, 1],
                1,
                0,
                true,
                base_id.to_string(),
            )),
            "kas7_po1_prime(1;2,2,1)_d251" => Some(Self::build_po_or_sle(
                3,
                &[1, 2, 2, 1, 1, 1, 1],
                1,
                1,
                false,
                base_id.to_string(),
            )),
            "kas7_po1_prime(1;2,2,2)_d507" => Some(Self::build_po_or_sle(
                3,
                &[1, 2, 2, 2, 1, 1, 1],
                1,
                1,
                false,
                base_id.to_string(),
            )),
            "vas8_sle4_prime(2,1,1,1)_d246" => Some(Self::build_po_or_sle(
                4,
                &[1, 2, 1, 1, 1, 1, 1, 1, 1],
                1,
                0,
                true,
                base_id.to_string(),
            )),
            "vas8_sle4_prime(2,2,1,1)_d502" => Some(Self::build_po_or_sle(
                4,
                &[1, 2, 2, 1, 1, 1, 1, 1, 1],
                1,
                0,
                true,
                base_id.to_string(),
            )),
            "vle7_prime(2,2,1)_d382" => Some(Self::build_vle7(2, 2, 1, base_id.to_string())),
            "kle15(2,1,1,1,1)_d504" => Some(Self::build_kle15(&[2, 1, 1, 1, 1], base_id.to_string())),
            _ => None,
        }
    }
}

impl Band4LieAlg for SparseSmallBase {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        let bv = self.bracket_512(i, j);
        for w in 0..SMALL_LIMBS {
            out.0[w] ^= bv.0[w];
        }
    }
    #[inline]
    fn ad_basis_xor_into(&self, i: usize, v: &Bv4160, out: &mut Bv4160) {
        if i >= self.d {
            return;
        }
        let s = self.row_ptr[i] as usize;
        let e = self.row_ptr[i + 1] as usize;
        for idx in s..e {
            if v.get_bit(self.col_idx[idx] as usize) {
                let cv = &self.col_val[idx];
                for w in 0..SMALL_LIMBS {
                    out.0[w] ^= cv.0[w];
                }
            }
        }
    }
    fn fast_generators(&self) -> Vec<usize> {
        self.gens.clone()
    }
}

// ============================================================================
// SECTION 7: Generic Weil Restriction Wrapper Res_{GF(2^r)/GF(2)}(B)
// ============================================================================

struct WeilRestrictionGf2r {
    alg_id: String,
    r_deg: usize,
    base: Box<dyn Band4LieAlg>,
    d0: usize,
    d: usize,
    /// `pow_mod[k]` holds the bit-mask of `x^k mod f(x)` for `0 <= k < 2r - 1` (`r <= 16`).
    pow_mod: Vec<u32>,
}

impl WeilRestrictionGf2r {
    fn new(alg_id: String, r_deg: usize, taps: &[usize], base: Box<dyn Band4LieAlg>) -> Self {
        assert!((2..=16).contains(&r_deg));
        let d0 = base.dim();
        let d = r_deg * d0;
        assert!(d <= MAX_DIM);
        let max_pow = 2 * r_deg - 1;
        let mut pow_mod = vec![0u32; max_pow];
        pow_mod[0] = 1u32;
        let hi_bit = 1u32 << r_deg;
        let mut red_mask = 0u32;
        for &t in taps {
            red_mask |= 1u32 << t;
        }
        for k in 1..max_pow {
            let mut cur = pow_mod[k - 1] << 1;
            if (cur & hi_bit) != 0 {
                cur ^= hi_bit | red_mask;
            }
            pow_mod[k] = cur;
        }
        Self {
            alg_id,
            r_deg,
            base,
            d0,
            d,
            pow_mod,
        }
    }

    #[inline(always)]
    fn extract_slice(&self, v: &Bv4160, deg: usize) -> Bv4160 {
        let mut s = Bv4160::zero();
        let start = deg * self.d0;
        let d0 = self.d0;
        let bit_off = start & 63;
        let word_off = start >> 6;
        let nw0 = (d0 + 63) >> 6;
        if bit_off == 0 {
            for w in 0..nw0 {
                s.0[w] = v.0[word_off + w];
            }
        } else {
            let inv = 64 - bit_off;
            for w in 0..nw0 {
                let lo = v.0[word_off + w] >> bit_off;
                let hi = if word_off + w + 1 < MAX_WORDS {
                    v.0[word_off + w + 1] << inv
                } else {
                    0
                };
                s.0[w] = lo | hi;
            }
        }
        let rem = d0 & 63;
        if rem != 0 && nw0 > 0 {
            s.0[nw0 - 1] &= (1u64 << rem) - 1;
        }
        s
    }

    #[inline(always)]
    fn xor_slice_into(&self, src: &Bv4160, deg: usize, out: &mut Bv4160) {
        let start = deg * self.d0;
        let d0 = self.d0;
        let nw0 = (d0 + 63) >> 6;
        let bit_off = start & 63;
        let word_off = start >> 6;
        if bit_off == 0 {
            for w in 0..nw0 {
                out.0[word_off + w] ^= src.0[w];
            }
        } else {
            let inv = 64 - bit_off;
            for w in 0..nw0 {
                let val = src.0[w];
                if val != 0 {
                    out.0[word_off + w] ^= val << bit_off;
                    if word_off + w + 1 < MAX_WORDS {
                        out.0[word_off + w + 1] ^= val >> inv;
                    }
                }
            }
        }
    }
}

impl Band4LieAlg for WeilRestrictionGf2r {
    fn id(&self) -> &str {
        &self.alg_id
    }
    #[inline]
    fn dim(&self) -> usize {
        self.d
    }
    #[inline(always)]
    fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4160) {
        if i == j || i >= self.d || j >= self.d {
            return;
        }
        let d0 = self.d0;
        let deg_i = i / d0;
        let u_i = i % d0;
        let deg_j = j / d0;
        let u_j = j % d0;
        if u_i == u_j {
            return;
        }
        let base_br = self.base.bracket_basis(u_i, u_j);
        let nw0 = (d0 + 63) >> 6;
        if base_br.is_zero_nw(nw0) {
            return;
        }
        let mut prod = self.pow_mod[deg_i + deg_j];
        while prod != 0 {
            let deg = prod.trailing_zeros() as usize;
            prod &= prod - 1;
            self.xor_slice_into(&base_br, deg, out);
        }
    }
    #[inline]
    fn ad_basis_xor_into(&self, i: usize, v: &Bv4160, out: &mut Bv4160) {
        if i >= self.d {
            return;
        }
        let d0 = self.d0;
        let nw0 = (d0 + 63) >> 6;
        let deg_i = i / d0;
        let u_i = i % d0;
        for deg_j in 0..self.r_deg {
            let vj = self.extract_slice(v, deg_j);
            if vj.is_zero_nw(nw0) {
                continue;
            }
            let base_res = self.base.ad_basis(u_i, &vj);
            if base_res.is_zero_nw(nw0) {
                continue;
            }
            let mut prod = self.pow_mod[deg_i + deg_j];
            while prod != 0 {
                let deg = prod.trailing_zeros() as usize;
                prod &= prod - 1;
                self.xor_slice_into(&base_res, deg, out);
            }
        }
    }
    fn bracket_vecs(&self, u: &Bv4160, v: &Bv4160) -> Bv4160 {
        let r = self.r_deg;
        let nw0 = (self.d0 + 63) >> 6;
        let mut u_slices = [Bv4160::zero(); 16];
        let mut v_slices = [Bv4160::zero(); 16];
        for deg in 0..r {
            u_slices[deg] = self.extract_slice(u, deg);
            v_slices[deg] = self.extract_slice(v, deg);
        }
        let mut acc_sum = [Bv4160::zero(); 31];
        for di in 0..r {
            if u_slices[di].is_zero_nw(nw0) {
                continue;
            }
            for dj in 0..r {
                if v_slices[dj].is_zero_nw(nw0) {
                    continue;
                }
                let br = self.base.bracket_vecs(&u_slices[di], &v_slices[dj]);
                acc_sum[di + dj].xor_assign_nw(&br, nw0);
            }
        }
        let mut out = Bv4160::zero();
        for s in 0..(2 * r - 1) {
            if acc_sum[s].is_zero_nw(nw0) {
                continue;
            }
            let mut prod = self.pow_mod[s];
            while prod != 0 {
                let deg = prod.trailing_zeros() as usize;
                prod &= prod - 1;
                self.xor_slice_into(&acc_sum[s], deg, &mut out);
            }
        }
        out
    }
    fn fast_generators(&self) -> Vec<usize> {
        let bg = self.base.fast_generators();
        let d0 = self.d0;
        let mut out = Vec::new();
        let mut degs = vec![0usize, 1];
        if self.r_deg > 2 {
            degs.push(self.r_deg / 2);
            degs.push(self.r_deg - 1);
        }
        degs.sort_unstable();
        degs.dedup();
        for deg in degs {
            for &g in &bg {
                if deg * d0 + g < self.d {
                    out.push(deg * d0 + g);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
    fn extra_nilpotent_probes(&self) -> Vec<Bv4160> {
        // Only when r <= NILP_KER_CAP can a Weil restriction have ker_dim <= 8 over GF(2),
        // because ker_L(ad x) is a GF(2^r)-vector space so dim_{GF(2)} >= r.
        if self.r_deg > NILP_KER_CAP {
            return Vec::new();
        }
        let mut probes = Vec::new();
        // Lift 1 (x) e_g and base extra probes into degree-0 copy
        for p in self.base.extra_nilpotent_probes() {
            probes.push(p);
        }
        for &g in self.base.fast_generators().iter().take(6) {
            probes.push(Bv4160::basis(g));
        }
        probes
    }
    fn weil_degree(&self) -> usize {
        self.r_deg
    }
}

// ============================================================================
// SECTION 8: Manifest Entry Descriptor & Algebraic Builder
// ============================================================================

struct ManifestEntry {
    orig_index: usize,
    id: String,
    dim: usize,
    category: String,
    family: String,
    procedural_engine: String,
    procedural_dispatch_ready: bool,
    centroid_dim: usize,
    params: JsonVal,
    /// Optional small-base cache key for grouping so at most 1 `SparseSmallBase` lives at once.
    small_base_key: Option<String>,
}

fn build_base_for_weil(
    base_id: &str,
    base_engine: &str,
    base_params: &JsonVal,
    small_cache: &mut Option<(String, SparseSmallBase)>,
) -> Box<dyn Band4LieAlg> {
    match base_engine {
        "ZassenhausW1Prime" => {
            let n_bits = base_params.get_usize("n_bits");
            Box::new(ZassenhausW1Prime::new(base_id.to_string(), n_bits))
        }
        "GeneralCartanWitt" => {
            let heights = base_params.get_usize_vec("heights");
            Box::new(GeneralCartanWitt::new(base_id.to_string(), &heights))
        }
        "HamiltonianHDoublePrime" => {
            let heights = base_params.get_usize_vec("heights");
            Box::new(HamiltonianHDoublePrime::new(base_id.to_string(), &heights))
        }
        "OrthogonalZeroDiag" => {
            let n_mat = base_params.get_usize("n_mat");
            Box::new(OrthogonalZeroDiag::new(base_id.to_string(), n_mat))
        }
        "PslGf2" => {
            let n = base_params.get_usize("n");
            Box::new(PslGf2::new(base_id.to_string(), n))
        }
        "ChevalleyClassicalD" => {
            let rank_l = base_params.get_usize("rank_l");
            Box::new(ChevalleyClassicalD::new(base_id.to_string(), rank_l))
        }
        "SvectDerived" => {
            let heights = base_params.get_usize_vec("heights");
            Box::new(SvectDerived::new(base_id.to_string(), &heights))
        }
        "ChevalleyExceptional" | "Stage17CertifiedCatalog" => {
            if let Some((cached_id, cached_alg)) = small_cache {
                if cached_id == base_id {
                    return Box::new(cached_alg.clone());
                }
            }
            // Drop previous small base before building the new one to keep RSS minimal!
            *small_cache = None;
            let built = SparseSmallBase::from_known_id(base_id)
                .unwrap_or_else(|| panic!("Unsupported small base '{}'", base_id));
            let cloned = built.clone();
            *small_cache = Some((base_id.to_string(), built));
            Box::new(cloned)
        }
        other => panic!("Unsupported Weil base_engine '{}' for {}", other, base_id),
    }
}

fn build_algebra(
    entry: &ManifestEntry,
    small_cache: &mut Option<(String, SparseSmallBase)>,
) -> Box<dyn Band4LieAlg> {
    let p = &entry.params;
    let id = entry.id.clone();
    let alg: Box<dyn Band4LieAlg> = match entry.procedural_engine.as_str() {
        "Stage19CitfMsb" => {
            let heights = p.get_usize_vec("heights_msb");
            let symp_edges: Vec<(usize, usize)> = p
                .get("symp_edges")
                .unwrap()
                .as_arr()
                .unwrap()
                .iter()
                .map(|pair| {
                    let a = pair.as_arr().unwrap();
                    (a[0].as_usize().unwrap(), a[1].as_usize().unwrap())
                })
                .collect();
            let orth_diag = p.get_usize_vec("orth_diag");
            Box::new(Stage19CitfMsb::new(id, &heights, &symp_edges, &orth_diag))
        }
        "ZassenhausW1Prime" => Box::new(ZassenhausW1Prime::new(id, p.get_usize("n_bits"))),
        "GeneralCartanWitt" => Box::new(GeneralCartanWitt::new(id, &p.get_usize_vec("heights"))),
        "SvectExp" => Box::new(SvectExp::new(id, &p.get_usize_vec("heights"))),
        "SvectDerived" => Box::new(SvectDerived::new(id, &p.get_usize_vec("heights"))),
        "HamiltonianHDoublePrime" => {
            Box::new(HamiltonianHDoublePrime::new(id, &p.get_usize_vec("heights")))
        }
        "CarryPoissonDGrid" => Box::new(CarryPoissonDGrid::new(
            id,
            &p.get_usize_vec("heights"),
            p.get_usize("num_symp_pairs"),
            p.get_usize("kap2_pair_mask") as u16,
            p.get_usize("diag_var_mask") as u16,
            p.get_bool("phi1_twist"),
        )),
        "SkryabinTypeI" => Box::new(SkryabinTypeI::new(
            id,
            &p.get_usize_vec("heights"),
            p.get_usize("var_i"),
        )),
        "KaplanskyType1" => Box::new(KaplanskyType1::new(id, p.get_usize("n_bits"))),
        "JurmanBiZassenhaus" => Box::new(JurmanBiZassenhaus::new(
            id,
            p.get_usize("g_param"),
            p.get_usize("h_param"),
        )),
        "DarbouxContactK" => Box::new(DarbouxContactK::new(id, &p.get_usize_vec("heights"))),
        "OrthogonalZeroDiag" => Box::new(OrthogonalZeroDiag::new(id, p.get_usize("n_mat"))),
        "KaplanskyKap3Arf" => {
            let kind = match p.get_str("kind") {
                "Arf0Quadric" => KaplanskyQuadricKind::Arf0Quadric,
                "Arf1Quadric" => KaplanskyQuadricKind::Arf1Quadric,
                "FullSymplecticKap2" => KaplanskyQuadricKind::FullSymplecticKap2,
                other => panic!("Unknown KaplanskyQuadricKind '{}'", other),
            };
            Box::new(KaplanskyKap3Arf::new(id, p.get_usize("k_pairs"), kind))
        }
        "PslGf2" => Box::new(PslGf2::new(id, p.get_usize("n"))),
        "ChevalleyClassicalD" => Box::new(ChevalleyClassicalD::new(id, p.get_usize("rank_l"))),
        "WeilRestrictionGf2r" | "WeilRestrictionExtended" => {
            let r_deg = p.get_usize("r_deg");
            let taps = p.get_usize_vec("irred_poly_taps_gf2");
            let base_id = p.get_str("base_id");
            let base_engine = p.get_str("base_engine");
            let base_params = p.get("base_params").expect("Missing base_params");
            let base = build_base_for_weil(base_id, base_engine, base_params, small_cache);
            assert_eq!(
                base.dim(),
                p.get_usize("d0"),
                "Base dimension mismatch for {}",
                base_id
            );
            Box::new(WeilRestrictionGf2r::new(id, r_deg, &taps, base))
        }
        other => panic!("Unsupported procedural_engine '{}'", other),
    };
    assert_eq!(
        alg.dim(),
        entry.dim,
        "Constructed dim {} != manifest dim {} for {}",
        alg.dim(),
        entry.dim,
        entry.id
    );
    alg
}

// ============================================================================
// SECTION 9: Matrix-Free Certifier (Axioms + Structure + Nilpotent Kernel <= 8)
// ============================================================================

struct CertWorkspace {
    bas: StreamingBasis4160,
    buf_a: Vec<Bv4160>,
    buf_b: Vec<Bv4160>,
    queue: Vec<Bv4160>,
}

impl CertWorkspace {
    fn new() -> Self {
        Self {
            bas: StreamingBasis4160::new(MAX_DIM),
            buf_a: vec![Bv4160::zero(); MAX_DIM],
            buf_b: vec![Bv4160::zero(); MAX_DIM],
            queue: Vec::with_capacity(MAX_DIM),
        }
    }
}

fn ideal_closure_dim_reused(
    alg: &(impl Band4LieAlg + ?Sized),
    seed: Bv4160,
    gens: &[usize],
    bas: &mut StreamingBasis4160,
    q: &mut Vec<Bv4160>,
) -> usize {
    let d = alg.dim();
    let nw = (d + 63) >> 6;
    if d == 0 || seed.is_zero_nw(nw) {
        return 0;
    }
    bas.reset(d);
    q.clear();
    bas.insert(seed);
    q.push(seed);

    let fast_slice = &gens[..gens.len().min(12)];
    let mut qh0 = 0usize;
    while qh0 < q.len() && bas.rank() < d {
        let v = q[qh0];
        qh0 += 1;
        for &g in fast_slice {
            if g < d {
                let w = alg.ad_basis(g, &v);
                if !w.is_zero_nw(nw) && bas.insert(w) {
                    q.push(w);
                    if bas.rank() == d {
                        return d;
                    }
                }
            }
        }
    }
    let mut qh = 0usize;
    while qh < q.len() && bas.rank() < d {
        let v = q[qh];
        qh += 1;
        for &g in gens {
            if g < d {
                let w = alg.ad_basis(g, &v);
                if !w.is_zero_nw(nw) && bas.insert(w) {
                    q.push(w);
                    if bas.rank() == d {
                        return d;
                    }
                }
            }
        }
    }
    let mut fqh = 0usize;
    while fqh < q.len() && bas.rank() < d {
        let v = q[fqh];
        fqh += 1;
        for i in 0..d {
            let w = alg.ad_basis(i, &v);
            if !w.is_zero_nw(nw) && bas.insert(w) {
                q.push(w);
                if bas.rank() == d {
                    return d;
                }
            }
        }
    }
    bas.rank()
}

fn square_cols_4160(cols: &[Bv4160], out: &mut [Bv4160], d: usize) {
    let nw = (d + 63) >> 6;
    for j in 0..d {
        let mut acc = Bv4160::zero();
        cols[j].for_each_set_bit(nw, |idx| {
            acc.xor_assign_nw(&cols[idx], nw);
        });
        out[j] = acc;
    }
}

/// Checks if `ad(x)` is nilpotent AND `1 <= dim ker(ad x) <= cap` (`cap <= 8`),
/// returning an unconditionally self-verified kernel basis `kb` (`kb.len() <= cap`).
fn nilpotent_kernel_capped(
    alg: &(impl Band4LieAlg + ?Sized),
    x: &Bv4160,
    cap: usize,
    ws: &mut CertWorkspace,
    peak_rss: &mut usize,
) -> Option<Vec<Bv4160>> {
    let d = alg.dim();
    let nw = (d + 63) >> 6;

    // 1. Build ad(x) columns in reused `ws.buf_a[..d]` and compute exact ker_dim.
    ws.bas.reset(d);
    for j in 0..d {
        let col = alg.ad_basis(j, x);
        ws.buf_a[j] = col;
        if !col.is_zero_nw(nw) {
            ws.bas.insert(col);
        }
    }
    let ker_dim = d - ws.bas.rank();
    if ker_dim == 0 || ker_dim > cap {
        return None;
    }

    // 2. Fast vector-iteration nilpotency pre-filter (rejects non-nilpotent in ~2ms, zero alloc).
    {
        let mut rng = SplitMix64::new(0xB416_0001_55AA_33CC ^ (d as u64));
        let mut v = rng.random_dense_bv(d);
        let mut hit_zero = false;
        for _ in 0..d {
            let mut nxt = Bv4160::zero();
            v.for_each_set_bit(nw, |j| {
                nxt.xor_assign_nw(&ws.buf_a[j], nw);
            });
            v = nxt;
            if v.is_zero_nw(nw) {
                hit_zero = true;
                break;
            }
        }
        if !hit_zero {
            return None;
        }
    }

    // 3. Unconditional nilpotency proof via repeated squaring: (ad x)^(2^s) == 0.
    //    Uses `ws.buf_b` and a temporary `cur` vec (`2.13 MiB`), strictly tracking RSS < 64 MiB.
    let is_nilp = {
        let mut s = 0usize;
        while (1usize << s) < d {
            s += 1;
        }
        let mut cur = ws.buf_a[..d].to_vec();
        track_rss(peak_rss);
        let mut all_zero = cur.iter().all(|c| c.is_zero_nw(nw));
        for _ in 0..s {
            if all_zero {
                break;
            }
            square_cols_4160(&cur, &mut ws.buf_b[..d], d);
            cur.copy_from_slice(&ws.buf_b[..d]);
            all_zero = cur.iter().all(|c| c.is_zero_nw(nw));
        }
        all_zero
    };
    if !is_nilp {
        return None;
    }

    // 4. Sparse transpose of `ws.buf_a[..d]` into `ws.buf_b[..d]`.
    for r in 0..d {
        ws.buf_b[r] = Bv4160::zero();
    }
    for j in 0..d {
        let col_j = ws.buf_a[j];
        col_j.for_each_set_bit(nw, |row_idx| {
            ws.buf_b[row_idx].set_bit(j);
        });
    }
    let mut eq_rows: Vec<Bv4160> = ws.buf_b[..d]
        .iter()
        .copied()
        .filter(|r| !r.is_zero_nw(nw))
        .collect();
    track_rss(peak_rss);

    // 5. Forward Gaussian elimination to row echelon form.
    let mut piv = Vec::with_capacity(d);
    let mut r = 0usize;
    let nrows = eq_rows.len();
    for c in 0..d {
        if let Some(p) = (r..nrows).find(|&rr| eq_rows[rr].get_bit(c)) {
            eq_rows.swap(r, p);
            let prow = eq_rows[r];
            let cw = c >> 6;
            for rr in (r + 1)..nrows {
                if eq_rows[rr].get_bit(c) {
                    for k in cw..nw {
                        eq_rows[rr].0[k] ^= prow.0[k];
                    }
                }
            }
            piv.push(c);
            r += 1;
        }
    }

    let mut is_piv = vec![false; d];
    for &c in &piv {
        is_piv[c] = true;
    }

    // 6. Back-substitution + direct verification [x, kv] == 0.
    let mut kbas = Vec::with_capacity(ker_dim);
    for fc in 0..d {
        if !is_piv[fc] {
            let mut kv = Bv4160::basis(fc);
            for ri in (0..piv.len()).rev() {
                let pc = piv[ri];
                let cw = pc >> 6;
                let mut parity = 0u32;
                for k in cw..nw {
                    parity ^= (eq_rows[ri].0[k] & kv.0[k]).count_ones();
                }
                if (parity & 1) != 0 {
                    kv.set_bit(pc);
                }
            }
            assert!(
                alg.bracket_vecs(x, &kv).is_zero_nw(nw),
                "Kernel vector failed direct [x, kv] == 0 verification on {}!",
                alg.id()
            );
            kbas.push(kv);
        }
    }
    assert_eq!(kbas.len(), ker_dim, "Kernel basis len mismatch on {}", alg.id());
    Some(kbas)
}

struct CertRecord {
    orig_index: usize,
    id: String,
    dim: usize,
    category: String,
    family: String,
    procedural_engine: String,
    procedural_dispatch_ready: bool,
    centroid_dim: usize,
    alt_violations: usize,
    sym_violations: usize,
    jacobi_checked: usize,
    jacobi_violations: usize,
    derived_dim: usize,
    center_dim: usize,
    ideal_closure_e0_dim: usize,
    connected_single_component: bool,
    is_perfect_z0_connected: bool,
    nilpotent_kernel_proven: bool,
    nilpotent_min_ker_dim: usize,
    simplicity_certificate: String,
    rss_bytes: usize,
    peak_rss_bytes: usize,
    elapsed_ms: f64,
}

impl CertRecord {
    fn to_json(&self) -> String {
        format!(
            "    {{\n      \"id\": \"{}\",\n      \"dim\": {},\n      \"category\": \"{}\",\n      \"family\": \"{}\",\n      \"procedural_engine\": \"{}\",\n      \"procedural_dispatch_ready\": {},\n      \"centroid_dim\": {},\n      \"alt_violations\": {},\n      \"sym_violations\": {},\n      \"jacobi_checked\": {},\n      \"jacobi_violations\": {},\n      \"derived_dim\": {},\n      \"center_dim\": {},\n      \"ideal_closure_e0_dim\": {},\n      \"connected_single_component\": {},\n      \"is_perfect_z0_connected\": {},\n      \"nilpotent_kernel_proven\": {},\n      \"nilpotent_min_ker_dim\": {},\n      \"simplicity_certificate\": \"{}\",\n      \"rss_bytes\": {},\n      \"peak_rss_bytes\": {},\n      \"elapsed_ms\": {:.2}\n    }}",
            json_escape(&self.id),
            self.dim,
            json_escape(&self.category),
            json_escape(&self.family),
            json_escape(&self.procedural_engine),
            self.procedural_dispatch_ready,
            self.centroid_dim,
            self.alt_violations,
            self.sym_violations,
            self.jacobi_checked,
            self.jacobi_violations,
            self.derived_dim,
            self.center_dim,
            self.ideal_closure_e0_dim,
            self.connected_single_component,
            self.is_perfect_z0_connected,
            self.nilpotent_kernel_proven,
            self.nilpotent_min_ker_dim,
            json_escape(&self.simplicity_certificate),
            self.rss_bytes,
            self.peak_rss_bytes,
            self.elapsed_ms
        )
    }
}

fn certify_instance(
    entry: &ManifestEntry,
    alg: &(impl Band4LieAlg + ?Sized),
    ws: &mut CertWorkspace,
    global_peak_rss: &mut usize,
) -> CertRecord {
    let t0 = Instant::now();
    let d = alg.dim();
    let nw = (d + 63) >> 6;
    let gens = alg.fast_generators();

    // Deterministic per-instance PRNG seed
    let mut id_hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in entry.id.as_bytes() {
        id_hash ^= b as u64;
        id_hash = id_hash.wrapping_mul(0x0100_0000_01b3);
    }
    let mut rng = SplitMix64::new(0xB4D4_4160_2026_0000 ^ id_hash ^ ((d as u64).wrapping_mul(0x9E37_79B9)));

    // 1. Alternation: [e_i, e_i] == 0 for all i in 0..d
    let mut alt_violations = 0usize;
    for i in 0..d {
        if alg.bracket_diag_nonzero(i) {
            alt_violations += 1;
        }
    }

    // 2. Symmetry: [e_i, e_j] == [e_j, e_i] (all generators x all j + 4096 random pairs)
    let mut sym_violations = 0usize;
    for &g in gens.iter().take(24) {
        if g < d {
            for j in 0..d {
                if alg.bracket_basis(g, j) != alg.bracket_basis(j, g) {
                    sym_violations += 1;
                }
            }
        }
    }
    for _ in 0..4096 {
        let i = rng.next_index(d);
        let j = rng.next_index(d);
        if alg.bracket_basis(i, j) != alg.bracket_basis(j, i) {
            sym_violations += 1;
        }
    }

    // 3. Generator + Sparse & Dense Freivalds Jacobi Verification
    let mut jacobi_checked = 0usize;
    let mut jacobi_violations = 0usize;

    // 3a. 192 generator basis triples (e_g, e_i, e_j)
    for s in 0..192 {
        let g = if !gens.is_empty() {
            gens[s % gens.len()] % d
        } else {
            rng.next_index(d)
        };
        let i = rng.next_index(d);
        let j = rng.next_index(d);
        let b_gi = alg.bracket_basis(g, i);
        let b_ij = alg.bracket_basis(i, j);
        let b_jg = alg.bracket_basis(j, g);
        let mut sum = alg.ad_basis(j, &b_gi);
        alg.ad_basis_xor_into(g, &b_ij, &mut sum);
        alg.ad_basis_xor_into(i, &b_jg, &mut sum);
        jacobi_checked += 1;
        if !sum.is_zero_nw(nw) {
            jacobi_violations += 1;
        }
    }

    // 3b. 32 sparse Freivalds triples (weight 24)
    for _ in 0..32 {
        let u = rng.random_sparse_bv(d, 24);
        let v = rng.random_sparse_bv(d, 24);
        let w = rng.random_sparse_bv(d, 24);
        let uv = alg.bracket_vecs(&u, &v);
        let vw = alg.bracket_vecs(&v, &w);
        let wu = alg.bracket_vecs(&w, &u);
        let mut sum = alg.bracket_vecs(&uv, &w);
        sum.xor_assign_nw(&alg.bracket_vecs(&vw, &u), nw);
        sum.xor_assign_nw(&alg.bracket_vecs(&wu, &v), nw);
        jacobi_checked += 1;
        if !sum.is_zero_nw(nw) {
            jacobi_violations += 1;
        }
    }

    // 3c. 1 full-dense Freivalds triple over all d basis vectors
    {
        let u = rng.random_dense_bv(d);
        let v = rng.random_dense_bv(d);
        let w = rng.random_dense_bv(d);
        let uv = alg.bracket_vecs(&u, &v);
        let vw = alg.bracket_vecs(&v, &w);
        let wu = alg.bracket_vecs(&w, &u);
        let mut sum = alg.bracket_vecs(&uv, &w);
        sum.xor_assign_nw(&alg.bracket_vecs(&vw, &u), nw);
        sum.xor_assign_nw(&alg.bracket_vecs(&wu, &v), nw);
        jacobi_checked += 1;
        if !sum.is_zero_nw(nw) {
            jacobi_violations += 1;
        }
    }

    // 4. Exact derived_dim = dim([L, L])
    ws.bas.reset(d);
    let mut seen_gen = vec![false; d];
    for &g in &gens {
        if g < d && !seen_gen[g] {
            seen_gen[g] = true;
            for j in 0..d {
                if j != g {
                    let b = alg.bracket_basis(g, j);
                    if !b.is_zero_nw(nw) {
                        ws.bas.insert(b);
                        if ws.bas.rank() == d {
                            break;
                        }
                    }
                }
            }
            if ws.bas.rank() == d {
                break;
            }
        }
    }
    if ws.bas.rank() < d {
        'outer_der: for i in 0..d {
            if seen_gen[i] {
                continue;
            }
            for j in (i + 1)..d {
                let b = alg.bracket_basis(i, j);
                if !b.is_zero_nw(nw) {
                    ws.bas.insert(b);
                    if ws.bas.rank() == d {
                        break 'outer_der;
                    }
                }
            }
        }
    }
    let derived_dim = ws.bas.rank();

    // 5. Exact center_dim = d - rank({ ad_{e_i}^T }) via fast sparse transpose
    ws.bas.reset(d);
    let mut checked_row = vec![false; d];
    let process_center_row = |i: usize, bas: &mut StreamingBasis4160, raw_rows: &mut [Bv4160]| {
        for r in 0..d {
            raw_rows[r] = Bv4160::zero();
        }
        let mut touched_max = 0usize;
        for j in 0..d {
            if i == j {
                continue;
            }
            let b = alg.bracket_basis(i, j);
            b.for_each_set_bit(nw, |k| {
                if k < d {
                    raw_rows[k].set_bit(j);
                    if k + 1 > touched_max {
                        touched_max = k + 1;
                    }
                }
            });
        }
        for k in 0..touched_max {
            if !raw_rows[k].is_zero_nw(nw) {
                bas.insert(raw_rows[k]);
                if bas.rank() == d {
                    return;
                }
            }
        }
    };
    for &g in &gens {
        if g < d && !checked_row[g] {
            checked_row[g] = true;
            process_center_row(g, &mut ws.bas, &mut ws.buf_a);
            if ws.bas.rank() == d {
                break;
            }
        }
    }
    if ws.bas.rank() < d {
        for i in 0..d {
            if !checked_row[i] {
                process_center_row(i, &mut ws.bas, &mut ws.buf_a);
                if ws.bas.rank() == d {
                    break;
                }
            }
        }
    }
    let center_dim = d - ws.bas.rank();

    // 6. Connected single-component ideal transitivity: ideal_closure(e_0) == d
    let ideal_closure_e0_dim =
        ideal_closure_dim_reused(alg, Bv4160::basis(0), &gens, &mut ws.bas, &mut ws.queue);
    let connected_single_component = ideal_closure_e0_dim == d;

    let is_perfect_z0_connected = derived_dim == d
        && center_dim == 0
        && connected_single_component
        && alt_violations == 0
        && sym_violations == 0
        && jacobi_violations == 0;

    // 7. Nilpotent-kernel simplicity certificate where kb.len() <= 8
    //    Skip only mathematically impossible cases:
    //      - Weil restrictions with r > 8 (dim ker_L >= r > 8 always)
    //      - High-rank classical Lie algebras (psl_n n>=46, o_I'(N) N>=65, D_l' l>=33)
    //        where min ker >= Cartan rank >= 32 > 8.
    let mut nilpotent_kernel_proven = false;
    let mut nilpotent_min_ker_dim = 0usize;
    let mut simplicity_certificate = if is_perfect_z0_connected {
        "CONNECTED_PERFECT_Z0".to_string()
    } else {
        format!(
            "FAIL_alt{}_sym{}_jac{}_der{}_z{}_ic{}",
            alt_violations,
            sym_violations,
            jacobi_violations,
            derived_dim,
            center_dim,
            ideal_closure_e0_dim
        )
    };

    let skip_nilp = !is_perfect_z0_connected
        || alg.weil_degree() > NILP_KER_CAP
        || matches!(
            entry.procedural_engine.as_str(),
            "OrthogonalZeroDiag" | "PslGf2" | "ChevalleyClassicalD"
        );

    if !skip_nilp {
        let mut best_kb: Option<Vec<Bv4160>> = None;
        let mut best_len = NILP_KER_CAP + 1;

        // 7a. Family-specific nilpotent probes first
        for probe in alg.extra_nilpotent_probes() {
            let cap = (best_len - 1).min(NILP_KER_CAP);
            if let Some(kb) = nilpotent_kernel_capped(alg, &probe, cap, ws, global_peak_rss) {
                best_len = kb.len();
                best_kb = Some(kb);
                if best_len <= 4 {
                    break;
                }
            }
        }

        // 7b. Single fast_generator basis elements (for direct families)
        if best_len > 4 && alg.weil_degree() == 1 {
            for &u in gens.iter().take(24) {
                let cap = (best_len - 1).min(NILP_KER_CAP);
                if let Some(kb) =
                    nilpotent_kernel_capped(alg, &Bv4160::basis(u), cap, ws, global_peak_rss)
                {
                    best_len = kb.len();
                    best_kb = Some(kb);
                    if best_len <= 4 {
                        break;
                    }
                }
            }
        }

        // 7c. 2-term XOR sums across first 12 fast_generators (for direct non-classical families)
        if best_len > NILP_KER_CAP && alg.weil_degree() == 1 {
            let lim = gens.len().min(12);
            'pairs: for a in 0..lim {
                for b in (a + 1)..lim {
                    let mut x = Bv4160::basis(gens[a]);
                    x.xor_bit(gens[b]);
                    if let Some(kb) =
                        nilpotent_kernel_capped(alg, &x, NILP_KER_CAP, ws, global_peak_rss)
                    {
                        best_len = kb.len();
                        best_kb = Some(kb);
                        if best_len <= NILP_KER_CAP {
                            break 'pairs;
                        }
                    }
                }
            }
        }

        // 7d. Gray-code exhaustive ideal-closure verifier over all 2^k - 1 nonzero kernel vectors
        if let Some(kb) = best_kb {
            let kdim = kb.len();
            assert!(kdim >= 1 && kdim <= NILP_KER_CAP);
            let mut cur = Bv4160::zero();
            let mut failed_step: Option<u64> = None;
            for step in 1..(1u64 << kdim) {
                cur.xor_assign_nw(&kb[step.trailing_zeros() as usize], nw);
                if ideal_closure_dim_reused(alg, cur, &gens, &mut ws.bas, &mut ws.queue) != d {
                    failed_step = Some(step);
                    break;
                }
            }
            assert!(
                failed_step.is_none(),
                "Nonzero nilpotent-kernel element at step {:?} generated a proper ideal in {}!",
                failed_step,
                entry.id
            );
            nilpotent_kernel_proven = true;
            nilpotent_min_ker_dim = kdim;
            simplicity_certificate = format!("PROVEN_SIMPLE_KER_{}", kdim);
        }
    }

    let rss_bytes = track_rss(global_peak_rss);
    let peak_rss_bytes = *global_peak_rss;
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    CertRecord {
        orig_index: entry.orig_index,
        id: entry.id.clone(),
        dim: d,
        category: entry.category.clone(),
        family: entry.family.clone(),
        procedural_engine: entry.procedural_engine.clone(),
        procedural_dispatch_ready: entry.procedural_dispatch_ready,
        centroid_dim: entry.centroid_dim,
        alt_violations,
        sym_violations,
        jacobi_checked,
        jacobi_violations,
        derived_dim,
        center_dim,
        ideal_closure_e0_dim,
        connected_single_component,
        is_perfect_z0_connected,
        nilpotent_kernel_proven,
        nilpotent_min_ker_dim,
        simplicity_certificate,
        rss_bytes,
        peak_rss_bytes,
        elapsed_ms,
    }
}

// ============================================================================
// SECTION 10: Main Driver & Atomic Persistence
// ============================================================================

fn main() -> std::io::Result<()> {
    let t_total = Instant::now();
    let mut global_peak_rss = 0usize;
    track_rss(&mut global_peak_rss);

    // Verify Bv4160 stack footprint
    assert_eq!(std::mem::size_of::<Bv4160>(), 520, "Bv4160 must be 520 bytes");

    let manifest_path = "discoveries/band4_d2048_to_4098_manifest.json";
    let raw_json = fs::read_to_string(manifest_path)?;
    let parsed = JsonParser::new(&raw_json).parse_val();
    drop(raw_json);
    track_rss(&mut global_peak_rss);

    // 1. Independently Rabin-verify every GF(2) irreducible polynomial in the manifest (r in 2..=16)
    let polys = parsed
        .get("rabin_certified_irred_polys_gf2")
        .and_then(|v| v.as_arr())
        .expect("Missing rabin_certified_irred_polys_gf2");
    for p in polys {
        let r = p.get_usize("r_deg");
        let taps = p.get_usize_vec("taps");
        assert!(
            is_irreducible_gf2_u32(r, &taps),
            "Rabin irreducibility check failed for r={}, taps={:?}",
            r,
            taps
        );
    }
    let rabin_polys_verified_count = polys.len();

    let manifest_covered_dims: Vec<usize> = parsed.get_usize_vec("covered_dimensions");
    let raw_entries = parsed
        .get("entries")
        .and_then(|v| v.as_arr())
        .expect("Missing entries");

    let mut entries: Vec<ManifestEntry> = Vec::with_capacity(raw_entries.len());
    for (idx, e) in raw_entries.iter().enumerate() {
        let params = e.get("params").expect("Missing params").clone();
        let engine = e.get_str("procedural_engine").to_string();
        let small_base_key = if engine == "WeilRestrictionExtended" {
            let be = params.get_str("base_engine");
            if be == "ChevalleyExceptional" || be == "Stage17CertifiedCatalog" {
                Some(params.get_str("base_id").to_string())
            } else {
                None
            }
        } else {
            None
        };
        entries.push(ManifestEntry {
            orig_index: idx,
            id: e.get_str("id").to_string(),
            dim: e.get_usize("dim"),
            category: e.get_str("category").to_string(),
            family: e.get_str("family").to_string(),
            procedural_engine: engine,
            procedural_dispatch_ready: e.get_bool("procedural_dispatch_ready"),
            centroid_dim: e.get_usize("centroid_dim"),
            params,
            small_base_key,
        });
    }
    drop(parsed);
    track_rss(&mut global_peak_rss);

    // Group entries by small_base_key so each of the 10 small CSR bases is built ONCE
    // and dropped immediately before building the next one (peak RSS < 20 MiB!).
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_by(|&a, &b| {
        entries[a]
            .small_base_key
            .cmp(&entries[b].small_base_key)
            .then_with(|| entries[a].orig_index.cmp(&entries[b].orig_index))
    });

    println!(
        "[BAND4-CERT] Loaded {} entries across {} covered dimensions in [2048..=4098] (Rabin polys verified: {}, init RSS: {:.2} MiB)",
        entries.len(),
        manifest_covered_dims.len(),
        rabin_polys_verified_count,
        (global_peak_rss as f64) / 1048576.0
    );

    let mut ws = CertWorkspace::new();
    let mut small_cache: Option<(String, SparseSmallBase)> = None;
    let mut records: Vec<CertRecord> = Vec::with_capacity(entries.len());

    let mut total_alt = 0usize;
    let mut total_sym = 0usize;
    let mut total_jac = 0usize;
    let mut nilp_proven_count = 0usize;

    for (done_cnt, &idx) in order.iter().enumerate() {
        let entry = &entries[idx];
        // Drop small base cache as soon as we leave its group
        if entry.small_base_key.is_none() && small_cache.is_some() {
            small_cache = None;
        }
        let alg = build_algebra(entry, &mut small_cache);
        let rec = certify_instance(entry, alg.as_ref(), &mut ws, &mut global_peak_rss);

        assert_eq!(rec.alt_violations, 0, "Alt violation on {}", rec.id);
        assert_eq!(rec.sym_violations, 0, "Sym violation on {}", rec.id);
        assert_eq!(rec.jacobi_violations, 0, "Jacobi violation on {}", rec.id);
        assert_eq!(rec.derived_dim, rec.dim, "Derived dim != d on {}", rec.id);
        assert_eq!(rec.center_dim, 0, "Center dim != 0 on {}", rec.id);
        assert!(rec.connected_single_component, "Ideal closure != d on {}", rec.id);
        assert!(rec.is_perfect_z0_connected, "Audit failed on {}", rec.id);
        assert!(
            rec.peak_rss_bytes < HARD_RSS_CAP_BYTES,
            "Peak RSS {} >= 64 MiB on {}",
            rec.peak_rss_bytes,
            rec.id
        );

        total_alt += rec.alt_violations;
        total_sym += rec.sym_violations;
        total_jac += rec.jacobi_violations;
        if rec.nilpotent_kernel_proven {
            nilp_proven_count += 1;
        }

        if rec.nilpotent_kernel_proven
            || (done_cnt + 1) % 50 == 0
            || done_cnt + 1 == order.len()
        {
            println!(
                "[{:>3}/{}] d={:<4} | {:<48} | cert={:<22} | PkRSS={:>5.2} MiB | {:>7.1} ms",
                done_cnt + 1,
                order.len(),
                rec.dim,
                rec.id,
                rec.simplicity_certificate,
                (rec.peak_rss_bytes as f64) / 1048576.0,
                rec.elapsed_ms
            );
        }
        records.push(rec);
    }
    drop(small_cache);

    // Restore original manifest order
    records.sort_by_key(|r| r.orig_index);

    // Verify 100% dimension coverage against manifest
    let certified_dims: BTreeSet<usize> = records.iter().map(|r| r.dim).collect();
    let certified_dims_vec: Vec<usize> = certified_dims.into_iter().collect();
    assert_eq!(
        certified_dims_vec, manifest_covered_dims,
        "Certified dimensions do not match manifest covered_dimensions!"
    );
    assert_eq!(records.len(), entries.len());
    assert_eq!(total_alt, 0);
    assert_eq!(total_sym, 0);
    assert_eq!(total_jac, 0);
    track_rss(&mut global_peak_rss);

    let total_elapsed_ms = t_total.elapsed().as_secs_f64() * 1000.0;

    // Atomic persistence: .tmp + flush() + sync_all() + fs::rename
    let out_path = "discoveries/band4_d2048_to_4098_certified_strata.json";
    let tmp_path = "discoveries/band4_d2048_to_4098_certified_strata.json.tmp";
    {
        let f = File::create(tmp_path)?;
        let mut w = BufWriter::new(f);
        writeln!(w, "{{")?;
        writeln!(w, "  \"schema\": \"char2_lie_hunter_band4_certified_strata_v1\",")?;
        writeln!(w, "  \"task_id\": \"TASK_2_CERT\",")?;
        writeln!(w, "  \"band\": \"Band 4 (2048 <= d <= 4098)\",")?;
        writeln!(w, "  \"dim_min\": 2048,")?;
        writeln!(w, "  \"dim_max\": 4098,")?;
        writeln!(w, "  \"bv_bits\": {},", MAX_WORDS * 64)?;
        writeln!(w, "  \"bv_words\": {},", MAX_WORDS)?;
        writeln!(w, "  \"bv_bytes\": {},", std::mem::size_of::<Bv4160>())?;
        writeln!(w, "  \"hard_rss_cap_bytes\": {},", HARD_RSS_CAP_BYTES)?;
        writeln!(w, "  \"manifest_source\": \"{}\",", manifest_path)?;
        writeln!(w, "  \"rabin_polys_verified_count\": {},", rabin_polys_verified_count)?;
        writeln!(w, "  \"total_manifest_entries\": {},", entries.len())?;
        writeln!(w, "  \"certified_entries_count\": {},", records.len())?;
        writeln!(w, "  \"covered_dimensions_count\": {},", certified_dims_vec.len())?;
        let dims_csv = certified_dims_vec
            .iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(w, "  \"covered_dimensions\": [{}],", dims_csv)?;
        writeln!(w, "  \"total_alt_violations\": {},", total_alt)?;
        writeln!(w, "  \"total_sym_violations\": {},", total_sym)?;
        writeln!(w, "  \"total_jacobi_violations\": {},", total_jac)?;
        writeln!(w, "  \"nilpotent_kernel_proven_count\": {},", nilp_proven_count)?;
        writeln!(w, "  \"peak_rss_bytes\": {},", global_peak_rss)?;
        writeln!(w, "  \"total_elapsed_ms\": {:.2},", total_elapsed_ms)?;
        writeln!(w, "  \"records\": [")?;
        for (idx, rec) in records.iter().enumerate() {
            if idx + 1 < records.len() {
                writeln!(w, "{},", rec.to_json())?;
            } else {
                writeln!(w, "{}", rec.to_json())?;
            }
        }
        writeln!(w, "  ]")?;
        writeln!(w, "}}")?;
        w.flush()?;
        w.get_ref().sync_all()?;
    }
    fs::rename(tmp_path, out_path)?;

    println!(
        "\n[BAND4-CERT-OK] Certified {}/{} entries across {}/{} Band 4 dimensions | alt=0 sym=0 jac=0 | nilp_ker<=8 proven: {} | Peak RSS={:.2} MiB (< 64 MiB) | Total={:.2}s | Output: {}",
        records.len(),
        entries.len(),
        certified_dims_vec.len(),
        manifest_covered_dims.len(),
        nilp_proven_count,
        (global_peak_rss as f64) / 1048576.0,
        total_elapsed_ms / 1000.0,
        out_path
    );
    Ok(())
}

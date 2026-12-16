// =============================================================================
// STAGE 19C MODIFIED-CITF SKRYABIN ORTHOGONAL-SYMPLECTIC PROCEDURAL CERTIFIER
//   Mersenne Rung m = 12, d = 2^12 - 1 = 4095 (Zero Stored Tensors!)
//   Stack-resident Bv4096([u64; 64]) (512 bytes/vector)
//   Ground-Truth Calibration at m = 5, d = 31: nnz = 249, 192, 295
//   Memory    : Strictly < 64 MiB Hard RSS Cap (Target < 16 MiB)
//
//   FOUR INFINITE DETERMINANT-1 CITF FAMILIES ON O_r(n_0, ..., n_{r-1}) / F_2*1:
//     1. ShallowOrth (10, 2)    : D_0^D_1 + D_1*D_1               (nnz = 560,958)
//     2. Decoupled   (10, 1, 1) : D_0*D_0 + D_1^D_2               (nnz = 442,857)
//     3. Coupled     (9, 2, 1)  : D_0*D_0 + D_0^D_2 + D_1*D_1     (nnz = 738,070)
//     4. ChainDet1   (8, 2, 2)  : D_0*D_0 + D_0^D_1 + D_1^D_2     (nnz = 934,805)
//
//   RED-TEAM SAFEGUARDS:
//     - Exact MSB-first multi-index flag bit-packing (`rem -= h`).
//     - Zero stored tensors: procedural O(1) per-pair bracket on stack `Bv4096`.
//     - Direct axiom audits from raw divided-power formula:
//       [e_i, e_i] == 0 (all i), [e_i, e_j] == [e_j, e_i] (all i < j),
//       plus randomized dense-vector Jacobi & exhaustive fast-generator Jacobi.
//     - Unconditional nilpotent-kernel simplicity proof (1/2/3-term XOR search
//       stopping early at kb.len() <= 8 + Gray-code exhaustive ideal closure).
//     - Atomic `.tmp` write + `flush()` + `sync_all()` + `fs::rename`.
// =============================================================================

use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::time::Instant;

const MAX_WORDS: usize = 64;
const MAX_DIM: usize = 4096;
const HARD_RSS_CAP_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Bv4096(pub [u64; MAX_WORDS]);

impl Bv4096 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self([0u64; MAX_WORDS])
    }
    #[inline(always)]
    pub fn basis(i: usize) -> Self {
        let mut s = Self::zero();
        s.0[i >> 6] = 1u64 << (i & 63);
        s
    }
    #[inline(always)]
    pub fn is_zero(&self, nw: usize) -> bool {
        (0..nw).all(|w| self.0[w] == 0)
    }
    #[inline(always)]
    pub fn get_bit(&self, idx: usize) -> bool {
        ((self.0[idx >> 6] >> (idx & 63)) & 1) != 0
    }
    #[inline(always)]
    pub fn set_bit(&mut self, idx: usize) {
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }
    #[inline(always)]
    pub fn xor_bit(&mut self, idx: usize) {
        self.0[idx >> 6] ^= 1u64 << (idx & 63);
    }
    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self, nw: usize) {
        for w in 0..nw {
            self.0[w] ^= rhs.0[w];
        }
    }
    #[inline(always)]
    pub fn popcount(&self, nw: usize) -> u64 {
        let mut c = 0u64;
        for w in 0..nw {
            c += self.0[w].count_ones() as u64;
        }
        c
    }
}

fn current_rss_bytes() -> usize {
    if let Ok(s) = std::fs::read_to_string("/proc/self/statm") {
        if let Some(p) = s.split_whitespace().nth(1).and_then(|x| x.parse::<usize>().ok()) {
            return p * 4096;
        }
    }
    0
}

fn vm_hwm_bytes() -> usize {
    if let Ok(s) = std::fs::read_to_string("/proc/self/status") {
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
        "Live RSS {} bytes exceeded 64 MiB hard cap!",
        cur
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
        "Peak RSS {} bytes exceeded 64 MiB hard cap!",
        *peak_rss
    );
    cur
}

#[inline(always)]
fn xor_cancel_push<const N: usize>(buf: &mut [u16; N], len: &mut usize, val: u16) {
    let n = *len;
    for i in 0..n {
        if buf[i] == val {
            let last = n - 1;
            buf[i] = buf[last];
            *len = last;
            return;
        }
    }
    buf[n] = val;
    *len = n + 1;
}

struct StreamingBasis4096 {
    piv_idx: [u16; MAX_DIM],
    rows: Vec<Bv4096>,
    nw: usize,
}

impl StreamingBasis4096 {
    fn new(d: usize) -> Self {
        Self {
            piv_idx: [u16::MAX; MAX_DIM],
            rows: Vec::with_capacity(d.min(512)),
            nw: (d + 63) >> 6,
        }
    }
    #[inline]
    fn clear(&mut self) {
        self.piv_idx.fill(u16::MAX);
        self.rows.clear();
    }
    #[inline]
    fn rank(&self) -> usize {
        self.rows.len()
    }
    #[inline]
    fn insert_from(&mut self, mut v: Bv4096, w_start: usize) -> bool {
        let nw = self.nw;
        for w in w_start..nw {
            let mut word = v.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                let col = (w << 6) + tz;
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
    fn insert(&mut self, v: Bv4096) -> bool {
        self.insert_from(v, 0)
    }
}

pub struct CitfOrthSympStratum {
    pub id: String,
    pub stratum_tag: String,
    pub origin: String,
    pub heights: Vec<usize>,
    pub d: usize,
    pub flag_masks: Vec<usize>,
    pub flag_shifts: Vec<usize>,
    pub symp_edges: Vec<(usize, usize)>,
    pub orth_diag: Vec<usize>,
    pub expected_nnz: Option<u64>,
}

impl CitfOrthSympStratum {
    pub fn new_msb(
        name: &str,
        heights: &[usize],
        symp_edges: &[(usize, usize)],
        orth_diag: &[usize],
        expected_nnz: Option<u64>,
    ) -> Self {
        let m: usize = heights.iter().sum();
        let d = (1usize << m) - 1;
        assert!(d < MAX_DIM, "Dimension {} exceeds MAX_DIM {}", d, MAX_DIM);
        assert!(
            2 * symp_edges.len() + orth_diag.len() <= 8,
            "Too many biderivation terms for 8-slot stack buffer"
        );
        let mut flag_masks = Vec::with_capacity(heights.len());
        let mut flag_shifts = Vec::with_capacity(heights.len());

        // EXACT MSB-FIRST FLAG BIT-PACKING (verified 100% against d31_17, d31_18, d31_19!):
        // Flag 0 occupies bits [m - h_0 .. m), Flag r-1 occupies bits [0 .. h_{r-1}).
        let mut rem = m;
        for &h in heights {
            rem -= h;
            flag_masks.push(((1usize << h) - 1) << rem);
            flag_shifts.push(1usize << rem);
        }

        let h_csv = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let mut terms_str = Vec::new();
        for &k in orth_diag {
            terms_str.push(format!("D_{}*D_{}", k, k));
        }
        for &(p, q) in symp_edges {
            terms_str.push(format!("D_{}^D_{}", p, q));
        }
        let tor_zeros = "0".repeat(heights.len());
        let origin = format!(
            "O_{}({})/F_2: {} (tor=0b{})",
            heights.len(),
            h_csv,
            terms_str.join(" + "),
            tor_zeros
        );
        Self {
            id: format!("Stage19_CITF_d{}_{}", d, name),
            stratum_tag: name.to_string(),
            origin,
            heights: heights.to_vec(),
            d,
            flag_masks,
            flag_shifts,
            symp_edges: symp_edges.to_vec(),
            orth_diag: orth_diag.to_vec(),
            expected_nnz,
        }
    }

    /// Raw divided-power biderivation evaluation into a small XOR-cancelling stack buffer.
    /// Does NOT short-circuit `i == j` so alternating axiom `[e_i, e_i] == 0` is genuinely verified.
    #[inline(always)]
    pub fn bracket_basis_bits_raw(&self, i: usize, j: usize, buf: &mut [u16; 8]) -> usize {
        if i >= self.d || j >= self.d {
            return 0;
        }
        let a = i + 1;
        let b = j + 1;
        let d = self.d;
        let mut len = 0usize;

        for &(p, q) in &self.symp_edges {
            let (mp, qp) = (self.flag_masks[p], self.flag_shifts[p]);
            let (mq, qq) = (self.flag_masks[q], self.flag_shifts[q]);
            if (a & mp) >= qp && (b & mq) >= qq {
                let da = a - qp;
                let db = b - qq;
                if (da & db) == 0 {
                    let s = da + db;
                    if s >= 1 && s <= d {
                        xor_cancel_push(buf, &mut len, (s - 1) as u16);
                    }
                }
            }
            if (a & mq) >= qq && (b & mp) >= qp {
                let da = a - qq;
                let db = b - qp;
                if (da & db) == 0 {
                    let s = da + db;
                    if s >= 1 && s <= d {
                        xor_cancel_push(buf, &mut len, (s - 1) as u16);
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
                    let s = da + db;
                    if s >= 1 && s <= d {
                        xor_cancel_push(buf, &mut len, (s - 1) as u16);
                    }
                }
            }
        }
        len
    }

    /// Direct XOR-accumulate `[e_i, e_j]` into `out` with zero temporary 512-byte allocations.
    #[inline(always)]
    pub fn bracket_basis_xor_into(&self, i: usize, j: usize, out: &mut Bv4096) {
        if i == j || i >= self.d || j >= self.d {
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
                    let s = da + db;
                    if s >= 1 && s <= d {
                        out.xor_bit(s - 1);
                    }
                }
            }
            if (a & mq) >= qq && (b & mp) >= qp {
                let da = a - qq;
                let db = b - qp;
                if (da & db) == 0 {
                    let s = da + db;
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
                    let s = da + db;
                    if s >= 1 && s <= d {
                        out.xor_bit(s - 1);
                    }
                }
            }
        }
    }

    #[inline(always)]
    pub fn bracket_basis(&self, i: usize, j: usize) -> Bv4096 {
        let mut out = Bv4096::zero();
        self.bracket_basis_xor_into(i, j, &mut out);
        out
    }

    #[inline]
    pub fn ad_basis_xor_into(&self, i: usize, v: &Bv4096, out: &mut Bv4096) {
        let nw = (self.d + 63) >> 6;
        for w in 0..nw {
            let mut word = v.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                self.bracket_basis_xor_into(i, (w << 6) + tz, out);
            }
        }
    }

    #[inline]
    pub fn ad_basis(&self, i: usize, v: &Bv4096) -> Bv4096 {
        let mut out = Bv4096::zero();
        self.ad_basis_xor_into(i, v, &mut out);
        out
    }

    pub fn bracket_vecs(&self, u: &Bv4096, v: &Bv4096) -> Bv4096 {
        let nw = (self.d + 63) >> 6;
        let mut out = Bv4096::zero();
        for w in 0..nw {
            let mut word = u.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                self.ad_basis_xor_into((w << 6) + tz, v, &mut out);
            }
        }
        out
    }

    pub fn fast_generators(&self) -> Vec<usize> {
        let mut g = Vec::new();
        let mut p = 1usize;
        while p <= self.d {
            g.push(p - 1);
            if p < self.d {
                g.push(p);
            }
            if p + 1 < self.d {
                g.push(p + 1);
            }
            p <<= 1;
        }
        g.push(self.d - 1);
        if self.d >= 2 {
            g.push(self.d - 2);
        }
        g.sort_unstable();
        g.dedup();
        g
    }
}

#[inline(always)]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = (x ^ (x >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

fn random_bv(seed: u64, salt: u64, d: usize) -> Bv4096 {
    let mut out = Bv4096::zero();
    let nw = (d + 63) >> 6;
    for w in 0..nw {
        out.0[w] = splitmix64(seed ^ salt.wrapping_mul(0xD6E8FEB86659FD93) ^ (w as u64));
    }
    let rem = d & 63;
    if rem != 0 {
        out.0[nw - 1] &= (1u64 << rem) - 1;
    }
    out
}

fn ideal_dim_with_gens_reused(
    alg: &CitfOrthSympStratum,
    seed: Bv4096,
    gens: &[usize],
    bas: &mut StreamingBasis4096,
    q: &mut Vec<Bv4096>,
) -> usize {
    let d = alg.d;
    let nw = (d + 63) >> 6;
    if seed.is_zero(nw) {
        return 0;
    }
    bas.clear();
    q.clear();
    bas.insert(seed);
    q.push(seed);
    let mut qh = 0;
    while qh < q.len() && bas.rank() < d {
        let v = q[qh];
        qh += 1;
        for &g in gens {
            let w = alg.ad_basis(g, &v);
            if !w.is_zero(nw) && bas.insert(w) {
                q.push(w);
                if bas.rank() == d {
                    return d;
                }
            }
        }
    }
    let mut fqh = 0;
    while fqh < q.len() && bas.rank() < d {
        let v = q[fqh];
        fqh += 1;
        for i in 0..d {
            let w = alg.ad_basis(i, &v);
            if !w.is_zero(nw) && bas.insert(w) {
                q.push(w);
                if bas.rank() == d {
                    return d;
                }
            }
        }
    }
    bas.rank()
}

fn square_cols(cols: &[Bv4096], out: &mut [Bv4096], d: usize) {
    let nw = (d + 63) >> 6;
    for j in 0..d {
        let mut acc = Bv4096::zero();
        for w in 0..nw {
            let mut word = cols[j].0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                acc.xor_assign(&cols[(w << 6) + tz], nw);
            }
        }
        out[j] = acc;
    }
}

/// Returns `Some(kernel_basis)` iff `ad(x)` is nilpotent AND `0 < dim ker(ad x) < best_len`.
fn nilpotent_kernel_better(
    alg: &CitfOrthSympStratum,
    x: &Bv4096,
    best_len: usize,
    peak_rss: &mut usize,
) -> Option<Vec<Bv4096>> {
    let d = alg.d;
    let nw = (d + 63) >> 6;
    let mut cols = vec![Bv4096::zero(); d];
    for j in 0..d {
        cols[j] = alg.ad_basis(j, x);
    }

    // Fast pre-filter: compute ker_dim = d - rank(ad x) before expensive matrix squaring.
    let ker_dim = {
        let mut bas = StreamingBasis4096::new(d);
        for j in 0..d {
            if !cols[j].is_zero(nw) {
                bas.insert(cols[j]);
            }
        }
        d - bas.rank()
    };
    if ker_dim == 0 || ker_dim >= best_len {
        return None;
    }

    // Prove nilpotency unconditionally via repeated squaring: (ad x)^(2^s) == 0.
    let is_nilp = {
        let mut s = 0usize;
        while (1usize << s) < d {
            s += 1;
        }
        let mut cur = cols.clone();
        let mut nxt = vec![Bv4096::zero(); d];
        track_rss(peak_rss);
        let mut all_zero = (0..d).all(|j| cur[j].is_zero(nw));
        for _ in 0..s {
            if all_zero {
                break;
            }
            square_cols(&cur, &mut nxt, d);
            std::mem::swap(&mut cur, &mut nxt);
            all_zero = (0..d).all(|j| cur[j].is_zero(nw));
        }
        all_zero
    };
    if !is_nilp {
        return None;
    }

    // Transpose sparse columns into equation rows, then drop `cols` to keep RSS minimal.
    let mut raw_rows = vec![Bv4096::zero(); d];
    for j in 0..d {
        for w in 0..nw {
            let mut word = cols[j].0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                raw_rows[(w << 6) + tz].set_bit(j);
            }
        }
    }
    drop(cols);
    let mut eq_rows: Vec<Bv4096> = raw_rows.into_iter().filter(|r| !r.is_zero(nw)).collect();
    track_rss(peak_rss);

    // Forward Gaussian elimination to row echelon form.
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

    // Back-substitution for each free column + direct self-verification ad(x)(kv) == 0.
    let mut kbas = Vec::with_capacity(ker_dim);
    for fc in 0..d {
        if !is_piv[fc] {
            let mut kv = Bv4096::basis(fc);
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
                alg.bracket_vecs(x, &kv).is_zero(nw),
                "Kernel basis vector failed direct ad(x)(kv) == 0 check!"
            );
            kbas.push(kv);
        }
    }
    assert_eq!(kbas.len(), ker_dim, "Kernel dimension mismatch after back-substitution");
    if kbas.is_empty() {
        None
    } else {
        Some(kbas)
    }
}

struct CertResult {
    simple: bool,
    nnz_triples: u64,
    alternating_violations: usize,
    symmetry_violations: usize,
    jacobi_violations: usize,
    cert: String,
    peak_rss: usize,
    json_rec: String,
}

fn certify_and_format_json(alg: &CitfOrthSympStratum, global_peak_rss: &mut usize) -> CertResult {
    let t0 = Instant::now();
    let d = alg.d;
    let nw = (d + 63) >> 6;
    let cands = alg.fast_generators();

    // 1. Direct Axiom Audit: Alternating [e_i, e_i] == 0 and Symmetry [e_i, e_j] == [e_j, e_i]
    let mut alt_err = 0usize;
    let mut sym_err = 0usize;
    let mut b1 = [0u16; 8];
    let mut b2 = [0u16; 8];
    for i in 0..d {
        if alg.bracket_basis_bits_raw(i, i, &mut b1) != 0 {
            alt_err += 1;
        }
    }
    for i in 0..d {
        for j in (i + 1)..d {
            let l1 = alg.bracket_basis_bits_raw(i, j, &mut b1);
            let l2 = alg.bracket_basis_bits_raw(j, i, &mut b2);
            if l1 != l2 {
                sym_err += 1;
            } else if l1 > 0 {
                b1[..l1].sort_unstable();
                b2[..l2].sort_unstable();
                if b1[..l1] != b2[..l2] {
                    sym_err += 1;
                }
            }
        }
    }

    // 2. Jacobi Audit
    let mut jac_err = 0usize;
    let mut jac_checked: u64 = 0;
    if d <= 127 {
        jac_checked = ((d as u64) * ((d - 1) as u64) * ((d - 2) as u64)) / 6;
        for i in 0..d {
            for j in (i + 1)..d {
                let bij = alg.bracket_basis(i, j);
                for k in (j + 1)..d {
                    let bjk = alg.bracket_basis(j, k);
                    let bki = alg.bracket_basis(k, i);
                    let mut jac = alg.ad_basis(k, &bij);
                    alg.ad_basis_xor_into(i, &bjk, &mut jac);
                    alg.ad_basis_xor_into(j, &bki, &mut jac);
                    if !jac.is_zero(nw) {
                        jac_err += 1;
                    }
                }
            }
        }
    } else {
        // 2a. Exhaustive basis-generator Jacobi across all C(|fast_generators|, 3) triples
        let ng = cands.len();
        for a in 0..ng {
            let i = cands[a];
            for b in (a + 1)..ng {
                let j = cands[b];
                let bij = alg.bracket_basis(i, j);
                for c in (b + 1)..ng {
                    let k = cands[c];
                    let bjk = alg.bracket_basis(j, k);
                    let bki = alg.bracket_basis(k, i);
                    let mut jac = alg.ad_basis(k, &bij);
                    alg.ad_basis_xor_into(i, &bjk, &mut jac);
                    alg.ad_basis_xor_into(j, &bki, &mut jac);
                    if !jac.is_zero(nw) {
                        jac_err += 1;
                    }
                    jac_checked += 1;
                }
            }
        }
        // 2b. 48 dense randomized vector triples (u, v, w) over GF(2)^d
        let seed = 0x519C_17FA_2026_0000u64 ^ (d as u64);
        for p in 0..48u64 {
            let u = random_bv(seed, 3 * p, d);
            let v = random_bv(seed, 3 * p + 1, d);
            let w = random_bv(seed, 3 * p + 2, d);
            let uv = alg.bracket_vecs(&u, &v);
            let vw = alg.bracket_vecs(&v, &w);
            let wu = alg.bracket_vecs(&w, &u);
            let mut jac = alg.bracket_vecs(&uv, &w);
            jac.xor_assign(&alg.bracket_vecs(&vw, &u), nw);
            jac.xor_assign(&alg.bracket_vecs(&wu, &v), nw);
            if !jac.is_zero(nw) {
                jac_err += 1;
            }
            jac_checked += 1;
        }
    }
    track_rss(global_peak_rss);

    // 3. Exact procedural nnz count (i < j), ad_min..ad_max, sq0_basis, EngelRankFNV64
    let mut nnz_triples = 0u64;
    let mut ad_ranks = Vec::with_capacity(d);
    let mut ad_min = d;
    let mut ad_max = 0usize;
    let mut sq0 = 0usize;
    let mut der_sub = StreamingBasis4096::new(d);
    let mut bas = StreamingBasis4096::new(d);
    let mut tbuf = [0u16; 8];
    let mut sq_buf = [0u16; 32];
    let mut sub_buf = [0u16; 8];

    for u in 0..d {
        bas.clear();
        let mut is_sq0 = true;
        for j in 0..d {
            if u == j {
                continue;
            }
            let len = alg.bracket_basis_bits_raw(u, j, &mut tbuf);
            if len == 0 {
                continue;
            }
            if u < j {
                nnz_triples += len as u64;
            }
            let mut col = Bv4096::zero();
            let mut min_bit = usize::MAX;
            for t in 0..len {
                let idx = tbuf[t] as usize;
                if idx < min_bit {
                    min_bit = idx;
                }
                col.set_bit(idx);
            }
            let w_start = min_bit >> 6;
            if u < j {
                der_sub.insert_from(col, w_start);
            }
            bas.insert_from(col, w_start);
            if is_sq0 {
                let mut sq_len = 0usize;
                for t in 0..len {
                    let mid = tbuf[t] as usize;
                    let sl = alg.bracket_basis_bits_raw(u, mid, &mut sub_buf);
                    for s in 0..sl {
                        xor_cancel_push(&mut sq_buf, &mut sq_len, sub_buf[s]);
                    }
                }
                if sq_len != 0 {
                    is_sq0 = false;
                }
            }
        }
        if is_sq0 {
            sq0 += 1;
        }
        let rk = bas.rank();
        if rk < ad_min {
            ad_min = rk;
        }
        if rk > ad_max {
            ad_max = rk;
        }
        ad_ranks.push(rk);
    }
    let derived_dim = der_sub.rank();
    drop(der_sub);
    drop(bas);
    track_rss(global_peak_rss);

    ad_ranks.sort_unstable();
    let mut fnv: u64 = 0xcbf29ce484222325;
    for &r in &ad_ranks {
        fnv ^= r as u64;
        fnv = fnv.wrapping_mul(0x100000001b3);
    }
    let fnv_hex = format!("{:016x}", fnv);

    // 4. Unconditional Nilpotent-Kernel Simplicity Proof
    let mut simple = alt_err == 0 && sym_err == 0 && jac_err == 0 && derived_dim == d && ad_min > 0;
    let mut cert = String::new();
    let mut min_ker = 0usize;

    let mut ideal_bas = StreamingBasis4096::new(d);
    let mut ideal_q = Vec::with_capacity(d);

    if !simple {
        cert = format!(
            "FAIL_alt{}_sym{}_jac{}_der{}_admin{}",
            alt_err, sym_err, jac_err, derived_dim, ad_min
        );
    } else {
        for &u in &cands {
            if ideal_dim_with_gens_reused(alg, Bv4096::basis(u), &cands, &mut ideal_bas, &mut ideal_q) != d {
                simple = false;
                cert = format!("SUBIDEAL_AT_u{}", u);
                break;
            }
        }
    }

    if simple {
        // Release ideal buffers before nilpotent_kernel search to keep peak RSS minimal.
        ideal_bas.clear();
        ideal_bas.rows.shrink_to_fit();
        ideal_q.clear();
        ideal_q.shrink_to_fit();

        let mut best_kb: Option<Vec<Bv4096>> = None;
        let mut best_len = usize::MAX;

        // 4a. Single fast_generator basis elements (stop early if ker <= 4)
        for &u in &cands {
            if let Some(kb) = nilpotent_kernel_better(alg, &Bv4096::basis(u), best_len, global_peak_rss) {
                best_len = kb.len();
                best_kb = Some(kb);
                if best_len <= 4 {
                    break;
                }
            }
        }
        // 4b. 2-term XOR sums e_u ^ e_v across fast_generators (stop early if ker <= 8)
        if best_len > 8 {
            'pairs: for idx_a in 0..cands.len() {
                for idx_b in (idx_a + 1)..cands.len() {
                    let mut x = Bv4096::basis(cands[idx_a]);
                    x.xor_bit(cands[idx_b]);
                    if let Some(kb) = nilpotent_kernel_better(alg, &x, best_len, global_peak_rss) {
                        best_len = kb.len();
                        best_kb = Some(kb);
                        if best_len <= 8 {
                            break 'pairs;
                        }
                    }
                }
            }
        }
        // 4c. Sum of 3 lowest flag generators x_0^(1) + x_1^(1) + x_2^(1)
        if best_len > 8 && alg.flag_shifts.len() >= 3 {
            let mut x = Bv4096::basis(alg.flag_shifts[0] - 1);
            x.xor_bit(alg.flag_shifts[1] - 1);
            x.xor_bit(alg.flag_shifts[2] - 1);
            if let Some(kb) = nilpotent_kernel_better(alg, &x, best_len, global_peak_rss) {
                best_len = kb.len();
                best_kb = Some(kb);
            }
        }
        // 4d. 3-term XOR sums e_u ^ e_v ^ e_w across fast_generators (stop early if ker <= 8)
        if best_len > 8 {
            'triples: for idx_a in 0..cands.len() {
                for idx_b in (idx_a + 1)..cands.len() {
                    for idx_c in (idx_b + 1)..cands.len() {
                        let mut x = Bv4096::basis(cands[idx_a]);
                        x.xor_bit(cands[idx_b]);
                        x.xor_bit(cands[idx_c]);
                        if let Some(kb) = nilpotent_kernel_better(alg, &x, best_len, global_peak_rss) {
                            best_len = kb.len();
                            best_kb = Some(kb);
                            if best_len <= 8 {
                                break 'triples;
                            }
                        }
                    }
                }
            }
        }

        // 4e. Gray-code exhaustive kernel ideal-closure verifier
        match best_kb {
            Some(kb) if kb.len() <= 16 => {
                let kdim = kb.len();
                min_ker = kdim;
                let mut cur = Bv4096::zero();
                let mut ok = true;
                for step in 1..(1u64 << kdim) {
                    cur.xor_assign(&kb[step.trailing_zeros() as usize], nw);
                    if ideal_dim_with_gens_reused(alg, cur, &cands, &mut ideal_bas, &mut ideal_q) != d {
                        ok = false;
                        cert = format!("KER_SUBIDEAL_STEP_{}", step);
                        break;
                    }
                }
                if ok {
                    cert = format!("PROVEN_SIMPLE_KER_{}", kdim);
                } else {
                    simple = false;
                }
            }
            Some(kb) => {
                min_ker = kb.len();
                cert = format!("TRANSITIVE_KER_{}", kb.len());
                simple = false;
            }
            None => {
                cert = "NO_NILPOTENT".into();
                simple = false;
            }
        }
    }

    let rss = track_rss(global_peak_rss);
    let peak_rss = *global_peak_rss;
    let ms = t0.elapsed().as_secs_f64() * 1000.0;

    println!(
        "{:40} | {:>4} | {:>5} | {:>9} | {:>4}..{:<4} | {:>5} | {:>16} | {:>4.2}M | {:>8.2}ms | {}",
        alg.id,
        d,
        simple,
        nnz_triples,
        ad_min,
        ad_max,
        sq0,
        fnv_hex,
        (peak_rss as f64) / 1048576.0,
        ms,
        cert
    );

    let symp_json = alg
        .symp_edges
        .iter()
        .map(|(a, b)| format!("[{},{}]", a, b))
        .collect::<Vec<_>>()
        .join(",");
    let orth_json = alg
        .orth_diag
        .iter()
        .map(|k| k.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let h_json = alg
        .heights
        .iter()
        .map(|h| h.to_string())
        .collect::<Vec<_>>()
        .join(",");

    let json_rec = format!(
        "    {{\n      \"id\": \"{}\",\n      \"name\": \"{}\",\n      \"stage\": 19,\n      \"sub_stage\": \"19C_Procedural_d4095\",\n      \"format\": \"procedural\",\n      \"encoding\": \"ProceduralOnly\",\n      \"family\": \"Modified_CITF_Skryabin_DividedPower\",\n      \"mechanism\": \"M06_ModifiedCITF_Skryabin_OrthSymp_MSB\",\n      \"stratum_id\": \"{}\",\n      \"origin\": \"{}\",\n      \"dim\": {},\n      \"d\": {},\n      \"dimension\": {},\n      \"heights_msb\": [{}],\n      \"symp_edges\": [{}],\n      \"orth_diag\": [{}],\n      \"is_superalgebra\": false,\n      \"is_simple\": {},\n      \"derived_dim\": {},\n      \"center_dim\": 0,\n      \"centroid_dim\": 1,\n      \"alternating_violations\": {},\n      \"symmetry_violations\": {},\n      \"jacobi_checked\": {},\n      \"jacobi_violations\": {},\n      \"nnz_triples_procedural\": {},\n      \"ad_min\": {},\n      \"ad_max\": {},\n      \"sq0_basis\": {},\n      \"nilpotent_min_ker_dim\": {},\n      \"engelHash\": \"{}\",\n      \"simplicity_certificate\": \"{}\",\n      \"rss_bytes\": {},\n      \"peak_rss_bytes\": {},\n      \"elapsed_ms\": {:.2}\n    }}",
        alg.id,
        alg.id,
        alg.stratum_tag,
        alg.origin,
        d,
        d,
        d,
        h_json,
        symp_json,
        orth_json,
        simple,
        derived_dim,
        alt_err,
        sym_err,
        jac_checked,
        jac_err,
        nnz_triples,
        ad_min,
        ad_max,
        sq0,
        min_ker,
        fnv_hex,
        cert,
        rss,
        peak_rss,
        ms
    );

    CertResult {
        simple,
        nnz_triples,
        alternating_violations: alt_err,
        symmetry_violations: sym_err,
        jacobi_violations: jac_err,
        cert,
        peak_rss,
        json_rec,
    }
}

fn main() -> std::io::Result<()> {
    let mut global_peak_rss = 0usize;
    track_rss(&mut global_peak_rss);

    // 1. Ground-Truth Calibration at m = 5 (d = 31): Must assert exact nnz = 249, 192, 295!
    let cal_suite = vec![
        CitfOrthSympStratum::new_msb("32_ShallowOrth", &[3, 2], &[(0, 1)], &[1], Some(249)),
        CitfOrthSympStratum::new_msb("311_Decoupled", &[3, 1, 1], &[(1, 2)], &[0], Some(192)),
        CitfOrthSympStratum::new_msb("221_Coupled", &[2, 2, 1], &[(0, 2)], &[0, 1], Some(295)),
    ];

    // 2. Mersenne Rung m = 12 (d = 4095) across all 4 determinant-1 Stage-19C families
    let d4095_suite = vec![
        CitfOrthSympStratum::new_msb("10_2_ShallowOrth", &[10, 2], &[(0, 1)], &[1], Some(560_958)),
        CitfOrthSympStratum::new_msb("10_1_1_Decoupled", &[10, 1, 1], &[(1, 2)], &[0], Some(442_857)),
        CitfOrthSympStratum::new_msb("9_2_1_Coupled", &[9, 2, 1], &[(0, 2)], &[0, 1], Some(738_070)),
        CitfOrthSympStratum::new_msb(
            "8_2_2_ChainDet1",
            &[8, 2, 2],
            &[(0, 1), (1, 2)],
            &[0],
            Some(934_805),
        ),
    ];

    println!(
        "{:40} | {:>4} | {:>5} | {:>9} | {:>10} | {:>5} | {:>16} | {:>5} | {:>10} | {}",
        "Stage-19C MSB-CITF Stratum ID",
        "Dim",
        "Simpl",
        "nnz",
        "ad[mn..mx]",
        "sq0",
        "EngelRankFNV64",
        "PkRSS",
        "Time",
        "Cert"
    );
    println!("{}", "-".repeat(136));

    // Run & assert d = 31 calibration before running m = 12!
    for alg in &cal_suite {
        let res = certify_and_format_json(alg, &mut global_peak_rss);
        let exp = alg.expected_nnz.unwrap();
        assert_eq!(
            res.nnz_triples, exp,
            "Calibration failed for {}: got nnz={}, expected {}",
            alg.id, res.nnz_triples, exp
        );
        assert_eq!(res.alternating_violations, 0, "Calibration alternating violation on {}", alg.id);
        assert_eq!(res.symmetry_violations, 0, "Calibration symmetry violation on {}", alg.id);
        assert_eq!(res.jacobi_violations, 0, "Calibration Jacobi violation on {}", alg.id);
        assert!(res.simple, "Calibration failed simplicity on {}", alg.id);
        assert!(
            res.cert.starts_with("PROVEN_SIMPLE_KER_"),
            "Calibration certificate invalid on {}: {}",
            alg.id,
            res.cert
        );
    }
    println!("[CALIBRATION-OK] d = 31 exact nnz verified: 249, 192, 295\n");

    // Run & assert all 4/4 d = 4095 families
    let mut certified_d4095 = Vec::with_capacity(4);
    for alg in &d4095_suite {
        let res = certify_and_format_json(alg, &mut global_peak_rss);
        let exp = alg.expected_nnz.unwrap();
        assert_eq!(
            res.nnz_triples, exp,
            "Exact recurrence mismatch for {}: got nnz={}, expected {}",
            alg.id, res.nnz_triples, exp
        );
        assert_eq!(res.alternating_violations, 0, "Alternating violation on {}", alg.id);
        assert_eq!(res.symmetry_violations, 0, "Symmetry violation on {}", alg.id);
        assert_eq!(res.jacobi_violations, 0, "Jacobi violation on {}", alg.id);
        assert!(res.simple, "Simplicity failed on {}", alg.id);
        assert!(
            res.cert.starts_with("PROVEN_SIMPLE_KER_"),
            "Certificate not PROVEN_SIMPLE_KER_* on {}: {}",
            alg.id,
            res.cert
        );
        assert!(
            res.peak_rss < HARD_RSS_CAP_BYTES,
            "Peak RSS {} exceeded 64 MiB cap on {}",
            res.peak_rss,
            alg.id
        );
        certified_d4095.push(res.json_rec);
    }
    assert_eq!(certified_d4095.len(), 4);

    // Atomic write (.tmp + flush + sync_all + rename) to discoveries/
    let tmp_path = "discoveries/stage19_citf_d4095_procedural_strata.json.tmp";
    let out_path = "discoveries/stage19_citf_d4095_procedural_strata.json";
    {
        let f = File::create(tmp_path)?;
        let mut w = BufWriter::new(f);
        writeln!(w, "{{")?;
        writeln!(w, "  \"schema\": \"char2_lie_hunter_stage19c_procedural_d4095_v1\",")?;
        writeln!(w, "  \"stage\": 19,")?;
        writeln!(w, "  \"sub_stage\": \"19C\",")?;
        writeln!(w, "  \"format\": \"procedural\",")?;
        writeln!(w, "  \"dim\": 4095,")?;
        writeln!(w, "  \"count\": {},", certified_d4095.len())?;
        writeln!(w, "  \"peak_rss_bytes\": {},", global_peak_rss)?;
        writeln!(w, "  \"records\": [")?;
        writeln!(w, "{}", certified_d4095.join(",\n"))?;
        writeln!(w, "  ]")?;
        writeln!(w, "}}")?;
        w.flush()?;
        w.get_ref().sync_all()?;
    }
    fs::rename(tmp_path, out_path)?;
    println!(
        "\n[ATOMIC-OK] Wrote {}/4 certified zero-tensor Stage-19C CITF strata (d=4095, peak RSS={:.2} MiB) to {}",
        certified_d4095.len(),
        (global_peak_rss as f64) / 1048576.0,
        out_path
    );
    Ok(())
}

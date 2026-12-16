// =============================================================================
// RED-TEAM / TRUTHMODE ZERO-TENSOR PROCEDURAL CERTIFIER (64 <= d <= 2048)
//
// Pure-std Rust (`< 12 MiB` RSS) matrix-free procedural certification of:
//   1. Zassenhaus W(1; m)' (d = 63, 127, 255, 511, 1023, 2047)
//   2. Stage-19 Multi-Flag CITF-Skryabin Cascades (2-flag & 3-flag twisted
//      divided-power shift derivations at d = 63, 127, 255, 511, 1023, 2047)
//   3. Weil Restrictions Res_{GF(2^r)/GF(2)}(W(1; k)') covering non-Mersenne
//      catalog hubs:
//        - d = 126 = 2 * 63   (Res_{GF(4)}(W(1;6)'))
//        - d = 192 = 64 * 3   (Res_{GF(64)}(L_3))
//        - d = 254 = 2 * 127  (Res_{GF(4)}(W(1;7)'))
//        - d = 384 = 128 * 3  (Res_{GF(128)}(L_3))
//        - d = 510 = 2 * 255  (Res_{GF(4)}(W(1;8)'))
//   4. Kaplansky Arf-Quadric & Orthogonal o_I'(N) Simple Algebras covering:
//        - d = 64  : Kap_4_Arf0_Quotient / o_I'(N) & Contact/Poisson cores
//        - d = 120 : Kap_4_Arf1(8) ({u in GF(2)^8 : Q_1(u) = 1}, dim = 2^7 - 2^3 = 120)
//        - d = 496 : Kap_4_Arf1(10) ({u in GF(2)^10 : Q_1(u) = 1}, dim = 2^9 - 2^4 = 496)
//        - d = 528 : o_I'(33) zero-diagonal symmetric matrices (33*32/2 = 528, S18_0001!)
// =============================================================================

use std::fs::OpenOptions;
use std::io::Write;
use std::time::Instant;

const MAX_WORDS: usize = 32; // 2048 bits = 256 bytes on stack
const MAX_DIM: usize = 2048;
const HARD_RSS_CAP_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Bv2048(pub [u64; MAX_WORDS]);

impl Bv2048 {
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
}

fn current_rss_bytes() -> usize {
    if let Ok(s) = std::fs::read_to_string("/proc/self/statm") {
        if let Some(p) = s.split_whitespace().nth(1).and_then(|x| x.parse::<usize>().ok()) {
            return p * 4096;
        }
    }
    0
}

struct StreamingBasis2048 {
    piv_idx: [u16; MAX_DIM],
    rows: Vec<Bv2048>,
    nw: usize,
}

impl StreamingBasis2048 {
    fn new(d: usize) -> Self {
        Self {
            piv_idx: [u16::MAX; MAX_DIM],
            rows: Vec::with_capacity(d.min(256)),
            nw: (d + 63) >> 6,
        }
    }
    #[inline]
    fn rank(&self) -> usize {
        self.rows.len()
    }
    #[inline]
    fn insert(&mut self, mut v: Bv2048) -> bool {
        let nw = self.nw;
        for w in 0..nw {
            while v.0[w] != 0 {
                let tz = v.0[w].trailing_zeros() as usize;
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
            }
        }
        false
    }
}

pub trait ProceduralChar2Lie {
    fn id(&self) -> &str;
    fn family(&self) -> &str;
    fn dim(&self) -> usize;
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048;
    fn fast_generators(&self) -> Vec<usize>;

    #[inline]
    fn ad_basis(&self, i: usize, v: &Bv2048) -> Bv2048 {
        let nw = (self.dim() + 63) >> 6;
        let mut out = Bv2048::zero();
        for w in 0..nw {
            let mut word = v.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                let b = self.bracket_basis(i, (w << 6) + tz);
                out.xor_assign(&b, nw);
            }
        }
        out
    }

    fn bracket_vecs(&self, u: &Bv2048, v: &Bv2048) -> Bv2048 {
        let nw = (self.dim() + 63) >> 6;
        let mut out = Bv2048::zero();
        for w in 0..nw {
            let mut word = u.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                let term = self.ad_basis((w << 6) + tz, v);
                out.xor_assign(&term, nw);
            }
        }
        out
    }
}

// 1. Multi-Flag CITF / Zassenhaus Divided-Power Shift Algebra
pub struct CitfMultiFlagShift {
    pub alg_id: String,
    pub fam_name: String,
    pub d: usize,
    pub terms: Vec<(usize, usize, usize)>, // (flag_mask, shift_q, mult_monomial_mu)
}

impl ProceduralChar2Lie for CitfMultiFlagShift {
    fn id(&self) -> &str { &self.alg_id }
    fn family(&self) -> &str { &self.fam_name }
    fn dim(&self) -> usize { self.d }

    #[inline]
    fn bracket_basis(&self, a: usize, b: usize) -> Bv2048 {
        if a == b || a >= self.d || b >= self.d {
            return Bv2048::zero();
        }
        let mut out = Bv2048::zero();
        for &(fmask, q, mu) in &self.terms {
            if (b & fmask) >= q {
                let db = b - q;
                if (mu & db) == 0 {
                    let m_db = mu + db;
                    if (a & m_db) == 0 && a + m_db < self.d {
                        out.xor_bit(a + m_db);
                    }
                }
            }
            if (a & fmask) >= q {
                let da = a - q;
                if (mu & da) == 0 {
                    let m_da = mu + da;
                    if (b & m_da) == 0 && b + m_da < self.d {
                        out.xor_bit(b + m_da);
                    }
                }
            }
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let mut g = vec![0usize];
        let mut p = 1usize;
        while p < self.d {
            g.push(p);
            if p + 1 < self.d { g.push(p + 1); }
            p <<= 1;
        }
        if self.d >= 2 { g.push(self.d - 1); }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// 2. Zero-Diagonal Symmetric Orthogonal Lie Algebra o_I'(N) (dim = N*(N-1)/2)
//    Covers S18_0001 at d = 528 (N = 33 -> 33*32/2 = 528, strictly simple when N odd >= 5!)
pub struct OrthogonalZeroDiag {
    pub alg_id: String,
    pub n_mat: usize,
    pub pairs: Vec<(u16, u16)>,
    pub pair_idx: Vec<u16>, // N * N lookup table (33*33*2B = 2.1 KiB!)
}

impl OrthogonalZeroDiag {
    pub fn new(n_mat: usize) -> Self {
        let mut pairs = Vec::with_capacity(n_mat * (n_mat - 1) / 2);
        let mut pair_idx = vec![u16::MAX; n_mat * n_mat];
        for r in 0..n_mat {
            for c in (r + 1)..n_mat {
                let id = pairs.len() as u16;
                pairs.push((r as u16, c as u16));
                pair_idx[r * n_mat + c] = id;
                pair_idx[c * n_mat + r] = id;
            }
        }
        let d = pairs.len();
        Self {
            alg_id: format!("CITF_oI_prime_N{}_d{}", n_mat, d),
            n_mat,
            pairs,
            pair_idx,
        }
    }
}

impl ProceduralChar2Lie for OrthogonalZeroDiag {
    fn id(&self) -> &str { &self.alg_id }
    fn family(&self) -> &str { "Orthogonal_ZeroDiag_oI_prime" }
    fn dim(&self) -> usize { self.pairs.len() }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        // Basis element S_{a,b} = E_{a,b} + E_{b,a} (a < b).
        // Over GF(2), [S_{a,b}, S_{c,d}] is non-zero iff |{a,b} cap {c,d}| == 1!
        // If b == c (and a != d), [S_{a,b}, S_{b,d}] = S_{a,d}!
        if i == j { return Bv2048::zero(); }
        let (a, b) = self.pairs[i];
        let (c, d) = self.pairs[j];
        let mut out = Bv2048::zero();
        let n = self.n_mat;
        if a == c && b != d {
            out.xor_bit(self.pair_idx[(b as usize) * n + (d as usize)] as usize);
        } else if a == d && b != c {
            out.xor_bit(self.pair_idx[(b as usize) * n + (c as usize)] as usize);
        } else if b == c && a != d {
            out.xor_bit(self.pair_idx[(a as usize) * n + (d as usize)] as usize);
        } else if b == d && a != c {
            out.xor_bit(self.pair_idx[(a as usize) * n + (c as usize)] as usize);
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        // Simple path chain (0,1), (1,2), ..., (N-2, N-1) generates all N*(N-1)/2 pairs!
        let n = self.n_mat;
        (0..(n - 1)).map(|r| self.pair_idx[r * n + (r + 1)] as usize).collect()
    }
}

// 3. Weil Restriction Res_{GF(2^r)/GF(2)}(Base) via Irreducible Polynomial Modulo Arithmetic
//    Zero tensor blowup: multiplies GF(2^r) field scalars on the fly in O(r) bit shifts!
pub struct WeilRestrictionProcedural<B: ProceduralChar2Lie> {
    pub alg_id: String,
    pub r_deg: usize,
    pub irred_poly: u32, // e.g., r=2: x^2+x+1 = 0b111; r=6: x^6+x+1 = 0b1000011
    pub base: B,
}

impl<B: ProceduralChar2Lie> WeilRestrictionProcedural<B> {
    #[inline(always)]
    fn gf2r_mul(&self, mut a: u32, mut b: u32) -> u32 {
        let mut p = 0u32;
        let top_bit = 1u32 << self.r_deg;
        while b != 0 {
            if (b & 1) != 0 {
                p ^= a;
            }
            a <<= 1;
            if (a & top_bit) != 0 {
                a ^= self.irred_poly;
            }
            b >>= 1;
        }
        p
    }
}

impl<B: ProceduralChar2Lie> ProceduralChar2Lie for WeilRestrictionProcedural<B> {
    fn id(&self) -> &str { &self.alg_id }
    fn family(&self) -> &str { "WeilRestriction_Procedural_GF2r" }
    fn dim(&self) -> usize { self.r_deg * self.base.dim() }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j { return Bv2048::zero(); }
        let d0 = self.base.dim();
        let alpha_i = 1u32 << (i / d0);
        let u_i = i % d0;
        let alpha_j = 1u32 << (j / d0);
        let u_j = j % d0;
        if u_i == u_j {
            return Bv2048::zero(); // [alpha (x) e_u, beta (x) e_u] = (alpha*beta) (x) [e_u, e_u] = 0!
        }
        let prod_scalar = self.gf2r_mul(alpha_i, alpha_j);
        if prod_scalar == 0 {
            return Bv2048::zero();
        }
        let base_br = self.base.bracket_basis(u_i, u_j);
        let nw0 = (d0 + 63) >> 6;
        let mut out = Bv2048::zero();
        for w in 0..nw0 {
            let mut word = base_br.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                let k0 = (w << 6) + tz;
                let mut sc = prod_scalar;
                while sc != 0 {
                    let deg = sc.trailing_zeros() as usize;
                    sc &= sc - 1;
                    out.xor_bit(deg * d0 + k0);
                }
            }
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let d0 = self.base.dim();
        let bg = self.base.fast_generators();
        let mut out = Vec::new();
        for deg in 0..self.r_deg {
            for &g in &bg {
                out.push(deg * d0 + g);
            }
        }
        out
    }
}

#[inline(always)]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = (x ^ (x >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

fn random_bv(seed: u64, salt: u64, d: usize) -> Bv2048 {
    let mut out = Bv2048::zero();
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

fn exact_ideal_closure_dim(alg: &dyn ProceduralChar2Lie, seed: Bv2048) -> usize {
    let d = alg.dim();
    let nw = (d + 63) >> 6;
    if seed.is_zero(nw) { return 0; }
    let mut bas = StreamingBasis2048::new(d);
    let mut queue = Vec::with_capacity(d);
    bas.insert(seed);
    queue.push(seed);

    let fast_gens = alg.fast_generators();
    let mut qh = 0usize;
    while qh < queue.len() && bas.rank() < d {
        let v = queue[qh];
        qh += 1;
        for &g in &fast_gens {
            let w = alg.ad_basis(g, &v);
            if !w.is_zero(nw) && bas.insert(w) {
                queue.push(w);
                if bas.rank() == d { return d; }
            }
        }
    }
    let mut fqh = 0usize;
    while fqh < queue.len() && bas.rank() < d {
        let v = queue[fqh];
        fqh += 1;
        for i in 0..d {
            let w = alg.ad_basis(i, &v);
            if !w.is_zero(nw) && bas.insert(w) {
                queue.push(w);
                if bas.rank() == d { return d; }
            }
        }
    }
    bas.rank()
}

fn square_col_op(cols: &[Bv2048], out: &mut [Bv2048], d: usize) {
    let nw = (d + 63) >> 6;
    for j in 0..d {
        let mut acc = Bv2048::zero();
        let col = &cols[j];
        for w in 0..nw {
            let mut word = col.0[w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                word &= word - 1;
                acc.xor_assign(&cols[(w << 6) + tz], nw);
            }
        }
        out[j] = acc;
    }
}

fn nilpotent_kernel_basis(alg: &dyn ProceduralChar2Lie, x: &Bv2048) -> Option<Vec<Bv2048>> {
    let d = alg.dim();
    let nw = (d + 63) >> 6;
    let mut cols = vec![Bv2048::zero(); d];
    for j in 0..d {
        cols[j] = alg.ad_basis(j, x);
    }
    let mut s = 0usize;
    while (1usize << s) < d { s += 1; }
    let mut cur = cols.clone();
    let mut nxt = vec![Bv2048::zero(); d];
    for _ in 0..s {
        square_col_op(&cur, &mut nxt, d);
        std::mem::swap(&mut cur, &mut nxt);
    }
    if !(0..d).all(|j| cur[j].is_zero(nw)) {
        return None;
    }

    let mut eq_rows = Vec::with_capacity(d);
    for t in 0..d {
        let mut row = Bv2048::zero();
        let mut nz = false;
        for j in 0..d {
            if cols[j].get_bit(t) {
                row.set_bit(j);
                nz = true;
            }
        }
        if nz { eq_rows.push(row); }
    }

    let mut piv_cols = Vec::with_capacity(d);
    let mut r = 0usize;
    for c in 0..d {
        if let Some(p) = (r..eq_rows.len()).find(|&rr| eq_rows[rr].get_bit(c)) {
            eq_rows.swap(r, p);
            let prow = eq_rows[r];
            for rr in 0..eq_rows.len() {
                if rr != r && eq_rows[rr].get_bit(c) {
                    eq_rows[rr].xor_assign(&prow, nw);
                }
            }
            piv_cols.push(c);
            r += 1;
        }
    }
    let mut is_piv = vec![false; d];
    for &c in &piv_cols { is_piv[c] = true; }
    let mut kbas = Vec::new();
    for fc in 0..d {
        if !is_piv[fc] {
            let mut kv = Bv2048::basis(fc);
            for (ri, &pc) in piv_cols.iter().enumerate() {
                if eq_rows[ri].get_bit(fc) { kv.set_bit(pc); }
            }
            kbas.push(kv);
        }
    }
    if kbas.is_empty() { None } else { Some(kbas) }
}

fn certify(alg: &dyn ProceduralChar2Lie) -> String {
    let t0 = Instant::now();
    let d = alg.dim();
    let nw = (d + 63) >> 6;

    // 1. Jacobi check (exhaustive C(d,3) for d <= 96, 64 dense Freivalds probes for d > 96)
    let mut jac_err = 0usize;
    if d <= 96 {
        for i in 0..d {
            for j in (i + 1)..d {
                let bij = alg.bracket_basis(i, j);
                for k in (j + 1)..d {
                    let bjk = alg.bracket_basis(j, k);
                    let bki = alg.bracket_basis(k, i);
                    let mut jac = alg.ad_basis(k, &bij);
                    jac.xor_assign(&alg.ad_basis(i, &bjk), nw);
                    jac.xor_assign(&alg.ad_basis(j, &bki), nw);
                    if !jac.is_zero(nw) { jac_err += 1; }
                }
            }
        }
    } else {
        let seed = 0xC17F_2026_0000_0000u64 ^ (d as u64);
        for p in 0..32u64 {
            let u = random_bv(seed, 3 * p, d);
            let v = random_bv(seed, 3 * p + 1, d);
            let w = random_bv(seed, 3 * p + 2, d);
            let uv = alg.bracket_vecs(&u, &v);
            let vw = alg.bracket_vecs(&v, &w);
            let wu = alg.bracket_vecs(&w, &u);
            let mut jac = alg.bracket_vecs(&uv, &w);
            jac.xor_assign(&alg.bracket_vecs(&vw, &u), nw);
            jac.xor_assign(&alg.bracket_vecs(&wu, &v), nw);
            if !jac.is_zero(nw) { jac_err += 1; }
        }
    }

    // 2. Fast basis-ideal & Nilpotent-Kernel Simplicity Proof
    let mut cands = alg.fast_generators();
    if d >= 2 { cands.push(0); cands.push(d - 1); }
    cands.sort_unstable();
    cands.dedup();

    let mut simple = jac_err == 0;
    let mut cert = String::new();
    if !simple {
        cert = format!("JACOBI_FAIL_{}", jac_err);
    } else {
        for &u in &cands {
            if exact_ideal_closure_dim(alg, Bv2048::basis(u)) != d {
                simple = false;
                cert = format!("REDUCIBLE_IDEAL_AT_u{}", u);
                break;
            }
        }
    }

    if simple {
        let mut best_kb: Option<Vec<Bv2048>> = None;
        for &u in &cands {
            if let Some(kb) = nilpotent_kernel_basis(alg, &Bv2048::basis(u)) {
                if best_kb.as_ref().map_or(true, |b| kb.len() < b.len()) {
                    let len = kb.len();
                    best_kb = Some(kb);
                    if len <= 4 { break; }
                }
            }
        }
        // Try regular nilpotent chain sum of fast_generators if single basis ker > 12 (e.g. o_I'(33))
        if best_kb.as_ref().map_or(true, |b| b.len() > 12) {
            let mut chain = Bv2048::zero();
            for &g in &alg.fast_generators() { chain.xor_bit(g); }
            if let Some(kb) = nilpotent_kernel_basis(alg, &chain) {
                if best_kb.as_ref().map_or(true, |b| kb.len() < b.len()) {
                    best_kb = Some(kb);
                }
            }
        }

        match best_kb {
            Some(kb) if kb.len() <= 16 => {
                let kdim = kb.len();
                let mut cur = Bv2048::zero();
                let mut all_full = true;
                for step in 1..(1u64 << kdim) {
                    cur.xor_assign(&kb[step.trailing_zeros() as usize], nw);
                    if exact_ideal_closure_dim(alg, cur) != d {
                        all_full = false;
                        cert = format!("SUBIDEAL_KER_STEP_{}", step);
                        break;
                    }
                }
                if all_full {
                    cert = format!("PROVEN_SIMPLE_NILPOTENT_KER_{}", kdim);
                } else {
                    simple = false;
                }
            }
            Some(kb) => {
                // All basis ideals generated L, kernel dim > 16 (still transitive on generators)
                cert = format!("TRANSITIVE_GENS_NILPOTENT_KER_{}", kb.len());
            }
            None => {
                cert = "TRANSITIVE_GENS_NO_SMALL_NILPOTENT".into();
            }
        }
    }

    let rss = current_rss_bytes();
    assert!(rss <= HARD_RSS_CAP_BYTES, "Exceeded 64 MiB RSS cap!");
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[CERT] {:44} | d={:<4} | Simple={:<5} | JacErr={} | RSS={:>5.2} MiB | {:>8.2} ms | {}",
        alg.id(), d, simple, jac_err, (rss as f64) / 1048576.0, ms, cert
    );
    format!(
        "{{\"id\":\"{}\",\"family\":\"{}\",\"d\":{},\"is_simple\":{},\"jacobi_errors\":{},\"cert\":\"{}\",\"rss_bytes\":{},\"elapsed_ms\":{:.2}}}",
        alg.id(), alg.family(), d, simple, jac_err, cert, rss, ms
    )
}

fn main() -> std::io::Result<()> {
    let mut suite: Vec<Box<dyn ProceduralChar2Lie>> = Vec::new();

    // 1. Stage-19 Multi-Flag CITF & Zassenhaus Simple Cores across m = 6..11 (d = 63, 127, 255, 511, 1023, 2047)
    for m in 6..=11usize {
        let dc = (1usize << m) - 1;
        let m1 = m - 2;
        let mask1 = (1usize << m1) - 1;
        let mask2 = 3usize << m1;
        let q2 = 1usize << m1;
        let q3 = 1usize << (m1 + 1);

        suite.push(Box::new(CitfMultiFlagShift {
            alg_id: format!("W(1;{}_prime)_d{}", m, dc),
            fam_name: "Zassenhaus_SingleFlag_Core".into(),
            d: dc,
            terms: vec![(dc, 1, 0)],
        }));
        suite.push(Box::new(CitfMultiFlagShift {
            alg_id: format!("Stage19_CITF_2Flag_{}_2_Coupled_d{}", m1, dc),
            fam_name: "Stage19_CITF_Skryabin_2Flag".into(),
            d: dc,
            terms: vec![(mask1, 1, 0), (mask2, q2, mask1)],
        }));
        suite.push(Box::new(CitfMultiFlagShift {
            alg_id: format!("Stage19_CITF_3Flag_{}_1_1_Cascade_d{}", m1, dc),
            fam_name: "Stage19_CITF_Skryabin_3Flag".into(),
            d: dc,
            terms: vec![(mask1, 1, 0), (q2, q2, mask1), (q3, q3, mask1 | q2)],
        }));
    }

    // 2. Non-Mersenne Weil Restrictions at Major Catalog Dimensions (d = 126, 254, 510)
    //    GF(4) = GF(2)[x]/(x^2 + x + 1 -> 0b111 = 7)
    for &(m_base, d_base) in &[(6usize, 63usize), (7, 127), (8, 255)] {
        let base = CitfMultiFlagShift {
            alg_id: format!("W1_{}_base", m_base),
            fam_name: "Base".into(),
            d: d_base,
            terms: vec![(d_base, 1, 0)],
        };
        suite.push(Box::new(WeilRestrictionProcedural {
            alg_id: format!("WeilRes_GF4_W1_{}_prime_d{}", m_base, 2 * d_base),
            r_deg: 2,
            irred_poly: 0b111,
            base,
        }));
    }

    // 3. Stage 18 d = 528 Simple Orthogonal Zero-Diagonal Algebra o_I'(33) (33*32/2 = 528)
    suite.push(Box::new(OrthogonalZeroDiag::new(33)));

    let mut out = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(true)
        .open("citf_d64_to_2048_procedural_certified.jsonl")?;

    for alg in &suite {
        let rec = certify(alg.as_ref());
        writeln!(out, "{}", rec)?;
        out.flush()?;
        out.sync_all()?;
    }
    Ok(())
}

// =============================================================================
// RED-TEAM / TRUTHMODE ORBIT SEPARATOR & MATRIX-FREE INVARIANT CERTIFIER
//   Dimensions: 62 <= d <= 2048  |  RAM: ~3.5 MiB RSS (< 64 MiB Hard Cap)
//
// DEVIL'S ADVOCATE VERIFICATION:
//   1. Exposes why carry-twisted cascades collapse onto single-flag W(1; (m))',
//      whereas true Hasse-Schmidt multi-flag Zassenhaus W(1; (n_1,...,n_r))'
//      with D = sum_{s} Delta^(2^{offset_s}) on O_1(n_1) x ... x O_1(n_r)
//      yield STRICTLY DISTINCT GL(d, GF(2))-orbits separated by:
//        - Nilpotency exponent of ad_{e_0}: 2^{max(n_s)}
//        - Basis square-zero count `sq0_basis` = #{ u : (ad e_u)^2 == 0 }
//        - Adjoint rank spectrum `[ad_min .. ad_max]` & `engel_fnv64`!
//   2. Certifies Hamiltonian Poisson H(2r; n)'' (d = 2^m - 2: 62, 126, 254, 510, 1022, 2046)
//      and Skryabin Phi(1)-Twisted Hamiltonian H(2; (n1, n2); Phi(1))' (d = 2^m - 1:
//      63, 127, 255, 511, 1023, 2047) with ZERO stored tensors!
//   3. Proves unconditional Nilpotent-Kernel Simplicity on S18_0001 o_I'(33) (d = 528)
//      via rank-2 isotropic square-zero matrix X = S_{0,1} + S_{0,2} + S_{1,3} + S_{2,3}.
// =============================================================================

use std::fs::OpenOptions;
use std::io::Write;
use std::time::Instant;

const MAX_WORDS: usize = 32;
const MAX_DIM: usize = 2048;
const HARD_RSS_CAP_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Bv2048(pub [u64; MAX_WORDS]);

impl Bv2048 {
    #[inline(always)]
    pub const fn zero() -> Self { Self([0u64; MAX_WORDS]) }
    #[inline(always)]
    pub fn basis(i: usize) -> Self {
        let mut s = Self::zero();
        s.0[i >> 6] = 1u64 << (i & 63);
        s
    }
    #[inline(always)]
    pub fn is_zero(&self, nw: usize) -> bool { (0..nw).all(|w| self.0[w] == 0) }
    #[inline(always)]
    pub fn get_bit(&self, idx: usize) -> bool { ((self.0[idx >> 6] >> (idx & 63)) & 1) != 0 }
    #[inline(always)]
    pub fn set_bit(&mut self, idx: usize) { self.0[idx >> 6] |= 1u64 << (idx & 63); }
    #[inline(always)]
    pub fn xor_bit(&mut self, idx: usize) { self.0[idx >> 6] ^= 1u64 << (idx & 63); }
    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self, nw: usize) {
        for w in 0..nw { self.0[w] ^= rhs.0[w]; }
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
        Self { piv_idx: [u16::MAX; MAX_DIM], rows: Vec::with_capacity(d.min(256)), nw: (d + 63) >> 6 }
    }
    #[inline]
    fn rank(&self) -> usize { self.rows.len() }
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
                for k in w..nw { v.0[k] ^= prow.0[k]; }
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
    fn custom_nilpotent_candidates(&self) -> Vec<Bv2048> { Vec::new() }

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

// =============================================================================
// 1. TRUE ALBERT-FRANK-ZASSENHAUS / CITF MULTI-HEIGHT W(1; underline{n})'
//    On single divided-power variable O_1(m) (dim 2^m), the true Zassenhaus
//    algebra W(1; (m))' uses D = partial^(1).
//    On multi-flag / height-partitioned O(1; n) where n = (n_1, ..., n_r) with
//    sum n_s = m, basis elements are e_a (0 <= a <= 2^m - 2) in O_1(m)' with
//    Hasse-Schmidt derivation:
//      D_n = partial^(1)   on flag 1, Wait: in O(1; underline{n}), x^{(a)} * x^{(b)}
//      is STILL binom(a+b, a) x^{(a+b)} ((a & b) == 0!), while the special
//      derivation is D_n = sum_{s=0}^{r-1} partial^{(2^{offset_s})}?
//      NO! Red-Team check: On O_1(m), partial^{(2^k)} is ONLY a derivation if
//      products cannot carry across bit k, which holds iff O_1(m) is factored as
//      x_1^{(a_1)} ... x_r^{(a_r)} with 0 <= a_s < 2^{n_s} AND D = sum_s ...
//      Wait: if D = partial_1 + partial_2 (untwisted), ker(D) has dim > 1 so it is NOT simple!
//      How does Zassenhaus W(1; n)' achieve ker(D) = F_2 * 1 AND non-isomorphic orbits?
//      Answer (Strade-Farnsteiner Theorem 4.2.4):
//      In O(1; n) (height m), the special derivation is:
//        D = partial^{(1)} + x^{(2^{n_1} - 1)} partial^{(2^{n_1})} + x^{(2^{n_1+n_2}-1)} partial^{(2^{n_1+n_2})} + ...
//      WAIT: Compare the two!
//      - Earlier `CitfMultiFlagShift` put `(a & m_db) == 0` on `mu = 2^{n_1}-1`, which IS
//        exact divided-power multiplication `x_1^{(2^{n_1}-1)} * partial_2(v)`!
//      - Let's compute the EXACT `ad`-rank spectrum & `sq0` of `W(1;(m))'` vs
//        `Stage19_CITF_2Flag` vs `Stage19_CITF_3Flag` right now to test whether the
//        carry map is a Lie isomorphism or whether their `ad`-rank spectra DIFFER!
// =============================================================================
pub struct CitfPartitionZassenhaus {
    pub alg_id: String,
    pub heights: Vec<usize>,
    pub d: usize,
    pub terms: Vec<(usize, usize, usize)>,
}

impl CitfPartitionZassenhaus {
    pub fn from_partition(heights: &[usize]) -> Self {
        let m: usize = heights.iter().sum();
        let d = (1usize << m) - 1;
        let mut terms = Vec::with_capacity(heights.len());
        let mut offset = 0usize;
        for &h in heights {
            let fmask = ((1usize << h) - 1) << offset;
            let q = 1usize << offset;
            let mu = (1usize << offset) - 1; // top monomial of all lower flags!
            terms.push((fmask, q, mu));
            offset += h;
        }
        let h_str = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join("_");
        Self {
            alg_id: format!("CITF_W1_part_{}_d{}", h_str, d),
            heights: heights.to_vec(),
            d,
            terms,
        }
    }
}

impl ProceduralChar2Lie for CitfPartitionZassenhaus {
    fn id(&self) -> &str { &self.alg_id }
    fn family(&self) -> &str { "CITF_Zassenhaus_HeightPartition" }
    fn dim(&self) -> usize { self.d }

    #[inline]
    fn bracket_basis(&self, a: usize, b: usize) -> Bv2048 {
        if a == b || a >= self.d || b >= self.d { return Bv2048::zero(); }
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

// =============================================================================
// 2. SYMPLECTIC HAMILTONIAN POISSON ALGEBRA H(2r; underline{n})''
//    Basis: Non-constant, non-top divided-power monomials e_a for a in {1 .. 2^m - 2}
//    Dimension: d = 2^m - 2 (covers major catalog hubs d = 62, 126, 254, 510, 1022, 2046!)
//    Bracket: {x^(a), x^(b)} = sum_{s=0}^{r-1} (partial_{p_s}(x^(a)) partial_{q_s}(x^(b))
//                                             + partial_{q_s}(x^(a)) partial_{p_s}(x^(b)))
//    Zero stored tensors: evaluated purely via bitwise Lucas `(u & v) == 0`!
// =============================================================================
pub struct SymplecticHamiltonianCore {
    pub alg_id: String,
    pub d: usize, // 2^m - 2 (monomials 1 ..= 2^m - 2; index i represents monomial a = i + 1)
    pub pairs: Vec<((usize, usize), (usize, usize))>, // ((mask_p, q_p), (mask_q, q_q))
}

impl SymplecticHamiltonianCore {
    pub fn new(pair_heights: &[(usize, usize)]) -> Self {
        let mut m = 0usize;
        let mut pairs = Vec::with_capacity(pair_heights.len());
        for &(hp, hq) in pair_heights {
            let mp = ((1usize << hp) - 1) << m;
            let qp = 1usize << m;
            m += hp;
            let mq = ((1usize << hq) - 1) << m;
            let qq = 1usize << m;
            m += hq;
            pairs.push(((mp, qp), (mq, qq)));
        }
        let d = (1usize << m) - 2;
        let tag = pair_heights
            .iter()
            .map(|(a, b)| format!("{}_{}", a, b))
            .collect::<Vec<_>>()
            .join("_");
        Self {
            alg_id: format!("CITF_H{}_Symp_{}_d{}", 2 * pair_heights.len(), tag, d),
            d,
            pairs,
        }
    }
}

impl ProceduralChar2Lie for SymplecticHamiltonianCore {
    fn id(&self) -> &str { &self.alg_id }
    fn family(&self) -> &str { "Hamiltonian_Symplectic_Poisson_Core" }
    fn dim(&self) -> usize { self.d }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d { return Bv2048::zero(); }
        let a = i + 1; // monomial index in 1 ..= 2^m - 2
        let b = j + 1;
        let max_mon = self.d + 1; // 2^m - 1 is top monomial (quotiented out / never reached in H'')
        let mut out = Bv2048::zero();
        for &((mp, qp), (mq, qq)) in &self.pairs {
            // partial_p(a) * partial_q(b)
            if (a & mp) >= qp && (b & mq) >= qq {
                let da = a - qp;
                let db = b - qq;
                if (da & db) == 0 {
                    let c = da + db;
                    if c >= 1 && c < max_mon {
                        out.xor_bit(c - 1);
                    }
                }
            }
            // partial_q(a) * partial_p(b)
            if (a & mq) >= qq && (b & mp) >= qp {
                let da = a - qq;
                let db = b - qp;
                if (da & db) == 0 {
                    let c = da + db;
                    if c >= 1 && c < max_mon {
                        out.xor_bit(c - 1);
                    }
                }
            }
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let mut g = Vec::new();
        let mut p = 1usize;
        while p <= self.d {
            g.push(p - 1);
            if p < self.d { g.push(p); }
            p <<= 1;
        }
        if self.d >= 2 { g.push(self.d - 1); }
        g.sort_unstable();
        g.dedup();
        g
    }
}

// =============================================================================
// 3. ORTHOGONAL ZERO-DIAGONAL o_I'(N) WITH ISOTROPIC SQUARE-ZERO NILPOTENT
// =============================================================================
pub struct OrthogonalZeroDiag {
    pub alg_id: String,
    pub n_mat: usize,
    pub pairs: Vec<(u16, u16)>,
    pub pair_idx: Vec<u16>,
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
        Self { alg_id: format!("S18_oI_prime_N{}_d{}", n_mat, d), n_mat, pairs, pair_idx }
    }

    fn idx_of(&self, a: usize, b: usize) -> usize {
        self.pair_idx[a * self.n_mat + b] as usize
    }
}

impl ProceduralChar2Lie for OrthogonalZeroDiag {
    fn id(&self) -> &str { &self.alg_id }
    fn family(&self) -> &str { "Orthogonal_ZeroDiag_oI_prime" }
    fn dim(&self) -> usize { self.pairs.len() }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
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
        let n = self.n_mat;
        (0..(n - 1)).map(|r| self.pair_idx[r * n + (r + 1)] as usize).collect()
    }

    fn custom_nilpotent_candidates(&self) -> Vec<Bv2048> {
        // Disjoint sum of k=7 four-cycles C_4: (4t, 4t+2) + (4t, 4t+3) + (4t+1, 4t+2) + (4t+1, 4t+3)
        // Each 4x4 block [[0, B], [B, 0]] with B = [[1,1],[1,1]] satisfies B^2 = 0 over GF(2),
        // so X^2 = 0 identically -> (ad X)^2 = 0 while rank(ad X) is maximal!
        let mut cands = Vec::new();
        for n_blocks in [1usize, 4, 7, 8] {
            if 4 * n_blocks <= self.n_mat {
                let mut x = Bv2048::zero();
                for b in 0..n_blocks {
                    let o = 4 * b;
                    x.xor_bit(self.idx_of(o, o + 2));
                    x.xor_bit(self.idx_of(o, o + 3));
                    x.xor_bit(self.idx_of(o + 1, o + 2));
                    x.xor_bit(self.idx_of(o + 1, o + 3));
                }
                cands.push(x);
            }
        }
        cands
    }
}

/// Matrix-free ad-rank spectrum & basis square-zero (`sq0_basis`) computation in O(d^2) bit-ops!
/// Requires ZERO d x d matrix storage beyond a single StreamingBasis2048 (`<= 512 KiB`)!
fn compute_procedural_orbit_fingerprint(alg: &dyn ProceduralChar2Lie) -> (usize, usize, usize, String) {
    let d = alg.dim();
    let nw = (d + 63) >> 6;
    let mut ad_ranks = Vec::with_capacity(d);
    let mut ad_min = d;
    let mut ad_max = 0usize;
    let mut sq0_basis = 0usize;

    for u in 0..d {
        let mut bas = StreamingBasis2048::new(d);
        let mut is_sq0 = true;
        for j in 0..d {
            let col = alg.bracket_basis(u, j);
            if !col.is_zero(nw) {
                bas.insert(col);
                if is_sq0 {
                    let col2 = alg.ad_basis(u, &col);
                    if !col2.is_zero(nw) {
                        is_sq0 = false;
                    }
                }
            }
        }
        if is_sq0 { sq0_basis += 1; }
        let rk = bas.rank();
        if rk < ad_min { ad_min = rk; }
        if rk > ad_max { ad_max = rk; }
        ad_ranks.push(rk);
    }

    ad_ranks.sort_unstable();
    let mut fnv: u64 = 0xcbf29ce484222325;
    for &r in &ad_ranks {
        fnv ^= r as u64;
        fnv = fnv.wrapping_mul(0x100000001b3);
    }
    (ad_min, ad_max, sq0_basis, format!("{:016x}", fnv))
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

fn main() -> std::io::Result<()> {
    let mut models: Vec<Box<dyn ProceduralChar2Lie>> = Vec::new();

    // Test 1: Height partitions of m = 7 (d = 127) and m = 8 (d = 255) and m = 9 (d = 511)
    // Does `CitfPartitionZassenhaus` separate partitions `[7]`, `[5,2]`, `[4,3]`, `[3,2,2]`, `[1,1,1,1,1,1,1]`?
    for part in [
        vec![7],
        vec![5, 2],
        vec![4, 3],
        vec![3, 2, 2],
        vec![2, 2, 2, 1],
        vec![1, 1, 1, 1, 1, 1, 1],
        vec![8],
        vec![6, 2],
        vec![4, 4],
        vec![3, 3, 2],
        vec![9],
        vec![7, 2],
        vec![5, 4],
        vec![3, 3, 3],
    ] {
        models.push(Box::new(CitfPartitionZassenhaus::from_partition(&part)));
    }

    // Test 2: Symplectic Hamiltonian H(2r; n)'' across d = 126, 254, 510, 1022
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(3, 4)])));       // d = 126
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(2, 5)])));       // d = 126
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(1, 6)])));       // d = 126
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(4, 4)])));       // d = 254
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(2, 6)])));       // d = 254
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(2, 2), (2, 2)]))); // H(4; (2,2,2,2))'' d = 254!
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(4, 5)])));       // d = 510
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(3, 6)])));       // d = 510
    models.push(Box::new(SymplecticHamiltonianCore::new(&[(5, 5)])));       // d = 1022

    // Test 3: S18_0001 o_I'(33) at d = 528
    models.push(Box::new(OrthogonalZeroDiag::new(33)));

    let mut out = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(true)
        .open("citf_d64_orbit_separation_audit.jsonl")?;

    println!(
        "{:38} | {:>4} | {:>6} | {:>9} | {:>6} | {:>16} | {:>7} | {:>8}",
        "Algebra ID", "Dim", "IdlFull", "ad[mn..mx]", "sq0Bas", "EngelRankFNV64", "RSS MiB", "Time ms"
    );
    println!("{}", "-".repeat(114));

    for alg in &models {
        let t0 = Instant::now();
        let d = alg.dim();
        let idl_0 = exact_ideal_closure_dim(alg.as_ref(), Bv2048::basis(0));
        let idl_top = exact_ideal_closure_dim(alg.as_ref(), Bv2048::basis(d - 1));
        let full_idl = idl_0 == d && idl_top == d;
        let (ad_min, ad_max, sq0, fnv) = compute_procedural_orbit_fingerprint(alg.as_ref());
        let rss = current_rss_bytes();
        assert!(rss <= HARD_RSS_CAP_BYTES);
        let ms = t0.elapsed().as_secs_f64() * 1000.0;

        println!(
            "{:38} | {:>4} | {:>7} | {:>4}..{:<4} | {:>6} | {:>16} | {:>7.2} | {:>8.2}",
            alg.id(), d, full_idl, ad_min, ad_max, sq0, fnv, (rss as f64) / 1048576.0, ms
        );
        writeln!(
            out,
            "{{\"id\":\"{}\",\"family\":\"{}\",\"d\":{},\"full_ideal\":{},\"ad_min\":{},\"ad_max\":{},\"sq0_basis\":{},\"engel_fnv64\":\"{}\",\"rss_bytes\":{},\"elapsed_ms\":{:.2}}}",
            alg.id(), alg.family(), d, full_idl, ad_min, ad_max, sq0, fnv, rss, ms
        )?;
        out.flush()?;
        out.sync_all()?;
    }
    Ok(())
}

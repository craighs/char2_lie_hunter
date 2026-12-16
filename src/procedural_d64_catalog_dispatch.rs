#![deny(warnings)]
#![allow(dead_code)]
#![forbid(unsafe_code)]

//! ============================================================================
//! MODULE: src/procedural_d64_catalog_dispatch.rs
//!
//! Matrix-free procedural characteristic-2 (GF(2)) Lie algebra operators and
//! catalog dispatcher for dimensions `d <= 2048` (`64 <= d <= 2048`, plus
//! base cores such as `d = 3` and `d = 63`).
//!
//! Zero external crate dependencies (`std` only), `#![forbid(unsafe_code)]`,
//! compatible with both native targets and `wasm32-unknown-unknown`, and
//! engineered to stay well under `32 MiB` RSS with zero dense structure tables.
//!
//! Covered procedural families:
//!   1. Stage-19 Modified-CITF Skryabin MSB Strata (`ShallowOrth`, `Decoupled`,
//!      `Coupled`, `ChainDet1`) for `d = 63, 127, 255, 511, 1023, 2047`.
//!   2. Zassenhaus `W(1; n)'` (`d = 2^n - 1`) & General Cartan `W(m; N)`
//!      (`d = m * 2^|N|`).
//!   3. Volume-Twisted Special `svect_{exp}(m; N)` (`d = (m - 1) * 2^|N|`),
//!      Symplectic Hamiltonian `H(2r; N)''` (`d = 2^|N| - 2`),
//!      Divided-Power Poisson `CarryPoissonDGrid` (`H(2; N; Phi(1))'`, `PG`,
//!      `Alt_Kap2`, `CarryDiag_Alt_Kap2_Diag`), Wilson-Skryabin `SkryabinTypeI`,
//!      `KaplanskyType1`, and `JurmanBiZassenhaus`.
//!   4. Darboux Contact `K(2r + 1; N)'` (`d = 2^|N|` for odd `r`,
//!      `d = 2^|N| - 1` for even `r`, including `S18_0009` at `d = 2048`).
//!   5. Classical & Kaplansky Quadrics:
//!      - `OrthogonalZeroDiag` `o_I'(N)` (`d = N(N - 1)/2`, incl. `S18_0001` `d = 528`)
//!      - `KaplanskyKap3Arf` quadric/symplectic transvection algebras
//!        (`d = 120, 136, 255, 496, 528, 1023`)
//!      - `PslGf2` `psl_n(GF(2))` (`d = n^2 - 1` odd `n`, `d = n^2 - 2` even `n`
//!        with exact procedural center quotient by `F_2 * I_n`)
//!   6. Generic `WeilRestrictionGf2r` wrapper `Res_{GF(2^r)/GF(2)}(B)` using
//!      Rabin-certified irreducible polynomials over `GF(2)` for `r in 2..=16`
//!      (plus `r in {17, 21, 24, 32, 48, 64, 128}`) and base 3D central-simple
//!      cross-product `SimpleCrossProductL3`.
//! ============================================================================

/// Number of 64-bit words in `Bv2048` (`32 * 64 = 2048` bits = 256 bytes on stack).
pub const MAX_WORDS: usize = 32;

/// Maximum supported Lie algebra dimension (`2048`).
pub const MAX_DIM: usize = 2048;

// ============================================================================
// SECTION 1: Stack-Allocated 2048-Bit GF(2) Vector, Streaming Echelon & PRNG
// ============================================================================

/// Fixed stack-allocated 2048-bit GF(2) vector (`256` bytes, zero heap).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Bv2048(pub [u64; MAX_WORDS]);

impl Bv2048 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self([0u64; MAX_WORDS])
    }

    #[inline(always)]
    pub fn basis(idx: usize) -> Self {
        let mut s = Self::zero();
        let w = idx >> 6;
        if w < MAX_WORDS {
            s.0[w] = 1u64 << (idx & 63);
        }
        s
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        let mut w = 0usize;
        while w < MAX_WORDS {
            if self.0[w] != 0 {
                return false;
            }
            w += 1;
        }
        true
    }

    #[inline(always)]
    pub fn is_zero_nw(&self, nw: usize) -> bool {
        let limit = if nw < MAX_WORDS { nw } else { MAX_WORDS };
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
    pub fn get_bit(&self, idx: usize) -> bool {
        let w = idx >> 6;
        w < MAX_WORDS && ((self.0[w] >> (idx & 63)) & 1) != 0
    }

    #[inline(always)]
    pub fn set_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w < MAX_WORDS {
            self.0[w] |= 1u64 << (idx & 63);
        }
    }

    #[inline(always)]
    pub fn xor_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w < MAX_WORDS {
            self.0[w] ^= 1u64 << (idx & 63);
        }
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        let mut w = 0usize;
        while w < MAX_WORDS {
            self.0[w] ^= rhs.0[w];
            w += 1;
        }
    }

    #[inline(always)]
    pub fn xor_assign_nw(&mut self, rhs: &Self, nw: usize) {
        let limit = if nw < MAX_WORDS { nw } else { MAX_WORDS };
        let mut w = 0usize;
        while w < limit {
            self.0[w] ^= rhs.0[w];
            w += 1;
        }
    }

    #[inline(always)]
    pub fn popcount(&self) -> u32 {
        let mut acc = 0u32;
        let mut w = 0usize;
        while w < MAX_WORDS {
            acc += self.0[w].count_ones();
            w += 1;
        }
        acc
    }

    #[inline(always)]
    pub fn first_set_bit(&self) -> Option<usize> {
        let mut w = 0usize;
        while w < MAX_WORDS {
            let v = self.0[w];
            if v != 0 {
                return Some((w << 6) + (v.trailing_zeros() as usize));
            }
            w += 1;
        }
        None
    }

    #[inline(always)]
    pub fn for_each_set_bit<F: FnMut(usize)>(&self, nw: usize, mut f: F) {
        let limit = if nw < MAX_WORDS { nw } else { MAX_WORDS };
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

/// Compact streaming GF(2) echelon basis over `Bv2048` (`<= 512 KiB` peak RAM at `d = 2048`).
pub struct StreamingBasis2048 {
    piv_idx: [u16; MAX_DIM],
    rows: Vec<Bv2048>,
    nw: usize,
    dim: usize,
}

impl StreamingBasis2048 {
    pub fn new(d: usize) -> Self {
        assert!(d <= MAX_DIM);
        Self {
            piv_idx: [u16::MAX; MAX_DIM],
            rows: Vec::with_capacity(d.min(256)),
            nw: (d + 63) >> 6,
            dim: d,
        }
    }

    #[inline]
    pub fn rank(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    pub fn insert(&mut self, mut v: Bv2048) -> bool {
        let nw = self.nw;
        for w in 0..nw {
            while v.0[w] != 0 {
                let tz = v.0[w].trailing_zeros() as usize;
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
            }
        }
        false
    }
}

/// Deterministic SplitMix64 PRNG (zero external crates, WASM-safe).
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

    fn random_dense_bv(&mut self, d: usize) -> Bv2048 {
        let mut out = Bv2048::zero();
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

    fn random_sparse_bv(&mut self, d: usize, weight: usize) -> Bv2048 {
        let mut out = Bv2048::zero();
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

// ============================================================================
// SECTION 2: Audit Summary & ProceduralLieD64 Trait
// ============================================================================

/// Summary returned by `ProceduralLieD64::audit_connected_perfect_z0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProceduralD64AuditSummary {
    pub id: String,
    pub dim: usize,
    pub derived_dim: usize,
    pub center_dim: usize,
    pub ideal_closure_e0_dim: usize,
    pub connected_single_component: bool,
    pub alt_violations: usize,
    pub sym_violations: usize,
    pub jacobi_checked: usize,
    pub jacobi_violations: usize,
    pub is_perfect_z0_connected: bool,
}

/// Matrix-free procedural characteristic-2 Lie algebra trait for `d <= 2048`.
pub trait ProceduralLieD64: Send + Sync {
    fn id(&self) -> &str;
    fn dim(&self) -> usize;
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048;

    #[inline]
    fn ad_basis(&self, i: usize, v: &Bv2048) -> Bv2048 {
        let d = self.dim();
        let nw = (d + 63) >> 6;
        let mut out = Bv2048::zero();
        if i >= d {
            return out;
        }
        v.for_each_set_bit(nw, |j| {
            if j < d && j != i {
                let b = self.bracket_basis(i, j);
                out.xor_assign_nw(&b, nw);
            }
        });
        out
    }

    fn bracket_vecs(&self, u: &Bv2048, v: &Bv2048) -> Bv2048 {
        let d = self.dim();
        let nw = (d + 63) >> 6;
        let mut out = Bv2048::zero();
        u.for_each_set_bit(nw, |i| {
            if i < d {
                let term = self.ad_basis(i, v);
                out.xor_assign_nw(&term, nw);
            }
        });
        out
    }

    fn fast_generators(&self) -> Vec<usize>;

    /// Matrix-free audit checking alternation, symmetry, generator + randomized
    /// Freivalds Jacobi identity, exact `derived_dim`, exact `center_dim`, and
    /// single-component ideal transitivity (`ideal_closure(e_0) == d`).
    fn audit_connected_perfect_z0(&self) -> ProceduralD64AuditSummary {
        let d = self.dim();
        let nw = (d + 63) >> 6;
        let gens = self.fast_generators();

        // 1. Alternation: [e_i, e_i] == 0 for all i in 0..d
        let mut alt_violations = 0usize;
        for i in 0..d {
            if !self.bracket_basis(i, i).is_zero_nw(nw) {
                alt_violations += 1;
            }
        }

        // 2. Symmetry: [e_i, e_j] == [e_j, e_i]
        let mut sym_violations = 0usize;
        let mut rng = SplitMix64::new(0xC21E_D640_1234_5678 ^ ((d as u64).wrapping_mul(0x9E37_79B9)));
        if d <= 256 {
            for i in 0..d {
                for j in (i + 1)..d {
                    if self.bracket_basis(i, j) != self.bracket_basis(j, i) {
                        sym_violations += 1;
                    }
                }
            }
        } else {
            for &g in &gens {
                if g < d {
                    for j in 0..d {
                        if self.bracket_basis(g, j) != self.bracket_basis(j, g) {
                            sym_violations += 1;
                        }
                    }
                }
            }
            for _ in 0..4096 {
                let i = rng.next_index(d);
                let j = rng.next_index(d);
                if self.bracket_basis(i, j) != self.bracket_basis(j, i) {
                    sym_violations += 1;
                }
            }
        }

        // 3. Generator + Randomized Freivalds Jacobi Verification
        let mut jacobi_checked = 0usize;
        let mut jacobi_violations = 0usize;

        // 3a. Basis generator triples (e_g, e_i, e_j)
        let gen_samples = if d <= 256 { 256 } else { 192 };
        for s in 0..gen_samples {
            let g = if !gens.is_empty() {
                gens[s % gens.len()] % d
            } else {
                rng.next_index(d)
            };
            let i = rng.next_index(d);
            let j = rng.next_index(d);
            let t1 = self.ad_basis(j, &self.bracket_basis(g, i));
            let t2 = self.ad_basis(g, &self.bracket_basis(i, j));
            let t3 = self.ad_basis(i, &self.bracket_basis(j, g));
            let mut sum = t1;
            sum.xor_assign_nw(&t2, nw);
            sum.xor_assign_nw(&t3, nw);
            jacobi_checked += 1;
            if !sum.is_zero_nw(nw) {
                jacobi_violations += 1;
            }
        }

        // 3b. Sparse-vector Freivalds triples (weight ~ 16..24, fast even at d = 2048)
        let sparse_trials = 32usize;
        for _ in 0..sparse_trials {
            let u = rng.random_sparse_bv(d, 20);
            let v = rng.random_sparse_bv(d, 20);
            let w = rng.random_sparse_bv(d, 20);
            let uv = self.bracket_vecs(&u, &v);
            let vw = self.bracket_vecs(&v, &w);
            let wu = self.bracket_vecs(&w, &u);
            let mut sum = self.bracket_vecs(&uv, &w);
            let b = self.bracket_vecs(&vw, &u);
            let c = self.bracket_vecs(&wu, &v);
            sum.xor_assign_nw(&b, nw);
            sum.xor_assign_nw(&c, nw);
            jacobi_checked += 1;
            if !sum.is_zero_nw(nw) {
                jacobi_violations += 1;
            }
        }

        // 3c. Full-dense Freivalds triples (tests linear combinations over all d basis vectors)
        let dense_trials = if d <= 256 {
            6
        } else if d <= 600 {
            2
        } else {
            1
        };
        for _ in 0..dense_trials {
            let u = rng.random_dense_bv(d);
            let v = rng.random_dense_bv(d);
            let w = rng.random_dense_bv(d);
            let uv = self.bracket_vecs(&u, &v);
            let vw = self.bracket_vecs(&v, &w);
            let wu = self.bracket_vecs(&w, &u);
            let mut sum = self.bracket_vecs(&uv, &w);
            let b = self.bracket_vecs(&vw, &u);
            let c = self.bracket_vecs(&wu, &v);
            sum.xor_assign_nw(&b, nw);
            sum.xor_assign_nw(&c, nw);
            jacobi_checked += 1;
            if !sum.is_zero_nw(nw) {
                jacobi_violations += 1;
            }
        }

        // 4. Exact derived_dim = dim([L, L])
        let mut der_bas = StreamingBasis2048::new(d);
        let mut seen_gen = vec![false; d];
        for &g in &gens {
            if g < d && !seen_gen[g] {
                seen_gen[g] = true;
                for j in 0..d {
                    if j != g {
                        let b = self.bracket_basis(g, j);
                        if !b.is_zero_nw(nw) {
                            der_bas.insert(b);
                            if der_bas.rank() == d {
                                break;
                            }
                        }
                    }
                }
                if der_bas.rank() == d {
                    break;
                }
            }
        }
        if der_bas.rank() < d {
            'outer_der: for i in 0..d {
                if seen_gen[i] {
                    continue;
                }
                for j in (i + 1)..d {
                    let b = self.bracket_basis(i, j);
                    if !b.is_zero_nw(nw) {
                        der_bas.insert(b);
                        if der_bas.rank() == d {
                            break 'outer_der;
                        }
                    }
                }
            }
        }
        let derived_dim = der_bas.rank();

        // 5. Exact center_dim = dim { x in L : [e_i, x] = 0 for all i }
        //    We insert rows of ad_{e_i}^T (equations on x) into a streaming basis;
        //    center_dim == d - rank(equations). Checking generators first hits rank == d immediately.
        let mut z_eq_bas = StreamingBasis2048::new(d);
        let mut cols_buf = vec![Bv2048::zero(); d];
        let mut checked_row = vec![false; d];

        let process_center_row = |i: usize, bas: &mut StreamingBasis2048, cols: &mut [Bv2048]| {
            for j in 0..d {
                cols[j] = if i == j {
                    Bv2048::zero()
                } else {
                    self.bracket_basis(i, j)
                };
            }
            for k in 0..d {
                let mut eq_row = Bv2048::zero();
                let mut any = false;
                for j in 0..d {
                    if cols[j].get_bit(k) {
                        eq_row.set_bit(j);
                        any = true;
                    }
                }
                if any {
                    bas.insert(eq_row);
                    if bas.rank() == d {
                        return;
                    }
                }
            }
        };

        for &g in &gens {
            if g < d && !checked_row[g] {
                checked_row[g] = true;
                process_center_row(g, &mut z_eq_bas, &mut cols_buf);
                if z_eq_bas.rank() == d {
                    break;
                }
            }
        }
        if z_eq_bas.rank() < d {
            for i in 0..d {
                if !checked_row[i] {
                    process_center_row(i, &mut z_eq_bas, &mut cols_buf);
                    if z_eq_bas.rank() == d {
                        break;
                    }
                }
            }
        }
        let center_dim = d - z_eq_bas.rank();

        // 6. Exact ideal_closure(e_0) via generator-first BFS then exhaustive fallback
        let ideal_closure_e0_dim = exact_ideal_closure_dim(self, Bv2048::basis(0), &gens);
        let connected_single_component = ideal_closure_e0_dim == d;

        let is_perfect_z0_connected = derived_dim == d
            && center_dim == 0
            && connected_single_component
            && alt_violations == 0
            && sym_violations == 0
            && jacobi_violations == 0;

        ProceduralD64AuditSummary {
            id: self.id().to_string(),
            dim: d,
            derived_dim,
            center_dim,
            ideal_closure_e0_dim,
            connected_single_component,
            alt_violations,
            sym_violations,
            jacobi_checked,
            jacobi_violations,
            is_perfect_z0_connected,
        }
    }
}

/// Computes exact ideal closure dimension generated by `seed` in `alg`.
pub fn exact_ideal_closure_dim(
    alg: &(impl ProceduralLieD64 + ?Sized),
    seed: Bv2048,
    fast_gens: &[usize],
) -> usize {
    let d = alg.dim();
    let nw = (d + 63) >> 6;
    if d == 0 || seed.is_zero_nw(nw) {
        return 0;
    }
    let mut bas = StreamingBasis2048::new(d);
    let mut queue = Vec::with_capacity(d.min(256));
    bas.insert(seed);
    queue.push(seed);

    let mut qh = 0usize;
    while qh < queue.len() && bas.rank() < d {
        let v = queue[qh];
        qh += 1;
        for &g in fast_gens {
            if g < d {
                let w = alg.ad_basis(g, &v);
                if !w.is_zero_nw(nw) && bas.insert(w) {
                    queue.push(w);
                    if bas.rank() == d {
                        return d;
                    }
                }
            }
        }
    }

    let mut fqh = 0usize;
    while fqh < queue.len() && bas.rank() < d {
        let v = queue[fqh];
        fqh += 1;
        for i in 0..d {
            let w = alg.ad_basis(i, &v);
            if !w.is_zero_nw(nw) && bas.insert(w) {
                queue.push(w);
                if bas.rank() == d {
                    return d;
                }
            }
        }
    }
    bas.rank()
}

fn canonical_id_or(passed_id: &str, fallback: String) -> String {
    if passed_id.is_empty() {
        fallback
    } else {
        passed_id.to_string()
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
// SECTION 3.1: Stage-19 Modified-CITF Skryabin MSB Strata (`Stage19_CITF_*`)
// ============================================================================

/// Exact MSB-first multi-flag Skryabin orthogonal-symplectic divided-power
/// Lie algebra on `O_r(h_0, ..., h_{r-1}) / F_2*1` (`d = 2^m - 1`, `m <= 11`).
///
/// Four canonical determinant-1 infinite strata:
///   1. `ShallowOrth` `[m-2, 2]`    : `D_0^D_1 + D_1*D_1`
///   2. `Decoupled`   `[m-2, 1, 1]` : `D_0*D_0 + D_1^D_2`
///   3. `Coupled`     `[m-3, 2, 1]` : `D_0*D_0 + D_0^D_2 + D_1*D_1`
///   4. `ChainDet1`   `[m-4, 2, 2]` : `D_0*D_0 + D_0^D_1 + D_1^D_2` (`m >= 6`)
#[derive(Clone, Debug)]
pub struct Stage19CitfMsb {
    pub alg_id: String,
    pub heights: Vec<usize>,
    pub d: usize,
    pub flag_masks: Vec<usize>,
    pub flag_shifts: Vec<usize>,
    pub symp_edges: Vec<(usize, usize)>,
    pub orth_diag: Vec<usize>,
}

impl Stage19CitfMsb {
    pub fn new_msb(
        alg_id: String,
        heights: &[usize],
        symp_edges: &[(usize, usize)],
        orth_diag: &[usize],
    ) -> Self {
        let m: usize = heights.iter().sum();
        assert!((5..=11).contains(&m), "Stage19CitfMsb requires 5 <= m <= 11");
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
            heights: heights.to_vec(),
            d,
            flag_masks,
            flag_shifts,
            symp_edges: symp_edges.to_vec(),
            orth_diag: orth_diag.to_vec(),
        }
    }

    pub fn shallow_orth(m: usize, passed_id: &str) -> Self {
        let d = (1usize << m) - 1;
        let id = canonical_id_or(passed_id, format!("Stage19_CITF_d{d}_{}_2_ShallowOrth", m - 2));
        Self::new_msb(id, &[m - 2, 2], &[(0, 1)], &[1])
    }

    pub fn decoupled(m: usize, passed_id: &str) -> Self {
        let d = (1usize << m) - 1;
        let id = canonical_id_or(passed_id, format!("Stage19_CITF_d{d}_{}_1_1_Decoupled", m - 2));
        Self::new_msb(id, &[m - 2, 1, 1], &[(1, 2)], &[0])
    }

    pub fn coupled(m: usize, passed_id: &str) -> Self {
        let d = (1usize << m) - 1;
        let id = canonical_id_or(passed_id, format!("Stage19_CITF_d{d}_{}_2_1_Coupled", m - 3));
        Self::new_msb(id, &[m - 3, 2, 1], &[(0, 2)], &[0, 1])
    }

    pub fn chain_det1(m: usize, passed_id: &str) -> Self {
        assert!(m >= 6, "ChainDet1 requires m >= 6");
        let d = (1usize << m) - 1;
        let id = canonical_id_or(passed_id, format!("Stage19_CITF_d{d}_{}_2_2_ChainDet1", m - 4));
        Self::new_msb(id, &[m - 4, 2, 2], &[(0, 1), (1, 2)], &[0])
    }
}

impl ProceduralLieD64 for Stage19CitfMsb {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d {
            return Bv2048::zero();
        }
        let a = i + 1;
        let b = j + 1;
        let mut out = Bv2048::zero();

        for &(p, q) in &self.symp_edges {
            let (mp, qp) = (self.flag_masks[p], self.flag_shifts[p]);
            let (mq, qq) = (self.flag_masks[q], self.flag_shifts[q]);
            if (a & mp) >= qp && (b & mq) >= qq {
                let da = a - qp;
                let db = b - qq;
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= self.d {
                        out.xor_bit(s - 1);
                    }
                }
            }
            if (a & mq) >= qq && (b & mp) >= qp {
                let da = a - qq;
                let db = b - qp;
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= self.d {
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
                    if s >= 1 && s <= self.d {
                        out.xor_bit(s - 1);
                    }
                }
            }
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        power_of_two_generators(self.d)
    }
}

// ============================================================================
// SECTION 3.2: Zassenhaus W(1; n)' & General Cartan W(m; N)
// ============================================================================

/// Zassenhaus Simple Derived Lie Algebra `W(1; n)'` (`d = 2^n - 1`, `2 <= n <= 11`).
/// Basis `e_a = x^{(a)} d/dx` (`0 <= a <= 2^n - 2`), carry-zero Kummer rule:
/// `[e_a, e_b] = ([b >= 1 && (a & (b - 1)) == 0] ^ [a >= 1 && (b & (a - 1)) == 0]) e_{a+b-1}`.
#[derive(Clone, Debug)]
pub struct ZassenhausW1Prime {
    pub alg_id: String,
    pub n_bits: usize,
    pub d: usize,
}

impl ZassenhausW1Prime {
    pub fn new_with_id(passed_id: &str, n_bits: usize) -> Self {
        assert!((2..=11).contains(&n_bits), "ZassenhausW1Prime requires 2 <= n <= 11");
        let d = (1usize << n_bits) - 1;
        let alg_id = canonical_id_or(passed_id, format!("W(1;{n_bits})'_d{d}"));
        Self { alg_id, n_bits, d }
    }
}

impl ProceduralLieD64 for ZassenhausW1Prime {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, a: usize, b: usize) -> Bv2048 {
        if a == b || a >= self.d || b >= self.d || a + b == 0 {
            return Bv2048::zero();
        }
        let c = a + b - 1;
        if c >= self.d {
            return Bv2048::zero();
        }
        let t1 = b >= 1 && (a & (b - 1)) == 0;
        let t2 = a >= 1 && (b & (a - 1)) == 0;
        if t1 ^ t2 {
            Bv2048::basis(c)
        } else {
            Bv2048::zero()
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

/// General Multi-Variable Divided-Power Cartan Algebra `W(m; N)` (`m >= 2`,
/// `d = m * 2^{sum N} <= 2048`). Over `GF(2)`, `W(m; N)` is simple for all `m >= 2`.
/// Basis `idx = mon * m + p` representing `x^{(a)} \partial_p`, bit-packed in `mon`.
#[derive(Clone, Debug)]
pub struct GeneralCartanWitt {
    pub alg_id: String,
    pub m: usize,
    pub heights: Vec<usize>,
    pub offsets: Vec<usize>,
    pub masks: Vec<usize>,
    pub num_mons: usize,
    pub d: usize,
}

impl GeneralCartanWitt {
    pub fn new_with_id(passed_id: &str, heights: &[usize]) -> Self {
        let m = heights.len();
        assert!(m >= 2, "GeneralCartanWitt requires m >= 2");
        let mut offsets = Vec::with_capacity(m);
        let mut masks = Vec::with_capacity(m);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            total_bits += h;
        }
        let num_mons = 1usize << total_bits;
        let d = m * num_mons;
        assert!(d <= MAX_DIM, "GeneralCartanWitt dimension exceeds 2048");
        let h_csv = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let alg_id = canonical_id_or(passed_id, format!("W({m};({h_csv}))_d{d}"));
        Self {
            alg_id,
            m,
            heights: heights.to_vec(),
            offsets,
            masks,
            num_mons,
            d,
        }
    }

    /// Finds canonical heights `N` with `m >= 2` and `m * 2^|N| == d` (if any).
    pub fn find_canonical_heights(d: usize) -> Option<Vec<usize>> {
        if d < 8 || d > MAX_DIM {
            return None;
        }
        let tz = d.trailing_zeros() as usize;
        let odd_part = d >> tz;
        // Choose m = odd_part * 2^s >= 2 such that k = tz - s >= m
        let mut m = if odd_part >= 2 { odd_part } else { 2 };
        let mut k = if odd_part >= 2 { tz } else { tz.checked_sub(1)? };
        if k < m {
            return None;
        }
        // Distribute k across m variables cleanly (all >= 1)
        let mut heights = vec![1usize; m];
        let mut rem = k - m;
        let mut idx = m - 1;
        while rem > 0 {
            heights[idx] += 1;
            rem -= 1;
            if idx == 0 {
                idx = m - 1;
            } else {
                idx -= 1;
            }
        }
        let _ = (&mut m, &mut k);
        Some(heights)
    }

    pub fn for_dim(passed_id: &str, d: usize) -> Option<Self> {
        let heights = Self::find_canonical_heights(d)?;
        Some(Self::new_with_id(passed_id, &heights))
    }
}

impl ProceduralLieD64 for GeneralCartanWitt {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d {
            return Bv2048::zero();
        }
        let m = self.m;
        let a = i / m;
        let p = i % m;
        let b = j / m;
        let q = j % m;
        let mut out = Bv2048::zero();

        // Term 1: x^{(a)} \partial_p(x^{(b)}) \partial_q
        if ((b >> self.offsets[p]) & self.masks[p]) > 0 {
            let db = b - (1usize << self.offsets[p]);
            if (a & db) == 0 {
                out.xor_bit((a | db) * m + q);
            }
        }
        // Term 2: x^{(b)} \partial_q(x^{(a)}) \partial_p
        if ((a >> self.offsets[q]) & self.masks[q]) > 0 {
            let da = a - (1usize << self.offsets[q]);
            if (b & da) == 0 {
                out.xor_bit((b | da) * m + p);
            }
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let m = self.m;
        let mut g = Vec::new();
        // \partial_p (monomial 0) and top-monomial / coordinate-monomial shifts
        for p in 0..m {
            g.push(p);
            g.push((self.num_mons - 1) * m + p);
            let unit_mon = 1usize << self.offsets[p];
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
}

// ============================================================================
// SECTION 3.3: Special svect_{exp}, Hamiltonian H'', DGrid, Skryabin Type I,
//              Kap_1, and Jurman Bi-Zassenhaus
// ============================================================================

/// Volume-Twisted Special Lie Algebra `svect_{exp}(m; N)` (`m >= 3`,
/// `d = (m - 1) * 2^{sum N} <= 2048`), defined by `div(exp(x_0) D) = 0`, i.e.,
/// `(1 + \partial_0) f_0 = sum_{p=1}^{m-1} \partial_p f_p`.
///
/// Since `(1 + \partial_0)` is invertible on `O(1; N_0)` with inverse
/// `sum_{t=0}^{2^{N_0}-1} \partial_0^t`, projection onto `(f_1, ..., f_{m-1})`
/// gives an exact, matrix-free `O(2^{N_0})` procedural bracket!
#[derive(Clone, Debug)]
pub struct SvectExp {
    pub alg_id: String,
    pub m: usize,
    pub heights: Vec<usize>,
    pub offsets: Vec<usize>,
    pub masks: Vec<usize>,
    pub num_mons: usize,
    pub d: usize,
}

impl SvectExp {
    pub fn new_with_id(passed_id: &str, heights: &[usize]) -> Self {
        let m = heights.len();
        assert!(m >= 3, "SvectExp requires m >= 3");
        let mut offsets = Vec::with_capacity(m);
        let mut masks = Vec::with_capacity(m);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            total_bits += h;
        }
        let num_mons = 1usize << total_bits;
        let d = (m - 1) * num_mons;
        assert!(d <= MAX_DIM, "SvectExp dimension exceeds 2048");
        let h_csv = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let alg_id = canonical_id_or(passed_id, format!("svect_exp({m};({h_csv}))_d{d}"));
        Self {
            alg_id,
            m,
            heights: heights.to_vec(),
            offsets,
            masks,
            num_mons,
            d,
        }
    }

    /// Finds canonical heights `N` (keeping `N_0 = 1` for O(1) evaluation!) with
    /// `m >= 3` and `(m - 1) * 2^|N| == d`.
    pub fn find_canonical_heights(d: usize) -> Option<Vec<usize>> {
        if d < 16 || d > MAX_DIM {
            return None;
        }
        let tz = d.trailing_zeros() as usize;
        let odd_part = d >> tz;
        // We need (m - 1) = odd_part * 2^s >= 2 and k = tz - s >= m = (m - 1) + 1
        let (m_minus_1, k) = if odd_part >= 2 {
            (odd_part, tz)
        } else {
            (2usize, tz.checked_sub(1)?)
        };
        let m = m_minus_1 + 1;
        if k < m {
            return None;
        }
        // Keep heights[0] = 1 so (1 + d_0)^{-1} has at most 2 terms!
        let mut heights = vec![1usize; m];
        let mut rem = k - m;
        let mut idx = m - 1;
        while rem > 0 {
            heights[idx] += 1;
            rem -= 1;
            idx = if idx <= 1 { m - 1 } else { idx - 1 };
        }
        Some(heights)
    }

    pub fn for_dim(passed_id: &str, d: usize) -> Option<Self> {
        let heights = Self::find_canonical_heights(d)?;
        Some(Self::new_with_id(passed_id, &heights))
    }
}

impl ProceduralLieD64 for SvectExp {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d {
            return Bv2048::zero();
        }
        let m1 = self.m - 1;
        let a = i / m1;
        let p = (i % m1) + 1;
        let b = j / m1;
        let q = (j % m1) + 1;
        let mut out = Bv2048::zero();

        let off0 = self.offsets[0];
        let mask0 = self.masks[0];
        let step0 = 1usize << off0;

        // Component along \partial_q: f_0 * \partial_0(x^b) + x^a * \partial_p(x^b)
        let ap = (a >> self.offsets[p]) & self.masks[p];
        let b0 = (b >> off0) & mask0;
        if ap > 0 && b0 > 0 {
            let a0 = (a >> off0) & mask0;
            let a_mp = a - (1usize << self.offsets[p]);
            let db0 = b - step0;
            for t in 0..=a0 {
                let mon = a_mp - (t << off0);
                if (mon & db0) == 0 {
                    out.xor_bit((mon | db0) * m1 + (q - 1));
                }
            }
        }
        if ((b >> self.offsets[p]) & self.masks[p]) > 0 {
            let dbp = b - (1usize << self.offsets[p]);
            if (a & dbp) == 0 {
                out.xor_bit((a | dbp) * m1 + (q - 1));
            }
        }

        // Component along \partial_p: g_0 * \partial_0(x^a) + x^b * \partial_q(x^a)
        let bq = (b >> self.offsets[q]) & self.masks[q];
        let a0 = (a >> off0) & mask0;
        if bq > 0 && a0 > 0 {
            let b0_val = (b >> off0) & mask0;
            let b_mq = b - (1usize << self.offsets[q]);
            let da0 = a - step0;
            for t in 0..=b0_val {
                let mon = b_mq - (t << off0);
                if (mon & da0) == 0 {
                    out.xor_bit((mon | da0) * m1 + (p - 1));
                }
            }
        }
        if ((a >> self.offsets[q]) & self.masks[q]) > 0 {
            let daq = a - (1usize << self.offsets[q]);
            if (b & daq) == 0 {
                out.xor_bit((b | daq) * m1 + (p - 1));
            }
        }

        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let m1 = self.m - 1;
        let mut g = Vec::new();
        for q in 0..m1 {
            g.push(q);
            g.push((self.num_mons - 1) * m1 + q);
            for k in 0..self.m {
                let um = 1usize << self.offsets[k];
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

/// Undeformed Symplectic Hamiltonian Derived Algebra `H(2r; N)''`
/// (`d = 2^{sum N} - 2` in `{14, 30, 62, 126, 254, 510, 1022, 2046}`).
/// Basis: `idx -> mon = idx + 1` in `1 ..= 2^{sum N} - 2` (dropping `1` and `x^{(\tau)}`).
#[derive(Clone, Debug)]
pub struct HamiltonianHDoublePrime {
    pub alg_id: String,
    pub num_vars: usize,
    pub num_pairs: usize,
    pub heights: Vec<usize>,
    pub offsets: Vec<usize>,
    pub masks: Vec<usize>,
    pub d: usize,
}

impl HamiltonianHDoublePrime {
    pub fn new_with_id(passed_id: &str, heights: &[usize]) -> Self {
        let nv = heights.len();
        assert!(nv >= 2 && nv % 2 == 0, "HamiltonianHDoublePrime requires even num_vars >= 2");
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            total_bits += h;
        }
        assert!((4..=11).contains(&total_bits), "H(2r; N)'' requires 4 <= sum(N) <= 11");
        let d = (1usize << total_bits) - 2;
        let h_csv = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let alg_id = canonical_id_or(passed_id, format!("H({nv};({h_csv}))''_d{d}"));
        Self {
            alg_id,
            num_vars: nv,
            num_pairs: nv / 2,
            heights: heights.to_vec(),
            offsets,
            masks,
            d,
        }
    }

    pub fn for_bits(passed_id: &str, total_bits: usize) -> Self {
        assert!((4..=11).contains(&total_bits));
        let heights: Vec<usize> = if total_bits >= 6 {
            vec![1, 1, 1, 1, 1, total_bits - 5]
        } else {
            vec![1, 1, 1, total_bits - 3]
        };
        Self::new_with_id(passed_id, &heights)
    }
}

impl ProceduralLieD64 for HamiltonianHDoublePrime {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d {
            return Bv2048::zero();
        }
        let a = i + 1;
        let b = j + 1;
        let mut out = Bv2048::zero();
        for r in 0..self.num_pairs {
            let u = 2 * r;
            let v = 2 * r + 1;
            let ou = self.offsets[u];
            let ov = self.offsets[v];
            if ((a >> ou) & self.masks[u]) > 0 && ((b >> ov) & self.masks[v]) > 0 {
                let da = a - (1usize << ou);
                let db = b - (1usize << ov);
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= self.d {
                        out.xor_bit(s - 1);
                    }
                }
            }
            if ((a >> ov) & self.masks[v]) > 0 && ((b >> ou) & self.masks[u]) > 0 {
                let da = a - (1usize << ov);
                let db = b - (1usize << ou);
                if (da & db) == 0 {
                    let s = da | db;
                    if s >= 1 && s <= self.d {
                        out.xor_bit(s - 1);
                    }
                }
            }
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        power_of_two_generators(self.d)
    }
}

/// Universal Divided-Power Poisson / DGrid / `H(2; N; Phi(1))'` /
/// `Projective_Orthogonal_Grid` / `Kawasumi_Blockwise_Alt_Kap2` /
/// `Carry_Stacked_Alt_Kap2_Diag` Lie algebra on `O(D; N) / F_2*1`
/// (`d = 2^{sum N} - 1` up to `d = 2047`).
#[derive(Clone, Debug)]
pub struct CarryPoissonDGrid {
    pub alg_id: String,
    pub num_vars: usize,
    pub heights: Vec<usize>,
    pub offsets: Vec<usize>,
    pub masks: Vec<usize>,
    pub num_symp_pairs: usize,
    pub kap2_pair_mask: u16,
    pub diag_var_mask: u16,
    pub phi1_twist: bool,
    pub d: usize,
}

impl CarryPoissonDGrid {
    pub fn new_with_id(
        passed_id: &str,
        heights: &[usize],
        num_symp_pairs: usize,
        kap2_pair_mask: u16,
        diag_var_mask: u16,
        phi1_twist: bool,
    ) -> Self {
        let nv = heights.len();
        assert!((2..=11).contains(&nv) && 2 * num_symp_pairs <= nv);
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            total_bits += h;
        }
        assert!((4..=11).contains(&total_bits));
        let d = (1usize << total_bits) - 1;
        let h_csv = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let alg_id = canonical_id_or(passed_id, format!("DGrid({h_csv})_d{d}"));
        Self {
            alg_id,
            num_vars: nv,
            heights: heights.to_vec(),
            offsets,
            masks,
            num_symp_pairs,
            kap2_pair_mask,
            diag_var_mask,
            phi1_twist,
            d,
        }
    }

    /// 2-variable volume-twisted `H(2; (h0, h1); Phi(1))'` (`d = 2^{h0+h1} - 1`).
    pub fn h2_phi1(passed_id: &str, h0: usize, h1: usize) -> Self {
        let d = (1usize << (h0 + h1)) - 1;
        let id = canonical_id_or(passed_id, format!("Simple_H2({h0},{h1})_Phi1_d{d}"));
        Self::new_with_id(&id, &[h0, h1], 1, 0, 0, true)
    }

    /// Pure orthogonal projective grid `PG_{n-2}(2) H_{n-1} I_{n-1}(1^{n-2}, 2)` (`d = 2^n - 1`).
    pub fn projective_orth(passed_id: &str, total_bits: usize) -> Self {
        assert!((5..=11).contains(&total_bits));
        let nv = total_bits - 1;
        let mut heights = vec![1usize; nv];
        heights[nv - 1] = 2;
        let diag_mask = ((1u32 << nv) - 1) as u16;
        let d = (1usize << total_bits) - 1;
        let id = canonical_id_or(passed_id, format!("PG_H{nv}_I{nv}_d{d}"));
        Self::new_with_id(&id, &heights, 0, 0, diag_mask, false)
    }

    /// Blockwise `Alt_Kap2` (`d = 2^n - 1`, `n >= 6`).
    pub fn alt_kap2(passed_id: &str, total_bits: usize) -> Self {
        assert!((6..=11).contains(&total_bits));
        let heights = vec![1, 1, 1, 1, 1, total_bits - 5];
        let d = (1usize << total_bits) - 1;
        let id = canonical_id_or(passed_id, format!("Alt_H6_Kap2_d{d}"));
        Self::new_with_id(&id, &heights, 3, 0b111, 0, false)
    }

    /// `CarryDiag_Alt_Kap2_Diag0` (`d = 2^n - 1`, `n >= 6`).
    pub fn carry_diag_kap2(passed_id: &str, total_bits: usize) -> Self {
        assert!((6..=11).contains(&total_bits));
        let heights = vec![1, 1, 1, 1, 1, total_bits - 5];
        let d = (1usize << total_bits) - 1;
        let id = canonical_id_or(passed_id, format!("CarryDiag_Alt_H6_Kap2_Diag0_d{d}"));
        Self::new_with_id(&id, &heights, 3, 0b111, 0b000001, false)
    }
}

impl ProceduralLieD64 for CarryPoissonDGrid {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d {
            return Bv2048::zero();
        }
        let a = i + 1;
        let b = j + 1;
        let mut out = Bv2048::zero();

        // 1. Symplectic pairs + optional blockwise Kap_2 corner trapdoor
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
                let da = a - (1usize << ou);
                let db = b - (1usize << ov);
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
                let da = a - (1usize << ov);
                let db = b - (1usize << ou);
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

        // 2. Diagonal non-alternating orthogonal bounce terms
        for w in 0..self.num_vars {
            if ((self.diag_var_mask >> w) & 1) != 0 {
                let ow = self.offsets[w];
                let mw = self.masks[w];
                if ((a >> ow) & mw) > 0 && ((b >> ow) & mw) > 0 {
                    let da = a - (1usize << ow);
                    let db = b - (1usize << ow);
                    if (da & db) == 0 {
                        let k = da | db;
                        if k > 0 {
                            out.xor_bit(k - 1);
                        }
                    }
                }
            }
        }

        // 3. Optional H(2; N; Phi(1))' volume-twist: [x_0, x_1] ^= x^{(tau)}
        if self.phi1_twist && self.num_vars == 2 {
            let x0 = 1usize << self.offsets[0];
            let x1 = 1usize << self.offsets[1];
            if (a == x0 && b == x1) || (a == x1 && b == x0) {
                out.xor_bit(self.d - 1);
            }
        }

        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        power_of_two_generators(self.d)
    }
}

/// Wilson-Skryabin Type-I Conformal Hamiltonian Algebra `H(2s; N; Phi(tau))^{(2)}`:
///   - Even `s` (`2s = 4, 8`): retains all `2^|N|` monomials -> `d = 2^|N|`
///     (`64, 128, 256, 512, 1024, 2048`).
///   - Odd `s` (`2s = 6, 10`): drops only top monomial `x^{(tau)}` -> `d = 2^|N| - 1`
///     (`63, 127, 255, 511, 1023, 2047`).
#[derive(Clone, Debug)]
pub struct SkryabinTypeI {
    pub alg_id: String,
    pub num_vars: usize,
    pub var_i: usize,
    pub heights: Vec<usize>,
    pub offsets: Vec<usize>,
    pub masks: Vec<usize>,
    pub d: usize,
}

impl SkryabinTypeI {
    pub fn new_with_id(passed_id: &str, heights: &[usize], var_i: usize) -> Self {
        let nv = heights.len();
        assert!(nv >= 4 && nv <= 10 && nv % 2 == 0, "SkryabinTypeI requires even num_vars in 4..=10");
        assert!(var_i < nv);
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            total_bits += h;
        }
        assert!((4..=11).contains(&total_bits));
        let s = nv / 2;
        let full = 1usize << total_bits;
        let d = if s % 2 == 1 { full - 1 } else { full };
        let h_csv = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let alg_id = canonical_id_or(passed_id, format!("Skryabin_H{nv}_TypeI({h_csv})_v{var_i}_d{d}"));
        Self {
            alg_id,
            num_vars: nv,
            var_i,
            heights: heights.to_vec(),
            offsets,
            masks,
            d,
        }
    }

    pub fn for_even_pow2(passed_id: &str, total_bits: usize) -> Self {
        assert!((4..=11).contains(&total_bits));
        let heights = vec![1, 1, 1, total_bits - 3];
        Self::new_with_id(passed_id, &heights, 0)
    }

    pub fn for_mersenne(passed_id: &str, total_bits: usize) -> Self {
        assert!((6..=11).contains(&total_bits));
        let heights = vec![1, 1, 1, 1, 1, total_bits - 5];
        Self::new_with_id(passed_id, &heights, 0)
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

impl ProceduralLieD64 for SkryabinTypeI {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, a: usize, b: usize) -> Bv2048 {
        if a == b || a >= self.d || b >= self.d {
            return Bv2048::zero();
        }
        let s = self.num_vars >> 1;
        let mut out = Bv2048::zero();

        // 1. Standard symplectic bracket {x^{(a)}, x^{(b)}}_0 (including constant 0)
        for r in 0..s {
            let u = 2 * r;
            let v = 2 * r + 1;
            let ou = self.offsets[u];
            let ov = self.offsets[v];
            if ((a >> ou) & self.masks[u]) > 0 && ((b >> ov) & self.masks[v]) > 0 {
                let da = a - (1usize << ou);
                let db = b - (1usize << ov);
                if (da & db) == 0 {
                    let k = da | db;
                    if k < self.d {
                        out.xor_bit(k);
                    }
                }
            }
            if ((a >> ov) & self.masks[v]) > 0 && ((b >> ou) & self.masks[u]) > 0 {
                let da = a - (1usize << ov);
                let db = b - (1usize << ou);
                if (da & db) == 0 {
                    let k = da | db;
                    if k < self.d {
                        out.xor_bit(k);
                    }
                }
            }
        }

        // 2. Conformal Type-I twist
        let vi = self.var_i;
        let pi_i = vi ^ 1;
        let ovi = self.offsets[vi];
        let mvi = self.masks[vi];
        let opi = self.offsets[pi_i];
        let mpi = self.masks[pi_i];

        if self.eps_prime(a) && ((b >> opi) & mpi) > 0 {
            let db = b - (1usize << opi);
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
            let da = a - (1usize << opi);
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
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let mut g = power_of_two_generators(self.d);
        g.push(0);
        g.sort_unstable();
        g.dedup();
        g
    }
}

/// Kaplansky Type-1 Simple Lie Algebra `Kap_1(n)` (`d = 2^n - 2`, `4 <= n <= 11`).
/// Basis `g = idx + 1` in `(Z/2Z)^n \ {0, 1^n}`, `[e_g, e_h] = (<g, h> mod 2) e_{g ^ h}`.
#[derive(Clone, Debug)]
pub struct KaplanskyType1 {
    pub alg_id: String,
    pub n_bits: usize,
    pub all_ones: usize,
    pub d: usize,
}

impl KaplanskyType1 {
    pub fn new_with_id(passed_id: &str, n_bits: usize) -> Self {
        assert!((4..=11).contains(&n_bits), "Kap_1(n) is simple for 4 <= n <= 11");
        let all_ones = (1usize << n_bits) - 1;
        let d = all_ones - 1;
        let alg_id = canonical_id_or(passed_id, format!("Kap_1({n_bits})_d{d}"));
        Self {
            alg_id,
            n_bits,
            all_ones,
            d,
        }
    }
}

impl ProceduralLieD64 for KaplanskyType1 {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d {
            return Bv2048::zero();
        }
        let g = i + 1;
        let h = j + 1;
        let gh = g ^ h;
        if gh == 0 || gh == self.all_ones {
            return Bv2048::zero();
        }
        if ((g & h).count_ones() & 1) != 0 {
            Bv2048::basis(gh - 1)
        } else {
            Bv2048::zero()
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

/// Jurman Bi-Zassenhaus Simple Lie Algebra `B(g, h)`
/// (`d = 2^{g + h + 1} - 2` in `{14, 30, 62, 126, 254, 510, 1022, 2046}`).
#[derive(Clone, Debug)]
pub struct JurmanBiZassenhaus {
    pub alg_id: String,
    pub g_param: usize,
    pub h_param: usize,
    pub m_half: usize,
    pub eta: isize,
    pub d: usize,
}

impl JurmanBiZassenhaus {
    pub fn new_with_id(passed_id: &str, g_param: usize, h_param: usize) -> Self {
        assert!(g_param >= 1 && h_param >= 1 && g_param + h_param >= 3 && g_param + h_param <= 10);
        let m_half = (1usize << (g_param + h_param)) - 1;
        let d = 2 * m_half;
        let eta = ((1usize << g_param) - 1) as isize;
        let alg_id = canonical_id_or(passed_id, format!("Jurman_B({g_param},{h_param})_d{d}"));
        Self {
            alg_id,
            g_param,
            h_param,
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

impl ProceduralLieD64 for JurmanBiZassenhaus {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, u: usize, v: usize) -> Bv2048 {
        if u == v || u >= self.d || v >= self.d {
            return Bv2048::zero();
        }
        let m = self.m_half;
        let s = u / m;
        let i = (u % m) as isize - 1;
        let t = v / m;
        let j = (v % m) as isize - 1;
        let st = (s & t) as isize;
        let out = i + j + st * (1 - self.eta);
        let max_deg = (m as isize) - 2;
        if out < -1 || out > max_deg {
            return Bv2048::zero();
        }
        let top = out + 1;
        let coeff = Self::binom_mod2(top, i + 1) ^ Self::binom_mod2(top, j + 1);
        if coeff != 0 {
            let w_idx = (s ^ t) * m + (top as usize);
            Bv2048::basis(w_idx)
        } else {
            Bv2048::zero()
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

// ============================================================================
// SECTION 3.4: Darboux Contact `K(2r + 1; N)'`
// ============================================================================

/// Darboux Contact Lie Algebra `K(2r + 1; N)'` over `O(2r + 1; N)` with
/// contact 1-form `dz + sum_{k=0}^{r-1} x_{2k} dx_{2k+1}`:
///   - Odd `r` (`2r + 1 = 3, 7, 11`): full `d = 2^{sum N}` (`64, 128, 256, 512, 1024, 2048`,
///     including `S18_0009` Contact apex at `d = 2048`!).
///   - Even `r` (`2r + 1 = 5, 9`): drops only `x^{(tau)}` -> `d = 2^{sum N} - 1`
///     (`63, 127, 255, 511, 1023, 2047`).
#[derive(Clone, Debug)]
pub struct DarbouxContactK {
    pub alg_id: String,
    pub num_vars: usize,
    pub r_pairs: usize,
    pub heights: Vec<usize>,
    pub offsets: Vec<usize>,
    pub masks: Vec<usize>,
    pub d: usize,
}

impl DarbouxContactK {
    pub fn new_with_id(passed_id: &str, heights: &[usize]) -> Self {
        let nv = heights.len();
        assert!(nv >= 3 && nv % 2 == 1, "DarbouxContactK requires odd num_vars >= 3");
        let r_pairs = nv / 2;
        let mut offsets = Vec::with_capacity(nv);
        let mut masks = Vec::with_capacity(nv);
        let mut total_bits = 0usize;
        for &h in heights {
            assert!(h >= 1);
            offsets.push(total_bits);
            masks.push((1usize << h) - 1);
            total_bits += h;
        }
        assert!((3..=11).contains(&total_bits), "DarbouxContactK requires 3 <= sum(N) <= 11");
        let full = 1usize << total_bits;
        let d = if r_pairs % 2 == 1 { full } else { full - 1 };
        let h_csv = heights.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let alg_id = canonical_id_or(passed_id, format!("K({nv};({h_csv}))'_d{d}"));
        Self {
            alg_id,
            num_vars: nv,
            r_pairs,
            heights: heights.to_vec(),
            offsets,
            masks,
            d,
        }
    }

    /// Canonical even power-of-2 Contact algebra (`d = 2^m`, `m in 3..=11`).
    pub fn for_pow2(passed_id: &str, total_bits: usize, prefer_k7: bool) -> Self {
        assert!((3..=11).contains(&total_bits));
        let heights = if prefer_k7 && total_bits >= 7 {
            vec![1, 1, 1, 1, 1, 1, total_bits - 6]
        } else {
            let h0 = 1usize;
            let h1 = (total_bits - 1) / 2;
            let h2 = total_bits - h0 - h1;
            vec![h0, h1, h2]
        };
        Self::new_with_id(passed_id, &heights)
    }

    /// Canonical Mersenne Contact derived algebra (`d = 2^m - 1`, `m in 5..=11`).
    pub fn for_mersenne(passed_id: &str, total_bits: usize, prefer_k9: bool) -> Self {
        assert!((5..=11).contains(&total_bits));
        let heights = if prefer_k9 && total_bits >= 9 {
            vec![1, 1, 1, 1, 1, 1, 1, 1, total_bits - 8]
        } else {
            vec![1, 1, 1, 1, total_bits - 4]
        };
        Self::new_with_id(passed_id, &heights)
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

impl ProceduralLieD64 for DarbouxContactK {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, a: usize, b: usize) -> Bv2048 {
        if a == b || a >= self.d || b >= self.d {
            return Bv2048::zero();
        }
        let mut out = Bv2048::zero();

        // Symplectic pairs (2k, 2k + 1)
        for k in 0..self.r_pairs {
            let u = 2 * k;
            let v = 2 * k + 1;
            let ou = self.offsets[u];
            let ov = self.offsets[v];
            if ((a >> ou) & self.masks[u]) > 0 && ((b >> ov) & self.masks[v]) > 0 {
                let da = a - (1usize << ou);
                let db = b - (1usize << ov);
                if (da & db) == 0 {
                    let s = da | db;
                    if s < self.d {
                        out.xor_bit(s);
                    }
                }
            }
            if ((a >> ov) & self.masks[v]) > 0 && ((b >> ou) & self.masks[u]) > 0 {
                let da = a - (1usize << ov);
                let db = b - (1usize << ou);
                if (da & db) == 0 {
                    let s = da | db;
                    if s < self.d {
                        out.xor_bit(s);
                    }
                }
            }
        }

        // Contact Reeb / Euler term: Delta(a) * d_z(b) + d_z(a) * Delta(b)
        let z = self.num_vars - 1;
        let oz = self.offsets[z];
        let mz = self.masks[z];
        if self.delta_odd(a) && ((b >> oz) & mz) > 0 {
            let db = b - (1usize << oz);
            if (a & db) == 0 {
                let s = a | db;
                if s < self.d {
                    out.xor_bit(s);
                }
            }
        }
        if self.delta_odd(b) && ((a >> oz) & mz) > 0 {
            let da = a - (1usize << oz);
            if (da & b) == 0 {
                let s = da | b;
                if s < self.d {
                    out.xor_bit(s);
                }
            }
        }
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let mut g = power_of_two_generators(self.d);
        g.push(0);
        g.sort_unstable();
        g.dedup();
        g
    }
}

// ============================================================================
// SECTION 3.5: Classical & Kaplansky Quadrics (o_I'(N), Kap_3/4 Arf, psl_n)
// ============================================================================

/// Zero-Diagonal Symmetric Orthogonal Simple Lie Algebra `o_I'(N) = Kap_3(N)`
/// (`d = N(N - 1)/2`, simple for all `N >= 5`, up to `N = 64 -> d = 2016`).
/// Covers `S18_0001` at `N = 33 -> d = 528`, plus `N = 12 -> 66`, `13 -> 78`, `14 -> 91`, etc.
#[derive(Clone, Debug)]
pub struct OrthogonalZeroDiag {
    pub alg_id: String,
    pub n_mat: usize,
    pub pairs: Vec<(u16, u16)>,
    pub pair_idx: Vec<u16>,
}

impl OrthogonalZeroDiag {
    pub fn new_with_id(passed_id: &str, n_mat: usize) -> Self {
        assert!((5..=64).contains(&n_mat), "o_I'(N) requires 5 <= N <= 64");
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
        let alg_id = canonical_id_or(passed_id, format!("oI_prime({n_mat})_d{d}"));
        Self {
            alg_id,
            n_mat,
            pairs,
            pair_idx,
        }
    }

    /// Solves `N * (N - 1) / 2 == d` for `5 <= N <= 64`.
    pub fn solve_n_for_dim(d: usize) -> Option<usize> {
        for n in 5..=64 {
            if n * (n - 1) / 2 == d {
                return Some(n);
            }
        }
        None
    }
}

impl ProceduralLieD64 for OrthogonalZeroDiag {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.pairs.len()
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.pairs.len() || j >= self.pairs.len() {
            return Bv2048::zero();
        }
        let (a, b) = self.pairs[i];
        let (c, e) = self.pairs[j];
        let n = self.n_mat;
        if a == c && b != e {
            Bv2048::basis(self.pair_idx[(b as usize) * n + (e as usize)] as usize)
        } else if a == e && b != c {
            Bv2048::basis(self.pair_idx[(b as usize) * n + (c as usize)] as usize)
        } else if b == c && a != e {
            Bv2048::basis(self.pair_idx[(a as usize) * n + (e as usize)] as usize)
        } else if b == e && a != c {
            Bv2048::basis(self.pair_idx[(a as usize) * n + (c as usize)] as usize)
        } else {
            Bv2048::zero()
        }
    }

    fn fast_generators(&self) -> Vec<usize> {
        let n = self.n_mat;
        (0..(n - 1))
            .map(|r| self.pair_idx[r * n + (r + 1)] as usize)
            .collect()
    }
}

/// Variant selector for `KaplanskyKap3Arf` quadric / symplectic transvection algebras.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KaplanskyQuadricKind {
    /// `{u in F_2^{2k} : Q_0(u) = 1}`, dim `2^{2k-1} - 2^{k-1}` (`28, 120, 496, 2016`).
    Arf0Quadric,
    /// `{u in F_2^{2k} : Q_1(u) = 1}`, dim `2^{2k-1} + 2^{k-1}` (`36, 136, 528`).
    Arf1Quadric,
    /// `F_2^{2k} \ {0}` (symplectic `Kap_2(2k)`), dim `2^{2k} - 1` (`15, 63, 255, 1023`).
    FullSymplecticKap2,
}

/// Kaplansky Quadric & Symplectic Transvection Algebras on `F_2^{2k}`:
/// `[e_u, e_v] = B(u, v) e_{u ^ v}` where `B(u, v) = Q(u ^ v) ^ Q(u) ^ Q(v)`
/// is the non-degenerate alternating bilinear form on `F_2^{2k}`.
/// Covers `d = 120, 136, 255, 496, 528, 1023, 2016` (and `15, 28, 36, 63`).
#[derive(Clone, Debug)]
pub struct KaplanskyKap3Arf {
    pub alg_id: String,
    pub k_pairs: usize,
    pub kind: KaplanskyQuadricKind,
    pub vecs: Vec<u16>,
    pub vec_to_idx: Vec<u16>,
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

    pub fn new_with_id(passed_id: &str, k_pairs: usize, kind: KaplanskyQuadricKind) -> Self {
        let max_k = match kind {
            KaplanskyQuadricKind::Arf0Quadric => 6,
            KaplanskyQuadricKind::Arf1Quadric => 5,
            KaplanskyQuadricKind::FullSymplecticKap2 => 5,
        };
        let min_k = match kind {
            KaplanskyQuadricKind::FullSymplecticKap2 => 2,
            _ => 3,
        };
        assert!(
            (min_k..=max_k).contains(&k_pairs),
            "KaplanskyKap3Arf k_pairs out of range for d <= 2048"
        );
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
        let d = vecs.len();
        assert!(d <= MAX_DIM);
        let default_name = match kind {
            KaplanskyQuadricKind::Arf0Quadric => format!("Kap_4_0({})_d{d}", 2 * k_pairs),
            KaplanskyQuadricKind::Arf1Quadric => format!("Kap_4_1({})_d{d}", 2 * k_pairs),
            KaplanskyQuadricKind::FullSymplecticKap2 => format!("Kap_2({})_d{d}", 2 * k_pairs),
        };
        let alg_id = canonical_id_or(passed_id, default_name);
        Self {
            alg_id,
            k_pairs,
            kind,
            vecs,
            vec_to_idx,
        }
    }

    pub fn arf0_quadric(passed_id: &str, k_pairs: usize) -> Self {
        Self::new_with_id(passed_id, k_pairs, KaplanskyQuadricKind::Arf0Quadric)
    }

    pub fn arf1_quadric(passed_id: &str, k_pairs: usize) -> Self {
        Self::new_with_id(passed_id, k_pairs, KaplanskyQuadricKind::Arf1Quadric)
    }

    pub fn full_symplectic_kap2(passed_id: &str, k_pairs: usize) -> Self {
        Self::new_with_id(passed_id, k_pairs, KaplanskyQuadricKind::FullSymplecticKap2)
    }

    pub fn for_dim(passed_id: &str, d: usize) -> Option<Self> {
        match d {
            15 => Some(Self::full_symplectic_kap2(passed_id, 2)),
            28 => Some(Self::arf0_quadric(passed_id, 3)),
            36 => Some(Self::arf1_quadric(passed_id, 3)),
            63 => Some(Self::full_symplectic_kap2(passed_id, 3)),
            120 => Some(Self::arf0_quadric(passed_id, 4)),
            136 => Some(Self::arf1_quadric(passed_id, 4)),
            255 => Some(Self::full_symplectic_kap2(passed_id, 4)),
            496 => Some(Self::arf0_quadric(passed_id, 5)),
            528 => Some(Self::arf1_quadric(passed_id, 5)),
            1023 => Some(Self::full_symplectic_kap2(passed_id, 5)),
            2016 => Some(Self::arf0_quadric(passed_id, 6)),
            _ => None,
        }
    }
}

impl ProceduralLieD64 for KaplanskyKap3Arf {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.vecs.len()
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.vecs.len() || j >= self.vecs.len() {
            return Bv2048::zero();
        }
        let u = self.vecs[i] as usize;
        let v = self.vecs[j] as usize;
        if Self::bilin(u, v, self.k_pairs) {
            let idx = self.vec_to_idx[u ^ v];
            if idx != u16::MAX {
                return Bv2048::basis(idx as usize);
            }
        }
        Bv2048::zero()
    }

    fn fast_generators(&self) -> Vec<usize> {
        let d = self.vecs.len();
        let mut g = Vec::new();
        // Pick a small spanning set of quadric vectors whose XORs span F_2^{2k}
        let mut span = StreamingBasis2048::new(2 * self.k_pairs);
        for (idx, &u) in self.vecs.iter().enumerate() {
            let mut bv = Bv2048::zero();
            bv.0[0] = u as u64;
            if span.insert(bv) {
                g.push(idx);
                if span.rank() == 2 * self.k_pairs {
                    break;
                }
            }
        }
        // Add a few extra indices to guarantee rapid Lie transitivity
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

/// Classical Projective Special Linear Lie Algebra `psl_n(GF(2))` (`3 <= n <= 45`):
///   - Odd `n`: `d = n^2 - 1` (`8, 24, 48, 80, 120, 168, 224, 288, 360, 440, 528, ...`)
///   - Even `n >= 4`: `d = n^2 - 2` (`14, 34, 62, 98, 142, 194, 254, 322, 398, 482, ...`),
///     quotienting `sl_n(GF(2))` by its 1D center `F_2 * I_n` procedurally by dropping
///     `H_{n-2}` and substituting `H_{n-2} == sum_{t=0}^{n-3} H_t (mod I_n)`.
#[derive(Clone, Debug)]
pub struct PslGf2 {
    pub alg_id: String,
    pub n: usize,
    pub off_len: usize,
    pub n_diag: usize,
    pub is_even: bool,
    pub d: usize,
}

impl PslGf2 {
    pub fn new_with_id(passed_id: &str, n: usize) -> Self {
        assert!((3..=45).contains(&n), "PslGf2 requires 3 <= n <= 45");
        let off_len = n * (n - 1);
        let is_even = (n & 1) == 0;
        let n_diag = if is_even { n - 2 } else { n - 1 };
        let d = off_len + n_diag;
        assert!(d <= MAX_DIM);
        let alg_id = canonical_id_or(passed_id, format!("psl_{n}_GF2_d{d}"));
        Self {
            alg_id,
            n,
            off_len,
            n_diag,
            is_even,
            d,
        }
    }

    /// Solves `d == n^2 - 1` (odd `n >= 3`) or `d == n^2 - 2` (even `n >= 4`).
    pub fn solve_n_for_dim(d: usize) -> Option<usize> {
        for n in 3..=45 {
            let expected = if (n & 1) == 0 { n * n - 2 } else { n * n - 1 };
            if expected == d {
                return Some(n);
            }
        }
        None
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
        debug_assert!(r != c && r < self.n && c < self.n);
        let rem = if c > r { c - 1 } else { c };
        r * (self.n - 1) + rem
    }

    #[inline(always)]
    fn xor_diag_h(&self, out: &mut Bv2048, t: usize) {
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

impl ProceduralLieD64 for PslGf2 {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, u: usize, v: usize) -> Bv2048 {
        if u == v || u >= self.d || v >= self.d {
            return Bv2048::zero();
        }
        let off_len = self.off_len;
        if u < off_len && v < off_len {
            let (i, j) = self.off_to_rc(u);
            let (k, l) = self.off_to_rc(v);
            let mut out = Bv2048::zero();
            // E_{i,j} * E_{k,l}
            if j == k {
                if i == l {
                    self.xor_diag_h(&mut out, i);
                } else {
                    out.xor_bit(self.rc_to_off(i, l));
                }
            }
            // E_{k,l} * E_{i,j}
            if l == i {
                if k == j {
                    self.xor_diag_h(&mut out, k);
                } else {
                    out.xor_bit(self.rc_to_off(k, j));
                }
            }
            return out;
        }
        if u >= off_len && v >= off_len {
            return Bv2048::zero();
        }
        let (h_idx, e_idx) = if u >= off_len { (u, v) } else { (v, u) };
        let t = h_idx - off_len;
        let (k, l) = self.off_to_rc(e_idx);
        let last = self.n - 1;
        let c = (usize::from(t == k))
            ^ (usize::from(t == l))
            ^ (usize::from(last == k))
            ^ (usize::from(last == l));
        if c != 0 {
            Bv2048::basis(e_idx)
        } else {
            Bv2048::zero()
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

// ============================================================================
// SECTION 3.6: Base 3D Cross-Product L_3 & Generic WeilRestrictionGf2r Wrapper
// ============================================================================

/// Unique 3D central-simple cross-product Lie algebra `L_3` over `GF(2)`:
/// `[e_0, e_1] = e_2`, `[e_1, e_2] = e_0`, `[e_2, e_0] = e_1`.
#[derive(Clone, Debug)]
pub struct SimpleCrossProductL3 {
    pub alg_id: String,
}

impl SimpleCrossProductL3 {
    pub fn new_with_id(passed_id: &str) -> Self {
        Self {
            alg_id: canonical_id_or(passed_id, "L3_CrossProduct_d3".to_string()),
        }
    }
}

impl ProceduralLieD64 for SimpleCrossProductL3 {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        3
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= 3 || j >= 3 {
            return Bv2048::zero();
        }
        Bv2048::basis(3 - i - j)
    }

    fn fast_generators(&self) -> Vec<usize> {
        vec![0, 1, 2]
    }
}

/// Certified irreducible polynomial taps (excluding leading `x^r`) over `GF(2)`
/// for all `r in 2..=16` plus high-degree extensions `17, 21, 24, 32, 48, 64, 128`.
pub fn certified_irred_taps_gf2(r: usize) -> Option<&'static [usize]> {
    match r {
        2 => Some(&[1, 0]),                 // x^2 + x + 1
        3 => Some(&[1, 0]),                 // x^3 + x + 1
        4 => Some(&[1, 0]),                 // x^4 + x + 1
        5 => Some(&[2, 0]),                 // x^5 + x^2 + 1
        6 => Some(&[1, 0]),                 // x^6 + x + 1
        7 => Some(&[1, 0]),                 // x^7 + x + 1
        8 => Some(&[4, 3, 1, 0]),           // x^8 + x^4 + x^3 + x + 1
        9 => Some(&[4, 0]),                 // x^9 + x^4 + 1
        10 => Some(&[3, 0]),                // x^10 + x^3 + 1
        11 => Some(&[2, 0]),                // x^11 + x^2 + 1
        12 => Some(&[6, 4, 1, 0]),          // x^12 + x^6 + x^4 + x + 1
        13 => Some(&[4, 3, 1, 0]),          // x^13 + x^4 + x^3 + x + 1
        14 => Some(&[5, 3, 1, 0]),          // x^14 + x^5 + x^3 + x + 1
        15 => Some(&[1, 0]),                // x^15 + x + 1
        16 => Some(&[5, 3, 1, 0]),          // x^16 + x^5 + x^3 + x + 1
        17 => Some(&[3, 0]),                // x^17 + x^3 + 1
        19 => Some(&[5, 2, 1, 0]),          // x^19 + x^5 + x^2 + x + 1
        21 => Some(&[2, 0]),                // x^21 + x^2 + 1
        23 => Some(&[5, 0]),                // x^23 + x^5 + 1
        24 => Some(&[4, 3, 1, 0]),          // x^24 + x^4 + x^3 + x + 1
        25 => Some(&[3, 0]),                // x^25 + x^3 + 1
        29 => Some(&[2, 0]),                // x^29 + x^2 + 1
        32 => Some(&[7, 5, 3, 2, 1, 0]),    // x^32 + x^7 + x^5 + x^3 + x^2 + x + 1
        48 => Some(&[5, 3, 2, 0]),          // x^48 + x^5 + x^3 + x^2 + 1
        64 => Some(&[4, 3, 1, 0]),          // x^64 + x^4 + x^3 + x + 1
        128 => Some(&[7, 2, 1, 0]),         // x^128 + x^7 + x^2 + x + 1
        _ => None,
    }
}

/// Generic Weil Restriction Wrapper `Res_{GF(2^r)/GF(2)}(B)` of dimension `r * B.dim()`.
/// Precomputes only the reduced monomials `x^k mod f(x)` for `0 <= k < 2r - 1`
/// (a tiny `Vec<[u64; 3]>` of `< 6 KiB` even at `r = 128`), making every
/// field multiplication `x^a * x^b mod f(x)` an exact `O(1)` lookup!
pub struct WeilRestrictionGf2r {
    pub alg_id: String,
    pub r_deg: usize,
    pub base: Box<dyn ProceduralLieD64>,
    pub d0: usize,
    pub d: usize,
    /// `pow_mod[k]` holds the bit-mask of `x^k mod f(x)` in 192 bits (`r <= 128`).
    pub pow_mod: Vec<[u64; 3]>,
}

impl WeilRestrictionGf2r {
    pub fn new(passed_id: &str, r_deg: usize, base: Box<dyn ProceduralLieD64>) -> Option<Self> {
        let taps = certified_irred_taps_gf2(r_deg)?;
        let d0 = base.dim();
        let d = r_deg.checked_mul(d0)?;
        if d == 0 || d > MAX_DIM || r_deg > 128 {
            return None;
        }
        let max_pow = 2 * r_deg - 1;
        let mut pow_mod = vec![[0u64; 3]; max_pow];
        pow_mod[0][0] = 1u64;
        for k in 1..max_pow {
            let prev = pow_mod[k - 1];
            // Shift left by 1 bit across 3 u64 words
            let mut cur = [
                prev[0] << 1,
                (prev[1] << 1) | (prev[0] >> 63),
                (prev[2] << 1) | (prev[1] >> 63),
            ];
            let hi_w = r_deg >> 6;
            let hi_b = r_deg & 63;
            if ((cur[hi_w] >> hi_b) & 1) != 0 {
                cur[hi_w] ^= 1u64 << hi_b;
                for &t in taps {
                    cur[t >> 6] ^= 1u64 << (t & 63);
                }
            }
            pow_mod[k] = cur;
        }
        let alg_id = canonical_id_or(
            passed_id,
            format!("Res_GF(2^{r_deg})({})_d{d}", base.id()),
        );
        Some(Self {
            alg_id,
            r_deg,
            base,
            d0,
            d,
            pow_mod,
        })
    }
}

impl ProceduralLieD64 for WeilRestrictionGf2r {
    fn id(&self) -> &str {
        &self.alg_id
    }

    #[inline]
    fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> Bv2048 {
        if i == j || i >= self.d || j >= self.d {
            return Bv2048::zero();
        }
        let d0 = self.d0;
        let deg_i = i / d0;
        let u_i = i % d0;
        let deg_j = j / d0;
        let u_j = j % d0;
        if u_i == u_j {
            return Bv2048::zero();
        }
        let base_br = self.base.bracket_basis(u_i, u_j);
        let nw0 = (d0 + 63) >> 6;
        if base_br.is_zero_nw(nw0) {
            return Bv2048::zero();
        }
        let prod = self.pow_mod[deg_i + deg_j];
        let mut out = Bv2048::zero();
        base_br.for_each_set_bit(nw0, |k0| {
            for (w_idx, &word_init) in prod.iter().enumerate() {
                let mut word = word_init;
                let base_deg = w_idx << 6;
                while word != 0 {
                    let tz = word.trailing_zeros() as usize;
                    word &= word - 1;
                    let deg = base_deg + tz;
                    out.xor_bit(deg * d0 + k0);
                }
            }
        });
        out
    }

    fn fast_generators(&self) -> Vec<usize> {
        let bg = self.base.fast_generators();
        let d0 = self.d0;
        let mut out = Vec::new();
        // Degree 0 and degree 1 (1 and primitive/field generator x) generate all of GF(2^r)
        // when the base is perfect; include a small subset of higher degrees for rapid BFS!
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
}

// ============================================================================
// SECTION 4: Parameter Parsers & Catalog Dispatcher `resolve_procedural_d64`
// ============================================================================

/// Extracts a parenthesized height tuple like `(1,1,1,3)`, `(1,1;1,1;1,2)`, or `(1^5,2)`.
fn parse_height_tuple_matching_bits(text: &str, target_bits: usize) -> Option<Vec<usize>> {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'(' || bytes[i] == b'[' {
            let close = if bytes[i] == b'(' { b')' } else { b']' };
            if let Some(rel_end) = bytes[i + 1..].iter().position(|&c| c == close) {
                let inner = &text[i + 1..i + 1 + rel_end];
                if let Some(hs) = parse_height_csv(inner) {
                    if hs.len() >= 2 && hs.iter().sum::<usize>() == target_bits {
                        return Some(hs);
                    }
                }
                i += rel_end + 1;
            }
        }
        i += 1;
    }
    None
}

fn parse_height_csv(inner: &str) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    for raw_tok in inner.split(|c| c == ',' || c == ';') {
        let tok = raw_tok.trim();
        if tok.is_empty() {
            return None;
        }
        if let Some((base_s, rep_s)) = tok.split_once('^') {
            let val: usize = base_s.trim().parse().ok()?;
            let rep: usize = rep_s.trim().parse().ok()?;
            if val == 0 || rep == 0 || rep > 12 {
                return None;
            }
            for _ in 0..rep {
                out.push(val);
            }
        } else {
            let val: usize = tok.parse().ok()?;
            if val == 0 || val > 11 {
                return None;
            }
            out.push(val);
        }
    }
    if out.is_empty() { None } else { Some(out) }
}

fn parse_explicit_weil_degree(id: &str, family: &str) -> Option<usize> {
    let combined = format!("{id} {family}");
    for (pat, deg) in [
        ("GF(2^128)", 128usize),
        ("GF128", 128),
        ("GF(2^64)", 64),
        ("GF64", 64),
        ("GF(2^48)", 48),
        ("GF48", 48),
        ("GF(2^32)", 32),
        ("GF32", 32),
        ("GF(2^24)", 24),
        ("GF(2^21)", 21),
        ("F2pow17", 17),
        ("GF(2^17)", 17),
        ("GF(2^16)", 16),
        ("GF(2^15)", 15),
        ("GF(2^14)", 14),
        ("GF(2^13)", 13),
        ("GF(2^12)", 12),
        ("GF(2^11)", 11),
        ("GF(2^10)", 10),
        ("GF(2^9)", 9),
        ("GF(2^8)", 8),
        ("GF(2^7)", 7),
        ("GF(2^6)", 6),
        ("GF(2^5)", 5),
        ("GF(2^4)", 4),
        ("GF(16)", 4),
        ("GF16", 4),
        ("GF(8)", 3),
        ("GF8", 3),
        ("GF(4)", 2),
        ("GF4", 2),
        ("Galois_F4", 2),
        ("Leavitt_F4", 2),
    ] {
        if combined.contains(pat) {
            return Some(deg);
        }
    }
    None
}

fn resolve_base_for_weil(id: &str, family: &str, d0: usize) -> Option<Box<dyn ProceduralLieD64>> {
    if d0 == 3 {
        return Some(Box::new(SimpleCrossProductL3::new_with_id("L3")));
    }
    let f = family;
    let combined = format!("{id} {family}");
    if f.contains("W(m;N)") || f.contains("F(vect)") || combined.contains("W1_prime") || combined.contains("W(1;") {
        if (d0 + 1).is_power_of_two() && d0 >= 7 {
            let n = (d0 + 1).trailing_zeros() as usize;
            return Some(Box::new(ZassenhausW1Prime::new_with_id("", n)));
        }
        if let Some(w) = GeneralCartanWitt::for_dim("", d0) {
            return Some(Box::new(w));
        }
    }
    if f.contains("svect_{exp}") || combined.contains("svect_exp") {
        if let Some(sv) = SvectExp::for_dim("", d0) {
            return Some(Box::new(sv));
        }
    }
    if combined.contains("Jurman") {
        if (d0 + 2).is_power_of_two() && d0 >= 14 {
            let n = (d0 + 2).trailing_zeros() as usize;
            let g = n / 2;
            let h = n - 1 - g;
            return Some(Box::new(JurmanBiZassenhaus::new_with_id("", g, h)));
        }
    }
    if combined.contains("CarryDiag") {
        if (d0 + 1).is_power_of_two() && d0 >= 63 {
            let n = (d0 + 1).trailing_zeros() as usize;
            return Some(Box::new(CarryPoissonDGrid::carry_diag_kap2("", n)));
        }
    }
    if combined.contains("Kap2") {
        if let Some(k) = KaplanskyKap3Arf::for_dim("", d0) {
            return Some(Box::new(k));
        }
    }
    if combined.contains("Contact") {
        if d0.is_power_of_two() && d0 >= 8 {
            let m = d0.trailing_zeros() as usize;
            return Some(Box::new(DarbouxContactK::for_pow2("", m, combined.contains("K(7"))));
        }
        if (d0 + 1).is_power_of_two() && d0 >= 31 {
            let m = (d0 + 1).trailing_zeros() as usize;
            return Some(Box::new(DarbouxContactK::for_mersenne("", m, false)));
        }
    }
    // General simple base fallback for exact base dimension d0
    if (d0 + 1).is_power_of_two() && d0 >= 7 {
        let n = (d0 + 1).trailing_zeros() as usize;
        return Some(Box::new(ZassenhausW1Prime::new_with_id("", n)));
    }
    if (d0 + 2).is_power_of_two() && d0 >= 14 {
        let n = (d0 + 2).trailing_zeros() as usize;
        return Some(Box::new(HamiltonianHDoublePrime::for_bits("", n)));
    }
    if let Some(w) = GeneralCartanWitt::for_dim("", d0) {
        return Some(Box::new(w));
    }
    if let Some(sv) = SvectExp::for_dim("", d0) {
        return Some(Box::new(sv));
    }
    if let Some(n) = OrthogonalZeroDiag::solve_n_for_dim(d0) {
        return Some(Box::new(OrthogonalZeroDiag::new_with_id("", n)));
    }
    if let Some(n) = PslGf2::solve_n_for_dim(d0) {
        return Some(Box::new(PslGf2::new_with_id("", n)));
    }
    if let Some(k) = KaplanskyKap3Arf::for_dim("", d0) {
        return Some(Box::new(k));
    }
    None
}

fn try_resolve_weil(id: &str, family: &str, d: usize) -> Option<Box<dyn ProceduralLieD64>> {
    // 1. Explicit degree `r` in id/family (e.g. `Res_GF4_`, `Res_GF64_L3`, `F2pow17`)
    if let Some(r) = parse_explicit_weil_degree(id, family) {
        if d % r == 0 && certified_irred_taps_gf2(r).is_some() {
            let d0 = d / r;
            if let Some(base) = resolve_base_for_weil(id, family, d0) {
                if let Some(w) = WeilRestrictionGf2r::new(id, r, base) {
                    return Some(Box::new(w));
                }
            }
        }
    }
    // 2. Explicit `L3` / `L_3` cross-product Weil restriction (`d = 3 * r`)
    if (id.contains("L3") || family.contains("L3") || family.contains("L_3")) && d % 3 == 0 {
        let r = d / 3;
        if certified_irred_taps_gf2(r).is_some() {
            let base = Box::new(SimpleCrossProductL3::new_with_id("L3"));
            if let Some(w) = WeilRestrictionGf2r::new(id, r, base) {
                return Some(Box::new(w));
            }
        }
    }
    // 3. Scan certified degrees `r in 2..=16` (plus extended degrees) for an exact base `d0 = d / r`
    const DEGS: [usize; 26] = [
        2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 29, 32, 48,
        64, 128,
    ];
    for &r in &DEGS {
        if d % r != 0 {
            continue;
        }
        let d0 = d / r;
        if d0 < 3 {
            continue;
        }
        if let Some(base) = resolve_base_for_weil(id, family, d0) {
            if let Some(w) = WeilRestrictionGf2r::new(id, r, base) {
                return Some(Box::new(w));
            }
        }
    }
    None
}

/// Resolves a catalog `(id, family, d)` record (`3 <= d <= 2048`) to an authentic,
/// matrix-free, connected, zero-tensor procedural characteristic-2 Lie algebra.
pub fn resolve_procedural_d64(
    id: &str,
    family: &str,
    d: usize,
) -> Option<Box<dyn ProceduralLieD64>> {
    if d < 3 || d > MAX_DIM {
        return None;
    }

    // ------------------------------------------------------------------------
    // 0. Exact Stage-18 Apex IDs (S18_0001, S18_0007, S18_0008, S18_0009)
    // ------------------------------------------------------------------------
    match id {
        "S18_0001" if d == 528 => {
            return Some(Box::new(OrthogonalZeroDiag::new_with_id(id, 33)));
        }
        "S18_0007" if d == 64 => {
            return Some(Box::new(SkryabinTypeI::new_with_id(id, &[1, 1, 2, 2], 0)));
        }
        "S18_0008" if d == 1023 => {
            return Some(Box::new(ZassenhausW1Prime::new_with_id(id, 10)));
        }
        "S18_0009" if d == 2048 => {
            return Some(Box::new(DarbouxContactK::for_pow2(id, 11, true)));
        }
        "S18_0009" if d == 2047 => {
            return Some(Box::new(DarbouxContactK::for_mersenne(id, 11, false)));
        }
        _ => {}
    }

    // ------------------------------------------------------------------------
    // 1. Stage-19 Modified-CITF Skryabin MSB Strata (`Stage19_CITF_*`)
    // ------------------------------------------------------------------------
    if id.contains("Stage19_CITF")
        || family.contains("Stage19_CITF")
        || family.contains("Modified_CITF")
    {
        if (d + 1).is_power_of_two() {
            let m = (d + 1).trailing_zeros() as usize;
            if (5..=11).contains(&m) {
                let alg = if id.contains("ShallowOrth") || family.contains("ShallowOrth") {
                    Stage19CitfMsb::shallow_orth(m, id)
                } else if id.contains("Decoupled") || family.contains("Decoupled") {
                    Stage19CitfMsb::decoupled(m, id)
                } else if id.contains("ChainDet1") || family.contains("ChainDet1") {
                    if m >= 6 {
                        Stage19CitfMsb::chain_det1(m, id)
                    } else {
                        Stage19CitfMsb::coupled(m, id)
                    }
                } else if id.contains("Coupled")
                    || family.contains("Coupled")
                    || id.contains("3Flag")
                    || id.contains("Cascade")
                {
                    Stage19CitfMsb::coupled(m, id)
                } else {
                    Stage19CitfMsb::shallow_orth(m, id)
                };
                return Some(Box::new(alg));
            }
        }
    }

    // ------------------------------------------------------------------------
    // 2. Generic Weil Restriction `Res_{GF(2^r)/GF(2)}(...)` & F4 Doubles
    // ------------------------------------------------------------------------
    if id.starts_with("Res_")
        || family.contains("Res_{GF")
        || family.contains("Res_GF")
        || family.contains("WeilRes")
        || family.contains("Leavitt_F4")
        || family.contains("Galois_F4")
        || family.contains("ScalarExt")
    {
        if let Some(w) = try_resolve_weil(id, family, d) {
            return Some(w);
        }
    }

    // ------------------------------------------------------------------------
    // 3. Darboux Contact `K(2r + 1; N)'`
    // ------------------------------------------------------------------------
    if family.contains("Contact")
        || id.starts_with("K(")
        || id.starts_with("K'(")
        || id.contains("Contact_K")
        || family.contains("Cartan K(")
    {
        if d.is_power_of_two() {
            let bits = d.trailing_zeros() as usize;
            if (3..=11).contains(&bits) {
                if let Some(hs) = parse_height_tuple_matching_bits(id, bits) {
                    if hs.len() >= 3 && hs.len() % 2 == 1 && (hs.len() / 2) % 2 == 1 {
                        return Some(Box::new(DarbouxContactK::new_with_id(id, &hs)));
                    }
                }
                let prefer_k7 = family.contains("K(7") || id.contains("K(7") || bits >= 8;
                return Some(Box::new(DarbouxContactK::for_pow2(id, bits, prefer_k7)));
            }
        } else if (d + 1).is_power_of_two() {
            let bits = (d + 1).trailing_zeros() as usize;
            if (5..=11).contains(&bits) {
                if let Some(hs) = parse_height_tuple_matching_bits(id, bits) {
                    if hs.len() >= 5 && hs.len() % 2 == 1 && (hs.len() / 2) % 2 == 0 {
                        return Some(Box::new(DarbouxContactK::new_with_id(id, &hs)));
                    }
                }
                let prefer_k9 = id.contains("K9") || family.contains("K(9");
                return Some(Box::new(DarbouxContactK::for_mersenne(id, bits, prefer_k9)));
            }
        }
    }

    // ------------------------------------------------------------------------
    // 4. Classical & Kaplansky Quadrics (`PslGf2`, `KaplanskyKap3Arf`, `o_I'(N)`)
    // ------------------------------------------------------------------------
    if id.contains("psl")
        || id.contains("psu")
        || family.contains("psl")
        || family.contains("psu")
        || family.contains("Classical_A")
        || family.contains("Chevalley_A")
        || family.contains("Desup_Classical_SL")
        || family.contains("F(sl/psl)")
    {
        if let Some(n) = PslGf2::solve_n_for_dim(d) {
            return Some(Box::new(PslGf2::new_with_id(id, n)));
        }
    }

    if id.contains("Kap_4")
        || id.contains("Kap4")
        || family.contains("Kap4")
        || id.contains("Kap_2")
        || id.contains("Kap2(8)")
        || family.contains("Kawasumi_WeylClifford_Kap2")
        || family.contains("KaplanskyKap3Arf")
    {
        if let Some(k) = KaplanskyKap3Arf::for_dim(id, d) {
            return Some(Box::new(k));
        }
    }

    if id.contains("oI_prime")
        || id.contains("o_I")
        || id.contains("Kap_3")
        || family.contains("Kaplansky_Kap3")
        || family.contains("Orthogonal_ZeroDiag")
        || family.contains("Symplectic_Orthogonal")
    {
        if let Some(n) = OrthogonalZeroDiag::solve_n_for_dim(d) {
            return Some(Box::new(OrthogonalZeroDiag::new_with_id(id, n)));
        }
        if let Some(k) = KaplanskyKap3Arf::for_dim(id, d) {
            return Some(Box::new(k));
        }
    }

    // ------------------------------------------------------------------------
    // 5. Zassenhaus `W(1; n)'` & General Cartan `W(m; N)`
    // ------------------------------------------------------------------------
    if family.contains("Zassenhaus")
        || id.starts_with("W(1;")
        || id.contains("W1_prime")
        || family.contains("W(m;N)")
        || family.contains("F(vect)")
        || family.contains("GeneralCartan")
        || id.starts_with("W(")
    {
        if (d + 1).is_power_of_two() && d >= 7 {
            let n = (d + 1).trailing_zeros() as usize;
            return Some(Box::new(ZassenhausW1Prime::new_with_id(id, n)));
        }
        if let Some(w) = GeneralCartanWitt::for_dim(id, d) {
            return Some(Box::new(w));
        }
    }

    // ------------------------------------------------------------------------
    // 6. Special `svect_{exp}`, `SkryabinTypeI`, `CarryPoissonDGrid`,
    //    `Jurman`, `Kap_1`, and `HamiltonianHDoublePrime`
    // ------------------------------------------------------------------------
    if family.contains("svect_{exp}") || id.contains("svect_exp") {
        if let Some(sv) = SvectExp::for_dim(id, d) {
            return Some(Box::new(sv));
        }
    }

    if family.contains("Skryabin_TypeI")
        || family.contains("Type_I_Conformal")
        || id.contains("TypeI")
    {
        if d.is_power_of_two() {
            let bits = d.trailing_zeros() as usize;
            if (4..=11).contains(&bits) {
                if let Some(hs) = parse_height_tuple_matching_bits(id, bits) {
                    if hs.len() >= 4 && hs.len() % 4 == 0 {
                        return Some(Box::new(SkryabinTypeI::new_with_id(id, &hs, 0)));
                    }
                }
                return Some(Box::new(SkryabinTypeI::for_even_pow2(id, bits)));
            }
        } else if (d + 1).is_power_of_two() {
            let bits = (d + 1).trailing_zeros() as usize;
            if (6..=11).contains(&bits) {
                if let Some(hs) = parse_height_tuple_matching_bits(id, bits) {
                    if hs.len() == 6 || hs.len() == 10 {
                        return Some(Box::new(SkryabinTypeI::new_with_id(id, &hs, 0)));
                    }
                }
                return Some(Box::new(SkryabinTypeI::for_mersenne(id, bits)));
            }
        }
    }

    if family.contains("Jurman") || id.contains("Jurman") {
        if (d + 2).is_power_of_two() && d >= 14 {
            let n = (d + 2).trailing_zeros() as usize;
            let g = n / 2;
            let h = n - 1 - g;
            return Some(Box::new(JurmanBiZassenhaus::new_with_id(id, g, h)));
        }
    }

    if family.contains("Kaplansky_Kap1")
        || id.starts_with("Kap_1(")
        || id.contains("Kap1")
        || family.contains("Desup_KapLS2")
    {
        if (d + 2).is_power_of_two() && d >= 14 {
            let n = (d + 2).trailing_zeros() as usize;
            return Some(Box::new(KaplanskyType1::new_with_id(id, n)));
        }
    }

    if family.contains("Carry_Stacked")
        || id.contains("CarryDiag")
        || family.contains("Kawasumi_Blockwise")
        || id.starts_with("Alt_H")
        || family.contains("Projective_Orthogonal")
        || family.contains("Baseline_Projective")
        || id.starts_with("PG")
        || family.contains("Phi(1)")
        || family.contains("Phi1")
        || id.contains("Phi1")
        || family.contains("Lebedev")
        || family.contains("DGrid")
        || family.contains("Nonalternating Hamiltonian")
        || family.contains("Kondrateva")
        || family.contains("Triality")
        || family.contains("Fano")
    {
        if (d + 1).is_power_of_two() {
            let bits = (d + 1).trailing_zeros() as usize;
            if (5..=11).contains(&bits) {
                if family.contains("Phi(1)") || family.contains("Phi1") || id.contains("Phi1") {
                    return Some(Box::new(CarryPoissonDGrid::h2_phi1(id, 1, bits - 1)));
                }
                if family.contains("Projective")
                    || id.starts_with("PG")
                    || family.contains("Lebedev_PureOrth")
                    || family.contains("Nonalternating Hamiltonian")
                {
                    return Some(Box::new(CarryPoissonDGrid::projective_orth(id, bits)));
                }
                if bits >= 6 {
                    if family.contains("Kawasumi_Blockwise") || id.starts_with("Alt_H") {
                        return Some(Box::new(CarryPoissonDGrid::alt_kap2(id, bits)));
                    }
                    return Some(Box::new(CarryPoissonDGrid::carry_diag_kap2(id, bits)));
                }
            }
        }
    }

    if family.contains("Hamiltonian")
        || family.contains("Undeformed_Exact")
        || family.contains("Type_II")
        || family.contains("Type_III")
        || family.contains("Char2SimpleClass")
        || family.contains("svect_{1+u}")
        || family.contains("me^(1)")
        || id.starts_with("H6_")
        || id.starts_with("H4_")
        || id.starts_with("H''")
    {
        if (d + 2).is_power_of_two() && d >= 14 {
            let bits = (d + 2).trailing_zeros() as usize;
            if let Some(hs) = parse_height_tuple_matching_bits(id, bits) {
                if hs.len() >= 2 && hs.len() % 2 == 0 {
                    return Some(Box::new(HamiltonianHDoublePrime::new_with_id(id, &hs)));
                }
            }
            return Some(Box::new(HamiltonianHDoublePrime::for_bits(id, bits)));
        }
        if (d + 1).is_power_of_two() && d >= 63 {
            let bits = (d + 1).trailing_zeros() as usize;
            return Some(Box::new(CarryPoissonDGrid::alt_kap2(id, bits)));
        }
        if d.is_power_of_two() && d >= 16 {
            let bits = d.trailing_zeros() as usize;
            return Some(Box::new(SkryabinTypeI::for_even_pow2(id, bits)));
        }
    }

    if id == "L3" || family.contains("CrossProduct") {
        if d == 3 {
            return Some(Box::new(SimpleCrossProductL3::new_with_id(id)));
        }
    }

    None
}

// ============================================================================
// SECTION 5: Mandatory Standalone Unit Tests (`#[cfg(test)] mod tests`)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    fn current_rss_mib() -> f64 {
        if let Ok(s) = std::fs::read_to_string("/proc/self/statm") {
            if let Some(pages) = s
                .split_whitespace()
                .nth(1)
                .and_then(|x| x.parse::<usize>().ok())
            {
                return (pages as f64 * 4096.0) / (1024.0 * 1024.0);
            }
        }
        0.0
    }

    #[cfg(not(target_os = "linux"))]
    fn current_rss_mib() -> f64 {
        0.0
    }

    /// Rabin irreducibility test over GF(2) for polynomial of degree `r <= 16`.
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
        let mut f = 1u32 << r;
        for &t in taps {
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
        let mut cur = 2u32; // x
        let mut pow_at = vec![0u32; r + 1];
        for step in 1..=r {
            cur = poly_mul_mod_u32(cur, cur, f, r);
            pow_at[step] = cur;
        }
        if pow_at[r] != 2 {
            return false;
        }
        for &pd in &pdivs {
            if poly_gcd_u32(f, pow_at[r / pd] ^ 2) != 1 {
                return false;
            }
        }
        true
    }

    #[test]
    fn test_certified_irreducible_polys_r2_to_r16() {
        for r in 2..=16 {
            let taps = certified_irred_taps_gf2(r).expect("missing taps for r in 2..=16");
            assert!(
                is_irreducible_gf2_u32(r, taps),
                "Polynomial for r={} taps={:?} failed Rabin irreducibility test!",
                r,
                taps
            );
        }
        // Verify extended degrees <= 29 as well
        for &r in &[17usize, 19, 21, 23, 24, 25, 29] {
            let taps = certified_irred_taps_gf2(r).unwrap();
            assert!(
                is_irreducible_gf2_u32(r, taps),
                "Polynomial for r={} taps={:?} failed Rabin irreducibility test!",
                r,
                taps
            );
        }
    }

    #[test]
    fn test_l3_cross_product_base() {
        let l3 = SimpleCrossProductL3::new_with_id("L3_base");
        let summary = l3.audit_connected_perfect_z0();
        assert_eq!(summary.dim, 3);
        assert_eq!(summary.derived_dim, 3);
        assert_eq!(summary.center_dim, 0);
        assert_eq!(summary.ideal_closure_e0_dim, 3);
        assert!(summary.is_perfect_z0_connected);
    }

    #[test]
    fn test_all_four_stage19_msb_strata_d63_to_d2047() {
        let cases: &[(&str, &str, usize)] = &[
            ("Stage19_CITF_d63_4_2_ShallowOrth", "Stage19_CITF_Skryabin", 63),
            ("Stage19_CITF_d127_5_1_1_Decoupled", "Stage19_CITF_Skryabin", 127),
            ("Stage19_CITF_d255_5_2_1_Coupled", "Stage19_CITF_Skryabin", 255),
            ("Stage19_CITF_d511_5_2_2_ChainDet1", "Stage19_CITF_Skryabin", 511),
            ("Stage19_CITF_d1023_8_2_ShallowOrth", "Stage19_CITF_Skryabin", 1023),
            ("Stage19_CITF_d2047_7_2_2_ChainDet1", "Stage19_CITF_Skryabin", 2047),
        ];
        for &(id, fam, d) in cases {
            let alg = resolve_procedural_d64(id, fam, d)
                .unwrap_or_else(|| panic!("Failed to resolve Stage-19 ({}, {}, {})", id, fam, d));
            assert_eq!(alg.dim(), d);
            let sum = alg.audit_connected_perfect_z0();
            assert!(
                sum.is_perfect_z0_connected,
                "Stage-19 audit failed for {} (d={}): {:?}",
                id,
                d,
                sum
            );
        }
    }

    #[test]
    fn test_comprehensive_catalog_dispatch_matrix_d64_to_d2048() {
        // 28 distinct (id, family, d) tuples spanning ALL 6 families and ALL required
        // dimensions: d = 64, 66, 78, 80, 120, 126, 127, 128, 192, 254, 255, 256,
        // 384, 510, 511, 528, 1023, 2047 (plus 91, 96, 98, 136, 496, 512, 2048).
        let cases: &[(&str, &str, usize)] = &[
            // d = 64 (W, svect_exp, SkryabinTypeI, DarbouxContactK, S18_0007)
            ("BGLLS-BASE-062", "W(m;N)=F(vect)", 64),
            ("BGLLS-BASE-135", "svect_{exp}(m;N)", 64),
            ("Skryabin_H4_TypeI(1,1,1,3)_v3_d64", "Type_I_Conformal", 64),
            ("s15_d64_contact", "Contact_K_Even", 64),
            ("S18_0007", "Stage18_TemperleyLieb_Coxeter_Ultrametric", 64),
            // d = 66, 78, 91 (OrthogonalZeroDiag o_I'(N) / Kap_3(N))
            ("Kap_3(12)_oI_prime_d66", "Kaplansky_Kap3", 66),
            ("Kap_3(13)_oI_prime_d78", "Kaplansky_Kap3", 78),
            ("Kap_3(14)_oI_prime_d91", "Kaplansky_Kap3", 91),
            // d = 80, 98 (PslGf2: odd n=9 and even n=10 center-quotient!)
            ("Chev_A8_prime_psl9_d80", "Chevalley_Classical_A", 80),
            ("psl_10_GF2_d98", "Chevalley_Untwisted_psl", 98),
            // d = 96 (General Cartan W(3; N))
            ("W(3;1,2,2)_d96", "W(m;N)=F(vect)", 96),
            // d = 120 (Kaplansky Arf-0 quadric AND psl_11)
            ("Kap_4_0(8)_d120", "Kaplansky_Kap4_Arf0", 120),
            ("psl_11_GF2_d120", "Chevalley_Classical_A", 120),
            // d = 126 (WeilRestriction 2x63 AND Hamiltonian H'')
            ("Res_GF4_W1_prime(6)_d126", "Res_{GF(2^r)/GF(2)}(W(m;N)=F(vect))", 126),
            ("H6_Pi6_Derived(1,1;1,1;1,2)_d126", "Hamiltonian_H_DoublePrime", 126),
            // d = 127 (Zassenhaus, CarryDiag DGrid, Darboux Contact K(5)')
            ("W(1;7_prime)_d127", "Zassenhaus Cartan W(1;m)'", 127),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", 127),
            ("K(5;(1,1,1,1,3)_prime)_d127", "5-Flag Filtered Cartan K(5;(1,1,1,1,3))'", 127),
            // d = 128 (svect_exp, Contact K(7))
            ("BGLLS-BASE-svect_d128", "svect_{exp}(m;N)", 128),
            ("Contact_K(7;1^7)_d128", "Contact_K(7;N)", 128),
            // d = 136 (Kaplansky Arf-1 quadric)
            ("Kap_4_1(8)_d136", "Kaplansky_Kap4_Arf1", 136),
            // d = 192 (WeilRestriction 64 x 3 via L_3 AND 3 x 64 via W(m; N))
            ("Res_GF64_L3_d192", "Res_{GF(2^64)/GF(2)}(L_3)", 192),
            ("BGLLS-GAL-W_d192", "Res_{GF(2^r)/GF(2)}(W(m;N)=F(vect))", 192),
            // d = 254 (WeilRestriction 2x127 AND Undeformed Hamiltonian H'')
            ("Res_GF4_W1_prime(7)_d254", "Leavitt_F4_Doubled", 254),
            ("Skryabin_H4_Baseline_Undeformed_d254", "Undeformed_Exact_Omega0", 254),
            // d = 255 (Kap_2(8) quadric/symplectic AND H2 Phi(1) DGrid)
            ("Kaplansky_Kap2(8)_Kawasumi4Site_d255", "Kawasumi_WeylClifford_Kap2", 255),
            ("Hamiltonian_H2_Phi1(3,5)_d255", "Baseline_Hamiltonian_Phi1", 255),
            // d = 256 (Darboux Contact K(7) AND Skryabin Type I)
            ("BGLLS-BASE-174", "Contact_K(7;N)", 256),
            ("Skryabin_H4_TypeI(1,1,2,4)_v0_d256", "Skryabin_TypeI", 256),
            // d = 384 (WeilRestriction 128 x 3 via L_3 AND W(3; N))
            ("Res_GF128_L3_d384", "Res_{GF(2^128)/GF(2)}(L_3)", 384),
            ("W(3;2,2,3)_d384", "W(m;N)=F(vect)", 384),
            // d = 496 (Kaplansky Arf-0 quadric Q_0 on F_2^{10})
            ("Kap_4_0(10)_d496", "Kaplansky_Kap4_Arf0", 496),
            // d = 510 (WeilRestriction 2x255 AND Kap_1(9) AND Jurman)
            ("Res_GF4_W1_prime(8)_d510", "Leavitt_F4_Doubled", 510),
            ("Kap_1(9)_d510", "Kaplansky_Kap1", 510),
            ("Jurman_B(4,4)_d510", "Jurman_BiZassenhaus_GF2", 510),
            // d = 511 (Projective Orthogonal PG62, Skryabin Type I, Contact K9')
            ("PG62_H8_I8(1^7,2)_d511", "Projective_Orthogonal_Grid", 511),
            ("Skryabin_H6_TypeI(1^5,4)_v0_d511", "Skryabin_TypeI", 511),
            ("Contact_K9_prime(1^9)_d511", "Contact_K_prime", 511),
            // d = 512 (svect_exp)
            ("svect_exp_d512", "svect_{exp}(m;N)", 512),
            // d = 528 (S18_0001 o_I'(33) AND Kap_4_1(10) Arf-1 quadric)
            ("S18_0001", "Stage18_Symplectic_Orthogonal_Prolongation_d528", 528),
            ("Kap_4_1(10)_d528", "Kaplansky_Kap4_Arf1", 528),
            // d = 1023 (S18_0008 Zassenhaus W(1;10)')
            ("S18_0008", "Stage18_Unified_4Paper_Mersenne_Tower", 1023),
            // d = 2047 (Zassenhaus W(1;11)')
            ("W(1;11)_prime_d2047", "Zassenhaus_W1", 2047),
            // d = 2048 (S18_0009 Darboux Contact Apex)
            ("S18_0009", "Stage18_Unified_4Paper_Contact_Apex", 2048),
        ];

        for &(id, fam, d) in cases {
            let alg = resolve_procedural_d64(id, fam, d)
                .unwrap_or_else(|| panic!("Dispatcher returned None for ({}, {}, {})", id, fam, d));
            assert_eq!(alg.dim(), d, "Dimension mismatch for {}", id);
            assert_eq!(alg.id(), id, "ID mismatch for {}", id);

            let summary = alg.audit_connected_perfect_z0();
            assert_eq!(summary.alt_violations, 0, "Alt violation on {}: {:?}", id, summary);
            assert_eq!(summary.sym_violations, 0, "Sym violation on {}: {:?}", id, summary);
            assert_eq!(
                summary.jacobi_violations, 0,
                "Jacobi violation on {}: {:?}",
                id, summary
            );
            assert!(
                summary.jacobi_checked >= 200,
                "Too few Jacobi checks on {}: {}",
                id,
                summary.jacobi_checked
            );
            assert_eq!(
                summary.derived_dim, d,
                "Not perfect on {}: derived_dim={} != {}",
                id,
                summary.derived_dim,
                d
            );
            assert_eq!(
                summary.center_dim, 0,
                "Non-zero center on {}: center_dim={}",
                id,
                summary.center_dim
            );
            assert_eq!(
                summary.ideal_closure_e0_dim, d,
                "Not connected single-component on {}: ideal_closure(e_0)={} != {}",
                id,
                summary.ideal_closure_e0_dim,
                d
            );
            assert!(summary.connected_single_component);
            assert!(summary.is_perfect_z0_connected);
        }

        // Verify RSS stays strictly under 32 MiB!
        let rss_mib = current_rss_mib();
        println!(
            "  [OK] Audited {} procedural algebras (d=64..2048); /proc/self/statm RSS = {:.2} MiB (< 32 MiB)",
            cases.len(),
            rss_mib
        );
        assert!(
            rss_mib < 32.0,
            "RSS exceeded 32 MiB ceiling: {:.2} MiB",
            rss_mib
        );
    }

    #[test]
    fn test_invalid_queries_return_none() {
        assert!(resolve_procedural_d64("bad", "UnknownFamily", 0).is_none());
        assert!(resolve_procedural_d64("bad", "UnknownFamily", 2).is_none());
        assert!(resolve_procedural_d64("bad", "UnknownFamily", 67).is_none());
        assert!(resolve_procedural_d64("bad", "Zassenhaus_W1", 4095).is_none());
    }
}

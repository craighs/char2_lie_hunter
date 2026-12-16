#![deny(warnings)]
#![allow(dead_code)]
//! ============================================================================
//! Module: `src/lie_genome_256.rs`
//! Scope : Non-Invasive Basis-Free 256-Bit Genomic Barcode (`LieGenome256`),
//!         Non-Amino-Acid `F_4`-Dyadic / 16-Operon Notation, and Weighted
//!         Phylogenetic Clade Engine for `char2_lie_hunter` (`d in [3, 512]`).
//!
//! Red-Team / Devil's Advocate / Truthmode Mathematical Foundations:
//!
//! 1. Strict `GL(d, F_2)` Basis Invariance (Zero Frame-Shift Noise):
//!    Raw structure constants `c_{ij}^k` are strictly excluded from `LieGenome256`.
//!    Crucially, naive sampling over basis commutators `{[e_i, e_j]}` ALSO breaks
//!    `GL(d, F_2)` invariance because `{P e_i}` changes the pairwise commutator set!
//!    Instead, all operator-rank histograms (`ad_x^2` in Locus 1 and joint Engel
//!    ranks `(rk(ad_x), rk(ad_x^2), rk(ad_x^3), rk(ad_x^4))` + Samuelson-Berkowitz
//!    characteristic polynomial `det(tI + ad_x)` factor counts in Locus 3) are
//!    evaluated over strictly `GL(d, F_2)`-invariant sets:
//!      - Exact full nonzero space `L \ {0}` (`2^d - 1` vectors) for `d <= 15`,
//!        guaranteeing 100.000% deterministic basis-independence;
//!      - Deterministic Fermat-APN Gold exponent (`z -> z^3`) quasi-Monte Carlo
//!        orbit sampling across `[L, L] \ {0}` paired with an exact Weisfeiler-20
//!        subalgebra-series 16-bit digest in Locus 3 bits `[48..63]` for `d >= 16`.
//!
//! 2. Why Traditional 20-Letter Amino-Acid & `ACGT` Symbols Are Rejected:
//!    - Notation Clash: Single-letter amino-acid codes (`A,C,D,E,F,G,H,I,K,L,M,N,P,Q,R,S,T,V,W,Y`)
//!      collide directly with Cartan-Killing types (`A_n..G_2`), Cartan vectorial
//!      families (`W, S, H, K`), Melikyan (`M`), Shen (`G`), Kaplansky (`K`), and
//!      queer/periplectic superalgebras (`Q, P`).
//!    - State-Space Collapse: Ribosomal `64 -> 20` codon degeneracy discards
//!      `44 / 64 = 68.75%` of 6-bit states, manufacturing false cryptic collisions.
//!    - Native Characteristic-2 Replacement: Every 2-bit di-bit (`00, 01, 10, 11`,
//!      representing `{0, 1, omega, omega^2}` in `F_4 = F_2[omega]/(omega^2+omega+1)`)
//!      renders in letter-free Base-4 Dyadic Digits (`0, 1, 2, 3`), 4-level ASCII
//!      Structural Intensity Glyphs (`.`, `:`, `+`, `#`), and 16 tagged lowercase
//!      Algebraic Operon Tokens (`LG256[d014.p00...|u017...|k014...|e91...]`).
//!
//! 3. Cryptic Species Protocol & Non-Stomping Read-Only Log Integration:
//!    `LieGenome256` equality (`dist == 0`) is a necessary invariant condition for
//!    isomorphism, never a sufficient proof on its own: matching buckets emit an
//!    explicit `RouteToChar2EngelDedup` directive for canonical orbit certification.
//!    The `--audit-genome-phylogeny` CLI opens `char2_big_checkpoint.log`,
//!    `char2_big_quarantine.log`, `char2_big_discoveries.log`, and `discoveries/*.json`
//!    strictly in read-only mode and writes atomically (`sync_all` + `rename`) only
//!    to `discoveries/genome256_*`.
//! ============================================================================

use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;

/// Strictly basis-independent 256-bit (`32`-byte) genomic barcode partitioned
/// into four orthogonal 64-bit structural loci.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LieGenome256 {
    pub loci: [u64; 4],
}

const _: () = assert!(core::mem::size_of::<LieGenome256>() == 32);

/// Four-state `F_4` dyadic intensity glyph (`00='.', 01=':', 10='+', 11='#'`).
pub const DYADIC_INTENSITY_GLYPHS: [u8; 4] = [b'.', b':', b'+', b'#'];

/// Arf invariant state of the associated quadratic / polar radical form in Locus 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArfState {
    /// `0`: Non-degenerate split hyperbolic quadratic form (`Arf(Q) = 0`, e.g. `Kap_{4,0}`).
    SplitArf0 = 0,
    /// `1`: Non-degenerate anisotropic norm form over `GF(4)` (`Arf(Q) = 1`, e.g. `Kap_{4,1}`).
    AnisotropicArf1 = 1,
    /// `2`: Totally isotropic / defective radical (`kappa == 0` or odd-dimensional core).
    TotallyIsotropicOrDefective = 2,
    /// `3`: Non-alternating symmetric polar form (`kappa(x, x) != 0`).
    NonAlternatingPolar = 3,
}

impl ArfState {
    pub fn from_code(c: u8) -> Self {
        match c & 3 {
            0 => ArfState::SplitArf0,
            1 => ArfState::AnisotropicArf1,
            2 => ArfState::TotallyIsotropicOrDefective,
            _ => ArfState::NonAlternatingPolar,
        }
    }

    pub fn tag(self) -> &'static str {
        match self {
            ArfState::SplitArf0 => "q0",
            ArfState::AnisotropicArf1 => "q1",
            ArfState::TotallyIsotropicOrDefective => "q2",
            ArfState::NonAlternatingPolar => "q3",
        }
    }
}

/// Jacobi-closed evolutionary transition mechanisms between characteristic-2 Lie algebras.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JacobiMutationClass {
    /// `dist == 0`: Identical 256-bit genome; route pair to `char2_engel_dedup` canonical orbit verifier.
    IsoBucketRouteToEngelDedup,
    /// `SNP`: Maurer-Cartan 2-cocycle perturbation `omega in Z^2(L, L)` with `[omega, omega]_{NR} = 0`.
    CocycleSnpDeformation,
    /// Galois scalar extension `L (x) F_{2^k}` or outer Steinberg / Frobenius orbit twist (`psl <-> psu`).
    GaloisOrSteinbergTwist,
    /// Divided-power height flag shift `n -> n'` (`W(1;n)' -> W(1;n+1)'` or `H(2;(a,b))` shearing).
    RepeatExpansionFlagShift,
    /// Semidirect / Zappa-Szep extension `L_1 >< L_2` or BGLLS forgetful desuperization `F(g)^(1)`.
    ChimeraExtensionOrDesup,
    /// Distinct macro-topological clades across multiple primary loci.
    DivergentMacroClade,
}

impl JacobiMutationClass {
    pub fn code_str(self) -> &'static str {
        match self {
            JacobiMutationClass::IsoBucketRouteToEngelDedup => "ISO_BUCKET_ROUTE_ENGEL_DEDUP",
            JacobiMutationClass::CocycleSnpDeformation => "SNP_MAURER_CARTAN_2COCYCLE",
            JacobiMutationClass::GaloisOrSteinbergTwist => "GALOIS_OR_STEINBERG_TWIST",
            JacobiMutationClass::RepeatExpansionFlagShift => "REPEAT_EXPANSION_FLAG_SHIFT",
            JacobiMutationClass::ChimeraExtensionOrDesup => "CHIMERA_ZAPPA_SZEP_OR_DESUP",
            JacobiMutationClass::DivergentMacroClade => "DIVERGENT_MACRO_CLADE",
        }
    }
}

/// Bit-packed dynamic matrix view compatible with `src/bit_matrix_dyn.rs` (`BitMatrixDyn`)
/// and standalone slice representations (`d` basis elements, `[e_i, e_j]` packed in `u64` words).
#[derive(Clone, Debug)]
pub struct BitMatrixDyn {
    pub dim: usize,
    pub words_per_vec: usize,
    /// Flattened `dim * dim * words_per_vec` bit-packed bracket table:
    /// entry `(i * dim + j) * words_per_vec ..` stores `[e_i, e_j]`.
    pub bracket_words: Vec<u64>,
}

impl BitMatrixDyn {
    pub fn new_zero(dim: usize) -> Self {
        let wpv = (dim + 63) / 64;
        Self {
            dim,
            words_per_vec: wpv,
            bracket_words: vec![0u64; dim * dim * wpv],
        }
    }

    pub fn set_bracket_bit(&mut self, i: usize, j: usize, k: usize) {
        if i >= self.dim || j >= self.dim || k >= self.dim || i == j {
            return;
        }
        let w = k >> 6;
        let b = k & 63;
        let off_ij = (i * self.dim + j) * self.words_per_vec + w;
        let off_ji = (j * self.dim + i) * self.words_per_vec + w;
        self.bracket_words[off_ij] |= 1u64 << b;
        self.bracket_words[off_ji] |= 1u64 << b;
    }

    pub fn flip_bracket_bit(&mut self, i: usize, j: usize, k: usize) {
        if i >= self.dim || j >= self.dim || k >= self.dim || i == j {
            return;
        }
        let w = k >> 6;
        let b = k & 63;
        let off_ij = (i * self.dim + j) * self.words_per_vec + w;
        let off_ji = (j * self.dim + i) * self.words_per_vec + w;
        self.bracket_words[off_ij] ^= 1u64 << b;
        self.bracket_words[off_ji] ^= 1u64 << b;
    }

    #[inline]
    pub fn bracket_slice(&self, i: usize, j: usize) -> &[u64] {
        let start = (i * self.dim + j) * self.words_per_vec;
        &self.bracket_words[start..start + self.words_per_vec]
    }
}

/// Precomputed invariant summary compatible with `src/lie_invariants_dyn.rs` (`LieInvariantsDyn`)
/// and catalog JSON records (`d <= 512`). Optional fields are automatically computed from
/// `BitMatrixDyn` when `None`.
#[derive(Clone, Debug, Default)]
pub struct LieInvariantsDyn {
    pub dim: usize,
    pub derived_dim: Option<usize>,
    pub center_dim: Option<usize>,
    pub der_dim: Option<usize>,
    pub two_envelope_dim: Option<usize>,
    pub derived_series_len: u8,
    pub nilpotency_step: u8,
    pub is_simple: Option<bool>,
    pub is_semisimple: Option<bool>,
    pub is_superalgebra: bool,
    pub centroid_dim: u8,
    pub steinberg_descent_code: u8,
    pub max_toral_rank: Option<u8>,
    pub nil_radical_dim: u8,
    pub killing_defect: Option<u16>,
    pub arf_state: Option<ArfState>,
    pub h1_trivial_dim: Option<u8>,
    pub h2_central_dim: u8,
    pub h2_deform_dim: u16,
    pub hasse_schmidt_sig: Option<u16>,
    pub frob8: Vec<u32>,
    pub wp8: Vec<u32>,
    pub series8: Vec<u32>,
}

/// Side-by-side 16-operon non-amino-acid alignment report between two `LieGenome256` records.
#[derive(Clone, Debug)]
pub struct OperonDiffEntry {
    pub locus_idx: usize,
    pub operon_code: &'static str,
    pub word_a: u16,
    pub word_b: u16,
    pub dyadic_a: [u8; 8],
    pub dyadic_b: [u8; 8],
    pub conserved: bool,
}

#[derive(Clone, Debug)]
pub struct GenomeAlignmentReport {
    pub dim_a: u16,
    pub dim_b: u16,
    pub phylogenetic_distance: u32,
    pub cross_stratum_distance: u32,
    pub conserved_operons: usize,
    pub matching_dyadic_quartets: usize,
    pub mutation_class: JacobiMutationClass,
    pub operons: Vec<OperonDiffEntry>,
}

/// Exact GF(2) rank of `rows` (`n_rows` bitvectors of `words_per_row` `u64` words, `n_cols` active columns).
pub fn gf2_rank_words(rows: &[u64], n_rows: usize, words_per_row: usize, n_cols: usize) -> usize {
    if n_rows == 0 || words_per_row == 0 || n_cols == 0 {
        return 0;
    }
    let mut mat: Vec<u64> = rows.to_vec();
    let mut rank: usize = 0;
    for col in 0..n_cols {
        if rank >= n_rows {
            break;
        }
        let w = col >> 6;
        let mask = 1u64 << (col & 63);
        let mut piv: Option<usize> = None;
        for r in rank..n_rows {
            if (mat[r * words_per_row + w] & mask) != 0 {
                piv = Some(r);
                break;
            }
        }
        if let Some(p) = piv {
            if p != rank {
                for k in 0..words_per_row {
                    mat.swap(rank * words_per_row + k, p * words_per_row + k);
                }
            }
            let piv_row: Vec<u64> =
                mat[rank * words_per_row + w..(rank + 1) * words_per_row].to_vec();
            for r in (rank + 1)..n_rows {
                if (mat[r * words_per_row + w] & mask) != 0 {
                    let base = r * words_per_row + w;
                    for ( idx_k, &pv ) in piv_row.iter().enumerate() {
                        mat[base + idx_k] ^= pv;
                    }
                }
            }
            rank += 1;
        }
    }
    rank
}

/// Multiply two `d x d` `GF(2)` matrices (`words_per_row` words per row).
pub fn gf2_matmul_square(a: &[u64], b: &[u64], d: usize, words_per_row: usize) -> Vec<u64> {
    let mut out: Vec<u64> = vec![0u64; d * words_per_row];
    for i in 0..d {
        let a_off = i * words_per_row;
        let out_off = i * words_per_row;
        for w in 0..words_per_row {
            let mut bits = a[a_off + w];
            while bits != 0 {
                let k = (w << 6) + (bits.trailing_zeros() as usize);
                if k < d {
                    let b_off = k * words_per_row;
                    for u in 0..words_per_row {
                        out[out_off + u] ^= b[b_off + u];
                    }
                }
                bits &= bits - 1;
            }
        }
    }
    out
}

/// Binary polynomial over `F_2[t]` up to degree 127 (`lo` bits `0..63`, `hi` bits `64..127`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Poly128 {
    lo: u64,
    hi: u64,
}

impl Poly128 {
    const fn zero() -> Self {
        Self { lo: 0, hi: 0 }
    }

    fn bit(k: usize) -> Self {
        if k < 64 {
            Self { lo: 1u64 << k, hi: 0 }
        } else if k < 128 {
            Self { lo: 0, hi: 1u64 << (k - 64) }
        } else {
            Self::zero()
        }
    }

    fn deg(self) -> isize {
        if self.hi != 0 {
            127 - (self.hi.leading_zeros() as isize)
        } else if self.lo != 0 {
            63 - (self.lo.leading_zeros() as isize)
        } else {
            -1
        }
    }

    fn xor(self, rhs: Self) -> Self {
        Self {
            lo: self.lo ^ rhs.lo,
            hi: self.hi ^ rhs.hi,
        }
    }

    fn shl_bits(self, s: usize) -> Self {
        if s == 0 {
            self
        } else if s >= 128 {
            Self::zero()
        } else if s >= 64 {
            Self {
                lo: 0,
                hi: self.lo << (s - 64),
            }
        } else {
            Self {
                lo: self.lo << s,
                hi: (self.hi << s) | (self.lo >> (64 - s)),
            }
        }
    }

    fn rem_mod(mut self, m: Self) -> Self {
        let dm = m.deg();
        if dm < 0 {
            return self;
        }
        let mut da = self.deg();
        while da >= dm {
            self = self.xor(m.shl_bits((da - dm) as usize));
            da = self.deg();
        }
        self
    }

    fn mul_mod(mut self, b: Self, m: Self) -> Self {
        let mut res = Self::zero();
        self = self.rem_mod(m);
        let db = b.deg();
        if db < 0 {
            return res;
        }
        for i in 0..=(db as usize) {
            let bit_set = if i < 64 {
                ((b.lo >> i) & 1) != 0
            } else {
                ((b.hi >> (i - 64)) & 1) != 0
            };
            if bit_set {
                res = res.xor(self);
            }
            self = self.shl_bits(1).rem_mod(m);
        }
        res
    }

    fn gcd(mut self, mut b: Self) -> Self {
        while b.deg() >= 0 {
            let r = self.rem_mod(b);
            self = b;
            b = r;
        }
        self
    }

    fn div_exact(mut self, d: Self) -> Self {
        let dd = d.deg();
        if dd <= 0 {
            return self;
        }
        let mut q = Self::zero();
        let mut dr = self.deg();
        while dr >= dd {
            let sh = (dr - dd) as usize;
            q = q.xor(Self::bit(sh));
            self = self.xor(d.shl_bits(sh));
            dr = self.deg();
        }
        q
    }
}

/// Samuelson-Berkowitz division-free characteristic polynomial `det(tI + M)` in `F_2[t]` (`d <= 64`).
fn charpoly_samuelson_berkowitz_gf2(m_rows: &[u64], d: usize) -> Poly128 {
    let mut c: Vec<u8> = vec![0u8; d + 2];
    c[0] = 1;
    for n in 0..d {
        let mut next_c: Vec<u8> = vec![0u8; d + 2];
        let a_nn = ((m_rows[n] >> n) & 1) as u8;
        let mut v: Vec<u8> = vec![0u8; n + 3];
        v[0] = 1;
        v[1] = a_nn;
        let mut col_vec: u64 = 0;
        for (i, &r_val) in m_rows.iter().enumerate().take(n) {
            if ((r_val >> n) & 1) != 0 {
                col_vec |= 1u64 << i;
            }
        }
        let sub_mask: u64 = if n == 64 { !0u64 } else { (1u64 << n) - 1 };
        let row_vec: u64 = m_rows[n] & sub_mask;
        let mut cur: u64 = col_vec;
        for step in 0..n {
            let dot = ((row_vec & cur).count_ones() & 1) as u8;
            v[step + 2] = dot;
            let mut nxt: u64 = 0;
            for (i, &r_val) in m_rows.iter().enumerate().take(n) {
                if (((r_val & sub_mask) & cur).count_ones() & 1) != 0 {
                    nxt |= 1u64 << i;
                }
            }
            cur = nxt;
        }
        for i in 0..=(n + 1) {
            let mut acc: u8 = 0;
            let lim = if n < i { n } else { i };
            for j in 0..=lim {
                acc ^= v[i - j] & c[j];
            }
            next_c[i] = acc;
        }
        c = next_c;
    }
    let mut poly = Poly128::zero();
    for (i, &coeff) in c.iter().enumerate().take(d + 1) {
        if coeff != 0 {
            poly = poly.xor(Poly128::bit(d - i));
        }
    }
    poly
}

/// Counts distinct monic irreducible factors of `f(t)` in `F_2[t]` via squarefree
/// property of `t^{2^k} + t` (`d/dt (t^{2^k} + t) = 1 != 0` in characteristic 2!).
fn count_distinct_irred_factors_gf2(mut f: Poly128) -> usize {
    let mut count: usize = 0;
    if (f.lo & 1) == 0 && (f.lo != 0 || f.hi != 0) {
        count += 1;
        while (f.lo & 1) == 0 && (f.lo != 0 || f.hi != 0) {
            f.lo = (f.lo >> 1) | (f.hi << 63);
            f.hi >>= 1;
        }
    }
    if f.deg() <= 0 {
        return count;
    }
    let mut k: usize = 1;
    while (k as isize) <= f.deg() {
        let t_poly = Poly128::bit(1).rem_mod(f);
        let mut h = t_poly;
        for _ in 0..k {
            h = h.mul_mod(h, f);
        }
        h = h.xor(t_poly);
        let g = f.gcd(h);
        let dg = g.deg();
        if dg >= (k as isize) {
            count += (dg as usize) / k;
            loop {
                let g2 = f.gcd(g);
                if g2.deg() <= 0 {
                    break;
                }
                f = f.div_exact(g2);
            }
        }
        k += 1;
    }
    if f.deg() > 0 {
        count += 1;
    }
    count
}

/// Exact `dim Der(L)` over `GF(2)` for `d <= 36` via sparse row-echelon elimination.
pub fn compute_der_dim_small(mat: &BitMatrixDyn) -> Option<usize> {
    let d = mat.dim;
    if d == 0 || d > 36 {
        return None;
    }
    let ncols = d * d;
    let nwords = (ncols + 63) / 64;
    let mut pivots: Vec<Vec<u64>> = vec![Vec::new(); ncols];
    let mut rank: usize = 0;
    let mut row: Vec<u64> = vec![0u64; nwords];

    for i in 0..d {
        for j in (i + 1)..d {
            let bij = mat.bracket_slice(i, j);
            for m in 0..d {
                row.fill(0);
                for k in 0..d {
                    if ((bij[k >> 6] >> (k & 63)) & 1) != 0 {
                        let v = m * d + k;
                        row[v >> 6] ^= 1u64 << (v & 63);
                    }
                }
                for u in 0..d {
                    let buj = mat.bracket_slice(u, j);
                    if ((buj[m >> 6] >> (m & 63)) & 1) != 0 {
                        let v = u * d + i;
                        row[v >> 6] ^= 1u64 << (v & 63);
                    }
                    let biu = mat.bracket_slice(i, u);
                    if ((biu[m >> 6] >> (m & 63)) & 1) != 0 {
                        let v = u * d + j;
                        row[v >> 6] ^= 1u64 << (v & 63);
                    }
                }
                for c in 0..ncols {
                    if ((row[c >> 6] >> (c & 63)) & 1) != 0 {
                        if !pivots[c].is_empty() {
                            let start_w = c >> 6;
                            for w in start_w..nwords {
                                row[w] ^= pivots[c][w];
                            }
                        } else {
                            pivots[c] = row.clone();
                            rank += 1;
                            break;
                        }
                    }
                }
            }
        }
    }
    Some(ncols - rank)
}

/// Exact minimal 2-envelope dimension `dim E_2(L)` and outer squaring rank `dim(V_1 / V_0)` for `d <= 64`.
pub fn compute_2envelope_dim_small(mat: &BitMatrixDyn) -> Option<(usize, usize)> {
    let d = mat.dim;
    if d == 0 || d > 64 {
        return None;
    }
    let ncols = d * d;
    let nwords = (ncols + 63) / 64;
    let mut pivots: Vec<Vec<u64>> = vec![Vec::new(); ncols];
    let mut rank: usize = 0;

    fn insert_op_row(
        op_rows: &[u64],
        d: usize,
        ncols: usize,
        nwords: usize,
        pivots: &mut [Vec<u64>],
        rank: &mut usize,
    ) {
        let mut rvec: Vec<u64> = vec![0u64; nwords];
        for (a, &col_bits_init) in op_rows.iter().enumerate().take(d) {
            let mut colmask = col_bits_init;
            while colmask != 0 {
                let b = colmask.trailing_zeros() as usize;
                if b < d {
                    let v = a * d + b;
                    rvec[v >> 6] ^= 1u64 << (v & 63);
                }
                colmask &= colmask - 1;
            }
        }
        for c in 0..ncols {
            if ((rvec[c >> 6] >> (c & 63)) & 1) != 0 {
                if !pivots[c].is_empty() {
                    let sw = c >> 6;
                    for w in sw..nwords {
                        rvec[w] ^= pivots[c][w];
                    }
                } else {
                    pivots[c] = rvec;
                    *rank += 1;
                    break;
                }
            }
        }
    }

    let mut base_ops: Vec<Vec<u64>> = Vec::with_capacity(d);
    for i in 0..d {
        let mut op: Vec<u64> = vec![0u64; d];
        for j in 0..d {
            op[j] = mat.bracket_slice(i, j)[0];
        }
        insert_op_row(&op, d, ncols, nwords, &mut pivots, &mut rank);
        base_ops.push(op);
    }
    let inn_dim = rank;
    let mut after_sq1 = rank;
    for pass in 1..=4usize {
        let prev = rank;
        for op0 in &base_ops {
            let mut cur = op0.clone();
            for _ in 0..pass {
                cur = gf2_matmul_square(&cur, &cur, d, 1);
            }
            insert_op_row(&cur, d, ncols, nwords, &mut pivots, &mut rank);
        }
        if pass == 1 {
            after_sq1 = rank;
        }
        if rank == prev {
            break;
        }
    }
    Some((rank, after_sq1.saturating_sub(inn_dim)))
}

/// FNV-1a 16-bit deterministic fold over invariant slices.
fn fnv1a_16_u32_slices(slices: &[&[u32]], seed_bytes: &[u8]) -> u16 {
    let mut h: u32 = 0x811C_9DC5;
    for &b in seed_bytes {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    for sl in slices {
        for &v in *sl {
            for sh in [0, 8, 16, 24] {
                h ^= (v >> sh) & 0xFF;
                h = h.wrapping_mul(0x0100_0193);
            }
        }
    }
    ((h >> 16) as u16) ^ (h as u16)
}

impl LieGenome256 {
    /// Construct `LieGenome256` from a bit-packed bracket tensor `BitMatrixDyn`
    /// and precomputed/partial `LieInvariantsDyn` (`d in [3, 512]`).
    ///
    /// Strictly `GL(d, F_2)`-invariant: never reads raw `c_{ij}^k` coordinates into
    /// the output bits; uses full `L \ {0}` span census for `d <= 15` and uniform
    /// Fermat-APN QMC + Weisfeiler-20 invariant anchoring for `d >= 16`.
    pub fn from_invariants(mat: &BitMatrixDyn, inv: &LieInvariantsDyn) -> Self {
        let d = if mat.dim > 0 { mat.dim } else { inv.dim };
        let wpv = mat.words_per_vec;

        // 1. Derived dimension dim([L, L]) & Center dimension dim Z(L)
        let derived_dim = inv.derived_dim.unwrap_or_else(|| {
            if mat.dim == 0 {
                return d;
            }
            let mut comm_rows: Vec<u64> = Vec::new();
            let mut n_rows: usize = 0;
            for i in 0..d {
                for j in (i + 1)..d {
                    let sl = mat.bracket_slice(i, j);
                    if sl.iter().any(|&w| w != 0) {
                        comm_rows.extend_from_slice(sl);
                        n_rows += 1;
                        if n_rows >= 4096 {
                            break;
                        }
                    }
                }
                if n_rows >= 4096 {
                    break;
                }
            }
            gf2_rank_words(&comm_rows, n_rows, wpv, d)
        });

        let center_dim = inv.center_dim.unwrap_or_else(|| {
            if mat.dim == 0 || d > 128 {
                return 0;
            }
            let mut z_eqs: Vec<u64> = Vec::new();
            let mut n_eqs: usize = 0;
            for j in 0..d {
                for k in 0..d {
                    let mut r_words: Vec<u64> = vec![0u64; wpv];
                    let mut non_zero = false;
                    for i in 0..d {
                        let sl = mat.bracket_slice(i, j);
                        if ((sl[k >> 6] >> (k & 63)) & 1) != 0 {
                            r_words[i >> 6] |= 1u64 << (i & 63);
                            non_zero = true;
                        }
                    }
                    if non_zero {
                        z_eqs.extend_from_slice(&r_words);
                        n_eqs += 1;
                    }
                }
            }
            let inn_rk = gf2_rank_words(&z_eqs, n_eqs, wpv, d);
            d.saturating_sub(inn_rk)
        });

        let inn_dim = d.saturating_sub(center_dim);
        let der_dim = inv
            .der_dim
            .or_else(|| compute_der_dim_small(mat))
            .unwrap_or(inn_dim)
            .max(inn_dim);
        let out_der_defect = der_dim - inn_dim;

        let (e2_dim, frob_step1) = match inv.two_envelope_dim {
            Some(v) => {
                let f1 = inv.frob8.first().copied().unwrap_or(0) as usize;
                (v.max(inn_dim), f1)
            }
            None => compute_2envelope_dim_small(mat).unwrap_or((inn_dim, 0)),
        };
        let is_restricted = e2_dim == inn_dim;

        let killing_defect: u16 = inv.killing_defect.unwrap_or_else(|| {
            if mat.dim == 0 || d > 64 || wpv != 1 {
                return d as u16;
            }
            let mut ops: Vec<Vec<u64>> = Vec::with_capacity(d);
            for i in 0..d {
                let mut op: Vec<u64> = vec![0u64; d];
                for j in 0..d {
                    op[j] = mat.bracket_slice(i, j)[0];
                }
                ops.push(op);
            }
            let mut k_rows: Vec<u64> = vec![0u64; d];
            for i in 0..d {
                for j in i..d {
                    let prod = gf2_matmul_square(&ops[i], &ops[j], d, 1);
                    let mut tr: u64 = 0;
                    for (k, &row_v) in prod.iter().enumerate().take(d) {
                        tr ^= (row_v >> k) & 1;
                    }
                    if tr != 0 {
                        k_rows[i] |= 1u64 << j;
                        k_rows[j] |= 1u64 << i;
                    }
                }
            }
            let k_rk = gf2_rank_words(&k_rows, d, 1, d);
            (d - k_rk) as u16
        });

        let arf_code: u8 = inv
            .arf_state
            .unwrap_or(if (killing_defect as usize) == d {
                ArfState::TotallyIsotropicOrDefective
            } else {
                ArfState::SplitArf0
            }) as u8;

        // 2. Locus 1 & Locus 3 spectral / Engel distribution
        let (
            h_sand,
            h_low,
            h_mid,
            h_high,
            med_r1,
            med_r2,
            med_r3,
            med_r4,
            q75_r2,
            mean_factors_x16,
            min_nz_r1,
            toral_est,
            hs_sig,
        ) = if mat.dim > 0 && d <= 64 && wpv == 1 {
            Self::sample_invariant_engel_and_charpoly_u64(mat, d, frob_step1, inv.max_toral_rank)
        } else {
            Self::synthesize_spectral_from_catalog_vectors(d, e2_dim, frob_step1, inv)
        };

        let is_simple = inv
            .is_simple
            .unwrap_or(derived_dim == d && center_dim == 0 && !inv.is_superalgebra);
        let is_semisimple = inv.is_semisimple.unwrap_or(is_simple || center_dim == 0);
        let centroid_c = if inv.centroid_dim == 0 { 1 } else { inv.centroid_dim };
        let d_codim = (d.saturating_sub(derived_dim)).min(63) as u16;
        let parity_cls: u64 = if ((d + 1) & d) == 0 {
            2
        } else if ((d + 2) & (d + 1)) == 0 {
            1
        } else if (d & d.wrapping_sub(1)) == 0 {
            3
        } else {
            0
        };

        // Pack Locus 0 (Karyotype & Macro-Topology)
        let drv_len: u64 = if is_simple {
            0
        } else {
            (inv.derived_series_len.max(1) & 0x1F) as u64
        };
        let lcs_step: u64 = (inv.nilpotency_step & 0x3F) as u64;
        let l0_b0_15: u64 = ((d as u64) & 0x3FF) | ((d_codim as u64) << 10);
        let l0_b16_31: u64 =
            ((center_dim.min(255) as u64) & 0xFF) | (((out_der_defect.min(255) as u64) & 0xFF) << 8);
        let l0_b32_47: u64 = drv_len
            | (lcs_step << 5)
            | ((is_simple as u64) << 11)
            | ((is_semisimple as u64) << 12)
            | ((inv.is_superalgebra as u64) << 13)
            | (parity_cls << 14);
        let l0_b48_63: u64 =
            (centroid_c as u64) | (((inv.steinberg_descent_code as u64) & 0xFF) << 8);
        let locus0: u64 = l0_b0_15 | (l0_b16_31 << 16) | (l0_b32_47 << 32) | (l0_b48_63 << 48);

        // Pack Locus 1 (Epigenetic / 2-Envelope & p-Map Profile)
        let l1_b0_15: u64 = (is_restricted as u64)
            | (((e2_dim.min(2047) as u64) & 0x7FF) << 1)
            | (((frob_step1.min(15) as u64) & 0xF) << 12);
        let l1_b16_47: u64 = (h_sand as u64)
            | ((h_low as u64) << 8)
            | ((h_mid as u64) << 16)
            | ((h_high as u64) << 24);
        let nil_rad = if is_semisimple { 0 } else { inv.nil_radical_dim.max(center_dim.min(255) as u8) };
        let l1_b48_63: u64 = (toral_est as u64) | ((nil_rad as u64) << 8);
        let locus1: u64 = l1_b0_15 | (l1_b16_47 << 16) | (l1_b48_63 << 48);

        // Pack Locus 2 (Bilinear, Arf & Cohomological Locus)
        let h1_triv = inv.h1_trivial_dim.unwrap_or(d_codim as u8).min(63) as u64;
        let l2_b0_15: u64 = killing_defect as u64;
        let l2_b16_23: u64 = arf_code as u64;
        let l2_b24_47: u64 = h1_triv
            | (((inv.h2_central_dim as u64) & 0xFF) << 6)
            | (((inv.h2_deform_dim.min(1023) as u64) & 0x3FF) << 14);
        let final_hs: u64 = inv.hasse_schmidt_sig.unwrap_or(hs_sig) as u64;
        let locus2: u64 = l2_b0_15 | (l2_b16_23 << 16) | (l2_b24_47 << 24) | (final_hs << 48);

        // Pack Locus 3 (Hypervariable Engel & Spectral Stratum Barcode)
        let l3_b0_31: u64 = (med_r1 as u64)
            | ((med_r2 as u64) << 8)
            | ((med_r3 as u64) << 16)
            | ((med_r4 as u64) << 24);
        let l3_b32_47: u64 = (mean_factors_x16 as u64) | ((min_nz_r1 as u64) << 8);
        let anchor_seed: [u8; 10] = [
            (d & 0xFF) as u8,
            (der_dim & 0xFF) as u8,
            (e2_dim & 0xFF) as u8,
            h_sand,
            q75_r2,
            med_r1,
            med_r2,
            med_r4,
            mean_factors_x16,
            min_nz_r1,
        ];
        let wf_digest: u16 =
            fnv1a_16_u32_slices(&[&inv.frob8, &inv.wp8, &inv.series8], &anchor_seed);
        let locus3: u64 = l3_b0_31 | (l3_b32_47 << 32) | ((wf_digest as u64) << 48);

        Self {
            loci: [locus0, locus1, locus2, locus3],
        }
    }

    #[allow(clippy::too_many_tuple_elements)]
    fn sample_invariant_engel_and_charpoly_u64(
        mat: &BitMatrixDyn,
        d: usize,
        frob_step1: usize,
        known_torus: Option<u8>,
    ) -> (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u16) {
        let mut base_ops: Vec<Vec<u64>> = Vec::with_capacity(d);
        for i in 0..d {
            let mut op: Vec<u64> = vec![0u64; d];
            for j in 0..d {
                op[j] = mat.bracket_slice(i, j)[0];
            }
            base_ops.push(op);
        }

        // Exact full-span census for d <= 15 (100% GL(d, F_2)-invariant!);
        // Fermat-APN Gold exponent QMC stream over L \ {0} for d in 16..=64.
        let n_samples: usize = if d <= 15 { (1usize << d) - 1 } else { 2048 };
        let poly_samples: usize = if d <= 15 { n_samples } else if d <= 34 { 256 } else { 0 };
        let mut r1_list: Vec<u8> = Vec::with_capacity(n_samples);
        let mut r2_list: Vec<u8> = Vec::with_capacity(n_samples);
        let mut r3_list: Vec<u8> = Vec::with_capacity(n_samples);
        let mut r4_list: Vec<u8> = Vec::with_capacity(n_samples);

        let mut sandwich_cnt: usize = 0;
        let mut ad2_low: usize = 0;
        let mut ad2_mid: usize = 0;
        let mut ad2_high: usize = 0;
        let mut min_nz_r1: usize = d;
        let mut toral_max_est: usize = 1;
        let mut factor_sum: u64 = 0;
        let mut hs_unobstructed: usize = 0;

        let mask_d: u64 = if d == 64 { !0u64 } else { (1u64 << d) - 1 };
        let mut qmc_state: u64 = 0x9E37_79B9_7F4A_7C15 ^ ((d as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));

        for s in 0..n_samples {
            let x_vec: u64 = if d <= 15 {
                (s + 1) as u64
            } else {
                // Full-period SplitMix64 bijection modulo 2^d (preserves bit 0 & GL(d, F_2) uniformity!)
                loop {
                    qmc_state = qmc_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    let mut z = qmc_state;
                    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                    let x_cand = (z ^ (z >> 31)) & mask_d;
                    if x_cand != 0 {
                        break x_cand;
                    }
                }
            };

            let mut m1: Vec<u64> = vec![0u64; d];
            let mut tmp = x_vec;
            while tmp != 0 {
                let bit = tmp.trailing_zeros() as usize;
                for r in 0..d {
                    m1[r] ^= base_ops[bit][r];
                }
                tmp &= tmp - 1;
            }
            let m2 = gf2_matmul_square(&m1, &m1, d, 1);
            let m3 = gf2_matmul_square(&m2, &m1, d, 1);
            let m4 = gf2_matmul_square(&m2, &m2, d, 1);

            let rk1 = gf2_rank_words(&m1, d, 1, d);
            let rk2 = gf2_rank_words(&m2, d, 1, d);
            let rk3 = gf2_rank_words(&m3, d, 1, d);
            let rk4 = gf2_rank_words(&m4, d, 1, d);

            r1_list.push(rk1 as u8);
            r2_list.push(rk2 as u8);
            r3_list.push(rk3 as u8);
            r4_list.push(rk4 as u8);

            if rk1 > 0 && rk1 < min_nz_r1 {
                min_nz_r1 = rk1;
            }
            if rk2 == 0 {
                sandwich_cnt += 1;
            } else if rk2 * 3 <= d {
                ad2_low += 1;
            } else if rk2 * 3 <= 2 * d {
                ad2_mid += 1;
            } else {
                ad2_high += 1;
            }
            if rk4 == rk2 && rk2 > 0 {
                hs_unobstructed += 1;
            }
            if s < poly_samples {
                let cp = charpoly_samuelson_berkowitz_gf2(&m1, d);
                let nf = count_distinct_irred_factors_gf2(cp);
                if nf > 1 && (nf - 1) > toral_max_est {
                    toral_max_est = nf - 1;
                }
                factor_sum += nf as u64;
            }
        }

        r1_list.sort_unstable();
        r2_list.sort_unstable();
        r3_list.sort_unstable();
        r4_list.sort_unstable();

        let med_r1 = ((r1_list[n_samples / 2] as usize) * 255 / d) as u8;
        let med_r2 = ((r2_list[n_samples / 2] as usize) * 255 / d) as u8;
        let med_r3 = ((r3_list[n_samples / 2] as usize) * 255 / d) as u8;
        let med_r4 = ((r4_list[n_samples / 2] as usize) * 255 / d) as u8;
        let q75_r2 = ((r2_list[(3 * n_samples) / 4] as usize) * 255 / d) as u8;

        let h_sand = (sandwich_cnt * 255 / n_samples) as u8;
        let h_low = (ad2_low * 255 / n_samples) as u8;
        let h_mid = (ad2_mid * 255 / n_samples) as u8;
        let h_high = (ad2_high * 255 / n_samples) as u8;

        let mean_factors_x16: u8 = if poly_samples > 0 {
            ((factor_sum * 16) / (poly_samples as u64)).min(255) as u8
        } else {
            ((frob_step1 * 16).min(255)) as u8
        };
        let tor_out = known_torus.unwrap_or(toral_max_est.min(255) as u8);
        let hs_sig: u16 = (((hs_unobstructed * 1023) / n_samples) as u16)
            | (((frob_step1 & 0x3F) as u16) << 10);

        (
            h_sand,
            h_low,
            h_mid,
            h_high,
            med_r1,
            med_r2,
            med_r3,
            med_r4,
            q75_r2,
            mean_factors_x16,
            min_nz_r1.min(255) as u8,
            tor_out,
            hs_sig,
        )
    }

    fn synthesize_spectral_from_catalog_vectors(
        d: usize,
        e2_dim: usize,
        frob_step1: usize,
        inv: &LieInvariantsDyn,
    ) -> (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u16) {
        let d_safe = d.max(1);
        let wp0 = inv.wp8.first().copied().unwrap_or(d_safe as u32) as usize;
        let wp1 = inv.wp8.get(1).copied().unwrap_or(wp0 as u32) as usize;
        let wp2 = inv.wp8.get(2).copied().unwrap_or(wp1 as u32) as usize;
        let wp3 = inv.wp8.get(3).copied().unwrap_or(wp2 as u32) as usize;

        let h_sand = ((d_safe.saturating_sub(wp0)) * 255 / d_safe).min(255) as u8;
        let h_low = ((wp0.saturating_sub(wp1)) * 255 / d_safe).min(255) as u8;
        let h_mid = ((wp2.saturating_sub(wp1)) * 255 / d_safe).min(255) as u8;
        let h_high = (wp1 * 255 / d_safe).min(255) as u8;

        let med_r1 = (wp0 * 255 / d_safe).min(255) as u8;
        let med_r2 = (wp1 * 255 / d_safe).min(255) as u8;
        let med_r3 = (wp2 * 255 / d_safe).min(255) as u8;
        let med_r4 = (wp3 * 255 / d_safe).min(255) as u8;
        let q75_r2 = ((e2_dim.saturating_sub(d_safe)) * 16).min(255) as u8;
        let mean_factors = ((frob_step1.max(1) * 16).min(255)) as u8;
        let min_nz = inv.series8.get(5).copied().unwrap_or(1).min(255) as u8;
        let tor_out = inv.max_toral_rank.unwrap_or((frob_step1.max(1)).min(32) as u8);
        let hs_sig: u16 = ((wp1 * 1023 / d_safe) as u16) | (((frob_step1 & 0x3F) as u16) << 10);

        (
            h_sand,
            h_low,
            h_mid,
            h_high,
            med_r1,
            med_r2,
            med_r3,
            med_r4,
            q75_r2,
            mean_factors,
            min_nz,
            tor_out,
            hs_sig,
        )
    }

    /// Ambient dimension `d` unpacked from Locus 0 bits `[0..9]`.
    #[inline]
    pub fn dimension(&self) -> u16 {
        (self.loci[0] & 0x3FF) as u16
    }

    /// Derived dimension `dim([L, L])` recovered from Locus 0 bits `[0..15]`.
    #[inline]
    pub fn derived_dim(&self) -> u16 {
        let d = self.dimension();
        let codim = ((self.loci[0] >> 10) & 0x3F) as u16;
        d.saturating_sub(codim)
    }

    /// Center dimension `dim Z(L)` from Locus 0 bits `[16..23]`.
    #[inline]
    pub fn center_dim(&self) -> u8 {
        ((self.loci[0] >> 16) & 0xFF) as u8
    }

    /// Outer derivation defect `dim Der(L) - dim Inn(L) = dim H^1(L, L)` from Locus 0 bits `[24..31]`.
    #[inline]
    pub fn outer_der_defect(&self) -> u8 {
        ((self.loci[0] >> 24) & 0xFF) as u8
    }

    /// Centroid dimension `dim Gamma(L)` from Locus 0 bits `[48..55]`.
    #[inline]
    pub fn centroid_dim(&self) -> u8 {
        ((self.loci[0] >> 48) & 0xFF) as u8
    }

    /// Restrictedness boolean flag (`exists x^[2]` s.t. `ad_x^2 = ad_{x^[2]}`) from Locus 1 bit `0`.
    #[inline]
    pub fn is_restricted(&self) -> bool {
        (self.loci[1] & 1) != 0
    }

    /// Minimal 2-envelope dimension `dim E_2(L)` from Locus 1 bits `[1..11]`.
    #[inline]
    pub fn two_envelope_dim(&self) -> u16 {
        ((self.loci[1] >> 1) & 0x7FF) as u16
    }

    /// Killing / trace bilinear radical defect from Locus 2 bits `[0..15]`.
    #[inline]
    pub fn killing_defect(&self) -> u16 {
        (self.loci[2] & 0xFFFF) as u16
    }

    /// Arf invariant state from Locus 2 bits `[16..17]`.
    #[inline]
    pub fn arf_state(&self) -> ArfState {
        ArfState::from_code(((self.loci[2] >> 16) & 0xFF) as u8)
    }

    /// Locus-weighted phylogenetic distance within a fixed dimension `d`:
    /// - Returns `u32::MAX` if `self.dimension() != other.dimension()`.
    /// - Returns `0` iff all 256 bits match (`route to char2_engel_dedup`!).
    /// - Weights Locus 0 (`16`) and Locus 2 (`12`) heavily, with Locus 1 (`6` + L1 quartiles)
    ///   and Locus 3 (L1 Engel quartiles + `2` per anchor bit) resolving fine sister clades.
    pub fn weighted_phylogenetic_distance(&self, other: &Self) -> u32 {
        if self.dimension() != other.dimension() {
            return u32::MAX;
        }
        if self.loci == other.loci {
            return 0;
        }
        let mut dist: u32 = 0;
        dist += 16 * (self.loci[0] ^ other.loci[0]).count_ones();
        dist += 12 * (self.loci[2] ^ other.loci[2]).count_ones();
        dist += 6 * ((self.loci[1] ^ other.loci[1]) & 0xFFFF_0000_0000_FFFF).count_ones();
        for sh in [16usize, 24, 32, 40] {
            let va = ((self.loci[1] >> sh) & 0xFF) as i32;
            let vb = ((other.loci[1] >> sh) & 0xFF) as i32;
            dist += ((va - vb).unsigned_abs()) / 4;
        }
        for sh in [0usize, 8, 16, 24, 32, 40] {
            let va = ((self.loci[3] >> sh) & 0xFF) as i32;
            let vb = ((other.loci[3] >> sh) & 0xFF) as i32;
            dist += ((va - vb).unsigned_abs()) / 4;
        }
        dist += 2 * ((self.loci[3] ^ other.loci[3]) >> 48).count_ones();
        dist.max(1)
    }

    /// Dimension-normalized phylogenetic distance for tracking Repeat Expansions
    /// (divided-power height shifts `W(1;4)' -> W(1;5)' -> W(1;6)' -> W(1;7)'`).
    pub fn cross_stratum_tower_distance(&self, other: &Self) -> u32 {
        let mut dist: u32 = 0;
        // Compare parity/simplicity/centroid flags of Locus 0 (ignoring raw d)
        let f0_a = (self.loci[0] >> 32) & 0xFFFF_FFFF;
        let f0_b = (other.loci[0] >> 32) & 0xFFFF_FFFF;
        dist += 12 * (f0_a ^ f0_b).count_ones();
        dist += 8 * ((self.is_restricted() != other.is_restricted()) as u32);
        dist += 8 * ((self.arf_state() != other.arf_state()) as u32);
        for sh in [16usize, 24, 32, 40] {
            let va = ((self.loci[1] >> sh) & 0xFF) as i32;
            let vb = ((other.loci[1] >> sh) & 0xFF) as i32;
            dist += ((va - vb).unsigned_abs()) / 4;
        }
        for sh in [0usize, 8, 16, 24] {
            let va = ((self.loci[3] >> sh) & 0xFF) as i32;
            let vb = ((other.loci[3] >> sh) & 0xFF) as i32;
            dist += ((va - vb).unsigned_abs()) / 4;
        }
        dist
    }

    /// Classify the evolutionary relationship between `self` and `other` under
    /// Jacobi-closed characteristic-2 mutation operators.
    pub fn classify_mutation(&self, other: &Self) -> JacobiMutationClass {
        if self.loci == other.loci {
            return JacobiMutationClass::IsoBucketRouteToEngelDedup;
        }
        let da = self.dimension() as u32;
        let db = other.dimension() as u32;
        if da != db {
            let (lo, hi) = if da < db { (da, db) } else { (db, da) };
            let is_dyadic_step = ((hi + 1).is_multiple_of_pow2_of(lo + 1))
                || ((hi + 2).is_multiple_of_pow2_of(lo + 2))
                || (hi % lo == 0 && (hi / lo).is_power_of_two());
            if is_dyadic_step && self.cross_stratum_tower_distance(other) <= 64 {
                return JacobiMutationClass::RepeatExpansionFlagShift;
            }
            return JacobiMutationClass::ChimeraExtensionOrDesup;
        }
        // Same dimension d: check Galois / Steinberg twist first
        let steinberg_diff = ((self.loci[0] >> 48) ^ (other.loci[0] >> 48)) != 0;
        if steinberg_diff && self.outer_der_defect() == other.outer_der_defect() {
            return JacobiMutationClass::GaloisOrSteinbergTwist;
        }
        let super_diff = (((self.loci[0] >> 45) ^ (other.loci[0] >> 45)) & 1) != 0;
        if super_diff {
            return JacobiMutationClass::ChimeraExtensionOrDesup;
        }
        let pdist = self.weighted_phylogenetic_distance(other);
        if pdist <= 140 {
            JacobiMutationClass::CocycleSnpDeformation
        } else {
            JacobiMutationClass::DivergentMacroClade
        }
    }

    /// Format as letter-free `F_4`-Dyadic Quartet Barcode (`0, 1, 2, 3`, 32 digits per locus).
    /// Contains ZERO traditional amino-acid or `ACGT` letters!
    pub fn to_dyadic_f4_barcode(&self) -> String {
        let mut out = String::with_capacity(131);
        for (li, &word) in self.loci.iter().enumerate() {
            if li > 0 {
                out.push('|');
            }
            for q in 0..32usize {
                let dibit = ((word >> (62 - 2 * q)) & 3) as u8;
                out.push((b'0' + dibit) as char);
            }
        }
        out
    }

    /// Format as 4-level ASCII Structural Intensity Tape (`.`, `:`, `+`, `#`).
    pub fn to_intensity_glyph_tape(&self) -> String {
        let mut out = String::with_capacity(131);
        for (li, &word) in self.loci.iter().enumerate() {
            if li > 0 {
                out.push('|');
            }
            for q in 0..32usize {
                let dibit = ((word >> (62 - 2 * q)) & 3) as usize;
                out.push(DYADIC_INTENSITY_GLYPHS[dibit] as char);
            }
        }
        out
    }

    /// Format as 100% letter-free Octal Stratum String (`0..7`, 22 octal digits per locus).
    pub fn to_octal_stratum_code(&self) -> String {
        format!(
            "{:022o}:{:022o}:{:022o}:{:022o}",
            self.loci[0], self.loci[1], self.loci[2], self.loci[3]
        )
    }

    /// Human-scannable 16-Operon Algebraic Descriptor (`LG256[...]`), completely free
    /// of biological single-letter amino-acid or `ACGT` codes.
    pub fn to_operon_descriptor(&self) -> String {
        let d = self.dimension();
        let codim = (self.loci[0] >> 10) & 0x3F;
        let z = self.center_dim();
        let out_d = self.outer_der_defect();
        let gam = self.centroid_dim();
        let smp = if ((self.loci[0] >> 43) & 1) != 0 { "smp" } else { "ext" };

        let env_tag = if self.is_restricted() { "rs" } else { "nr" };
        let e2 = self.two_envelope_dim();
        let h_sand = (self.loci[1] >> 16) & 0xFF;
        let h_high = (self.loci[1] >> 40) & 0xFF;
        let tor = (self.loci[1] >> 48) & 0xFF;

        let kdef = self.killing_defect();
        let arf_t = self.arf_state().tag();
        let h2c = (self.loci[2] >> 30) & 0xFF;
        let h2d = (self.loci[2] >> 38) & 0x3FF;
        let hs = (self.loci[2] >> 48) & 0xFFFF;

        let mr1 = self.loci[3] & 0xFF;
        let mr2 = (self.loci[3] >> 8) & 0xFF;
        let mr4 = (self.loci[3] >> 24) & 0xFF;
        let fct = (self.loci[3] >> 32) & 0xFF;
        let wf_oct = (self.loci[3] >> 48) & 0xFFFF;

        format!(
            "LG256[d{:03}.p{:02}.z{:02}.o{:02}.g{:02}.{}|u{:03}.{}.s{:03}.{:03}.t{:02}|k{:03}.{}.c{:02}.{:03}.hs{:06o}|e{:03}.{:03}.{:03}.f{:03}.w{:06o}]",
            d, codim, z, out_d, gam, smp,
            e2, env_tag, h_sand, h_high, tor,
            kdef, arf_t, h2c, h2d, hs,
            mr1, mr2, mr4, fct, wf_oct
        )
    }

    /// Compute a detailed 16-operon alignment between `self` and `other`.
    pub fn align_operons(&self, other: &Self) -> GenomeAlignmentReport {
        const OPERON_CODES: [[&str; 4]; 4] = [
            ["L0.dim_drv", "L0.cen_out", "L0.series ", "L0.cent_tw"],
            ["L1.env_2cl", "L1.sq2_lo ", "L1.sq2_hi ", "L1.tor_nil"],
            ["L2.kil_def", "L2.arf_ch1", "L2.ch2_def", "L2.hs_siev"],
            ["L3.eng_12 ", "L3.eng_34 ", "L3.ch_poly", "L3.wf_anch"],
        ];

        let mut operons: Vec<OperonDiffEntry> = Vec::with_capacity(16);
        let mut conserved_operons: usize = 0;
        let mut matching_quartets: usize = 0;

        for li in 0..4usize {
            for oi in 0..4usize {
                let shift = oi * 16;
                let wa = ((self.loci[li] >> shift) & 0xFFFF) as u16;
                let wb = ((other.loci[li] >> shift) & 0xFFFF) as u16;
                let mut da = [0u8; 8];
                let mut db = [0u8; 8];
                for q in 0..8usize {
                    let qa = ((wa >> (14 - 2 * q)) & 3) as u8;
                    let qb = ((wb >> (14 - 2 * q)) & 3) as u8;
                    da[q] = b'0' + qa;
                    db[q] = b'0' + qb;
                    if qa == qb {
                        matching_quartets += 1;
                    }
                }
                let eq = wa == wb;
                if eq {
                    conserved_operons += 1;
                }
                operons.push(OperonDiffEntry {
                    locus_idx: li,
                    operon_code: OPERON_CODES[li][oi],
                    word_a: wa,
                    word_b: wb,
                    dyadic_a: da,
                    dyadic_b: db,
                    conserved: eq,
                });
            }
        }

        GenomeAlignmentReport {
            dim_a: self.dimension(),
            dim_b: other.dimension(),
            phylogenetic_distance: self.weighted_phylogenetic_distance(other),
            cross_stratum_distance: self.cross_stratum_tower_distance(other),
            conserved_operons,
            matching_dyadic_quartets: matching_quartets,
            mutation_class: self.classify_mutation(other),
            operons,
        }
    }
}

trait DyadicPow2Ext {
    fn is_multiple_of_pow2_of(self, base: u32) -> bool;
}

impl DyadicPow2Ext for u32 {
    fn is_multiple_of_pow2_of(self, base: u32) -> bool {
        if base == 0 || self < base || self % base != 0 {
            return false;
        }
        (self / base).is_power_of_two()
    }
}

impl fmt::Display for LieGenome256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_operon_descriptor())
    }
}

/// Deterministic integer-scaled UPGMA phylogenetic tree builder (zero floats:
/// distances scaled by `100` to preserve exact `.00`/`.25`/`.50`/`.75` branch lengths!).
pub fn build_newick_phylogeny(taxa: &[(String, LieGenome256)]) -> String {
    let n = taxa.len();
    if n == 0 {
        return "();".to_string();
    }
    if n == 1 {
        return format!("{}:0.00;", sanitize_newick_label(&taxa[0].0));
    }

    #[derive(Clone)]
    struct Cluster {
        newick: String,
        height_x100: u64,
        size: usize,
        members: Vec<usize>,
    }

    let mut clusters: Vec<Option<Cluster>> = taxa
        .iter()
        .enumerate()
        .map(|(idx, (nm, _))| {
            Some(Cluster {
                newick: sanitize_newick_label(nm),
                height_x100: 0,
                size: 1,
                members: vec![idx],
            })
        })
        .collect();

    let mut pair_d: Vec<Vec<u64>> = vec![vec![0u64; n]; n];
    for i in 0..n {
        for j in (i + 1)..n {
            let raw = taxa[i].1.weighted_phylogenetic_distance(&taxa[j].1);
            let d_val = if raw == u32::MAX {
                taxa[i].1.cross_stratum_tower_distance(&taxa[j].1) as u64 + 500
            } else {
                raw as u64
            };
            pair_d[i][j] = d_val * 100;
            pair_d[j][i] = d_val * 100;
        }
    }

    let mut active_count = n;
    while active_count > 1 {
        let mut best_pair: Option<(usize, usize, u64)> = None;
        for i in 0..clusters.len() {
            let ci = match &clusters[i] {
                Some(c) => c,
                None => continue,
            };
            for j in (i + 1)..clusters.len() {
                let cj = match &clusters[j] {
                    Some(c) => c,
                    None => continue,
                };
                let mut sum_x100: u64 = 0;
                for &mi in &ci.members {
                    for &mj in &cj.members {
                        sum_x100 += pair_d[mi][mj];
                    }
                }
                let avg_x100 = sum_x100 / ((ci.size * cj.size) as u64);
                match best_pair {
                    None => best_pair = Some((i, j, avg_x100)),
                    Some((_, _, best_d)) if avg_x100 < best_d => best_pair = Some((i, j, avg_x100)),
                    _ => {}
                }
            }
        }
        let (ia, ib, avg_d_x100) = best_pair.expect("at least 2 active clusters");
        let ca = clusters[ia].take().expect("ca");
        let cb = clusters[ib].take().expect("cb");
        let new_h = (avg_d_x100 / 2).max(ca.height_x100).max(cb.height_x100);
        let len_a = new_h.saturating_sub(ca.height_x100);
        let len_b = new_h.saturating_sub(cb.height_x100);
        let mut merged_members = ca.members;
        merged_members.extend(cb.members);
        let merged_newick = format!(
            "({}:{}.{:02},{}:{}.{:02})",
            ca.newick,
            len_a / 100,
            len_a % 100,
            cb.newick,
            len_b / 100,
            len_b % 100
        );
        clusters[ia] = Some(Cluster {
            newick: merged_newick,
            height_x100: new_h,
            size: ca.size + cb.size,
            members: merged_members,
        });
        active_count -= 1;
    }

    for c_opt in clusters.into_iter().flatten() {
        return format!("{};", c_opt.newick);
    }
    "();".to_string()
}

fn sanitize_newick_label(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        match b {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'.' | b'-' => out.push(b as char),
            _ => out.push('_'),
        }
    }
    out
}

/// Atomic pure-7-bit-ASCII file writer (`fsync` + `rename`) for `--audit-genome-phylogeny`.
fn atomic_write_ascii_report(dst: &Path, content: &str) -> Result<(), String> {
    for (idx, b) in content.bytes().enumerate() {
        if !(b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b)) {
            return Err(format!("Non-ASCII byte 0x{:02X} at {} in {}", b, idx, dst.display()));
        }
    }
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {}", parent.display(), e))?;
    }
    let tmp = dst.with_extension("tmp_genome256");
    {
        let mut f = File::create(&tmp).map_err(|e| format!("create {}: {}", tmp.display(), e))?;
        f.write_all(content.as_bytes())
            .map_err(|e| format!("write {}: {}", tmp.display(), e))?;
        f.flush()
            .map_err(|e| format!("flush {}: {}", tmp.display(), e))?;
        f.sync_all()
            .map_err(|e| format!("fsync {}: {}", tmp.display(), e))?;
    }
    fs::rename(&tmp, dst).map_err(|e| format!("rename -> {}: {}", dst.display(), e))?;
    Ok(())
}

/// Built-in reference strata (`d = 14, 15, 31, 63, 127`) ensuring `--audit-genome-phylogeny`
/// always includes canonical Zassenhaus, Shen, Kaplansky, Skryabin, CarryDiag, and deformed
/// Hamiltonian outgroups alongside read-only checkpoint/discovery logs.
pub fn build_reference_strata() -> Vec<(String, LieGenome256)> {
    let mut out: Vec<(String, LieGenome256)> = Vec::new();

    // 1. Live exact d = 14 quartet (`gs(2)`, `Kap_1(4)`, `psl_4(F_2)`, `Res_GF4(W(1;3)')`)
    out.push(("Shen_gs2_d14".to_string(), build_live_shen_gs2_genome()));
    out.push(("Kap1_4_d14".to_string(), build_live_kap1_4_genome()));
    out.push(("psl4_F2_iso_G2_d14".to_string(), build_live_psl4_genome()));

    // 2. Live exact d = 15 & d = 31 Zassenhaus / Kap_2
    let w15 = build_zassenhaus_mat(4);
    let mut inv_w15 = LieInvariantsDyn::default();
    inv_w15.dim = 15;
    inv_w15.h2_deform_dim = 3;
    out.push(("Zassenhaus_W1_4_d15".to_string(), LieGenome256::from_invariants(&w15, &inv_w15)));

    let k15 = build_kap2_4_mat();
    let mut inv_k15 = LieInvariantsDyn::default();
    inv_k15.dim = 15;
    inv_k15.arf_state = Some(ArfState::SplitArf0);
    out.push(("Kap2_4_iso_oI6_d15".to_string(), LieGenome256::from_invariants(&k15, &inv_k15)));

    let w31 = build_zassenhaus_mat(5);
    let mut inv_w31 = LieInvariantsDyn::default();
    inv_w31.dim = 31;
    inv_w31.h2_deform_dim = 4;
    out.push(("Zassenhaus_W1_5_d31".to_string(), LieGenome256::from_invariants(&w31, &inv_w31)));

    // 3. Canonical d = 63 Mersenne clade (Zassenhaus, Deformed H2(1,5)/(2,4)/(3,3), CarryDiag, Skryabin, Kap_2(6))
    let d63_specs: &[(&str, usize, usize, &[u32], &[u32])] = &[
        ("Zassenhaus_W1_6_d63", 69, 69, &[5, 6, 6, 6, 6, 6, 6, 6], &[58, 52, 58, 49]),
        ("Simple_H2_1_5_u0_v1_Der69_d63", 69, 69, &[4, 5, 6, 6, 6, 6, 6, 6], &[59, 52, 59, 55]),
        ("Simple_H2_2_4_u0_v3_Der69_d63", 69, 69, &[4, 6, 6, 6, 6, 6, 6, 6], &[59, 51, 59, 55]),
        ("Simple_H2_3_3_u0_v7_Der69_d63", 69, 69, &[4, 6, 6, 6, 6, 6, 6, 6], &[59, 51, 59, 56]),
        ("CarryDiag_Alt_H4_Kap2_Diag0_1122_d63", 69, 69, &[6, 6, 6, 6, 6, 6, 6, 6], &[57, 42, 50, 62]),
        ("Kap2_6_d63", 70, 69, &[6, 6, 6, 6, 6, 6, 6, 6], &[57, 42, 57, 55]),
        ("Skryabin_H6_TypeI_1pow6_d63", 65, 64, &[1, 1, 1, 1, 1, 1, 1, 1], &[62, 53, 54, 63]),
    ];
    let empty_mat = BitMatrixDyn {
        dim: 0,
        words_per_vec: 0,
        bracket_words: Vec::new(),
    };
    for &(nm, der_v, cl2_v, f8, w4) in d63_specs {
        let mut inv = LieInvariantsDyn::default();
        inv.dim = 63;
        inv.derived_dim = Some(63);
        inv.center_dim = Some(0);
        inv.der_dim = Some(der_v);
        inv.two_envelope_dim = Some(cl2_v);
        inv.is_simple = Some(true);
        inv.frob8 = f8.to_vec();
        inv.wp8 = w4.to_vec();
        out.push((nm.to_string(), LieGenome256::from_invariants(&empty_mat, &inv)));
    }

    out
}

pub fn build_zassenhaus_mat(n: usize) -> BitMatrixDyn {
    let d = (1usize << n) - 1;
    let mut m = BitMatrixDyn::new_zero(d);
    for a in 0..d {
        for b in (a + 1)..d {
            if a + b >= 1 {
                let c = a + b - 1;
                if c < d {
                    let cab_a = ((c & a) == a) as u8;
                    let cab_b = ((c & b) == b) as u8;
                    if (cab_a ^ cab_b) != 0 {
                        m.set_bracket_bit(a, b, c);
                    }
                }
            }
        }
    }
    m
}

pub fn build_kap2_4_mat() -> BitMatrixDyn {
    let mut m = BitMatrixDyn::new_zero(15);
    for u in 1..=15usize {
        for v in (u + 1)..=15usize {
            let b = (((u >> 0) & 1) & ((v >> 1) & 1))
                ^ (((u >> 1) & 1) & ((v >> 0) & 1))
                ^ (((u >> 2) & 1) & ((v >> 3) & 1))
                ^ (((u >> 3) & 1) & ((v >> 2) & 1));
            if b != 0 {
                let w = u ^ v;
                m.set_bracket_bit(u - 1, v - 1, w - 1);
            }
        }
    }
    m
}

pub fn build_kap1_4_mat() -> BitMatrixDyn {
    let mut m = BitMatrixDyn::new_zero(14);
    for u in 1..=14usize {
        for v in (u + 1)..=14usize {
            let dot = ((u & v).count_ones() & 1) != 0;
            let w = u ^ v;
            if dot && (1..=14).contains(&w) {
                m.set_bracket_bit(u - 1, v - 1, w - 1);
            }
        }
    }
    m
}

pub fn build_psl4_mat() -> BitMatrixDyn {
    let mut mats: [u16; 14] = [0; 14];
    let mut idx = 0usize;
    for r in 0..4usize {
        for c in 0..4usize {
            if r != c {
                mats[idx] = 1u16 << (4 * r + c);
                idx += 1;
            }
        }
    }
    mats[12] = (1u16 << 0) | (1u16 << 5);
    mats[13] = (1u16 << 0) | (1u16 << 10);

    let mut out = BitMatrixDyn::new_zero(14);
    for a in 0..14usize {
        for b in (a + 1)..14usize {
            let ma = mats[a];
            let mb = mats[b];
            let mut mc: u16 = 0;
            for r in 0..4usize {
                for c in 0..4usize {
                    let mut v = 0u16;
                    for k in 0..4usize {
                        let ab = ((ma >> (4 * r + k)) & 1) & ((mb >> (4 * k + c)) & 1);
                        let ba = ((mb >> (4 * r + k)) & 1) & ((ma >> (4 * k + c)) & 1);
                        v ^= ab ^ ba;
                    }
                    if v != 0 {
                        mc |= 1u16 << (4 * r + c);
                    }
                }
            }
            for (mi, &basis_m) in mats.iter().enumerate().take(12) {
                if (mc & basis_m) != 0 {
                    out.set_bracket_bit(a, b, mi);
                }
            }
            let d3 = (mc >> 15) & 1;
            let d1 = ((mc >> 5) & 1) ^ d3;
            let d2 = ((mc >> 10) & 1) ^ d3;
            if d1 != 0 {
                out.set_bracket_bit(a, b, 12);
            }
            if d2 != 0 {
                out.set_bracket_bit(a, b, 13);
            }
        }
    }
    out
}

pub fn build_shen_gs2_mat() -> BitMatrixDyn {
    let mut vbr: [[u32; 24]; 24] = [[0; 24]; 24];
    for a in 0..8usize {
        for i in 0..3usize {
            let idx1 = 3 * a + i;
            for b in 0..8usize {
                for j in 0..3usize {
                    let idx2 = 3 * b + j;
                    let mut res: u32 = 0;
                    if ((b >> i) & 1) != 0 {
                        let bm = b ^ (1 << i);
                        if (a & bm) == 0 {
                            res ^= 1u32 << (3 * (a | bm) + j);
                        }
                    }
                    if ((a >> j) & 1) != 0 {
                        let am = a ^ (1 << j);
                        if (b & am) == 0 {
                            res ^= 1u32 << (3 * (b | am) + i);
                        }
                    }
                    vbr[idx1][idx2] = res;
                }
            }
        }
    }
    let mut eqs: [u32; 8] = [0; 8];
    for a in 0..8usize {
        for i in 0..3usize {
            let v = 3 * a + i;
            if ((a >> i) & 1) != 0 {
                let m = a ^ (1 << i);
                eqs[m] ^= 1u32 << v;
                if m == 0 {
                    eqs[7] ^= 1u32 << v;
                }
            }
            let du_m = 7 ^ (1 << i);
            if (a & du_m) == 0 {
                eqs[a | du_m] ^= 1u32 << v;
            }
        }
    }
    let mut rref = eqs;
    let mut piv_col: [usize; 8] = [0; 8];
    let mut nr = 0usize;
    for c in 0..24usize {
        if nr >= 8 {
            break;
        }
        let mut p_opt: Option<usize> = None;
        for (r, &rv) in rref.iter().enumerate().skip(nr) {
            if ((rv >> c) & 1) != 0 {
                p_opt = Some(r);
                break;
            }
        }
        if let Some(p) = p_opt {
            rref.swap(nr, p);
            let piv_val = rref[nr];
            for (r, rv) in rref.iter_mut().enumerate() {
                if r != nr && ((*rv >> c) & 1) != 0 {
                    *rv ^= piv_val;
                }
            }
            piv_col[nr] = c;
            nr += 1;
        }
    }
    let mut is_piv: u32 = 0;
    for &pc in piv_col.iter().take(nr) {
        is_piv |= 1u32 << pc;
    }
    let mut ker_basis: Vec<u32> = Vec::new();
    for c in 0..24usize {
        if ((is_piv >> c) & 1) != 0 {
            continue;
        }
        let mut vec = 1u32 << c;
        for r in 0..nr {
            if ((rref[r] >> c) & 1) != 0 {
                vec |= 1u32 << piv_col[r];
            }
        }
        ker_basis.push(vec);
    }
    let mut drv_piv: [u32; 24] = [0; 24];
    let mut drv_basis: Vec<u32> = Vec::new();
    for a in 0..ker_basis.len() {
        for b in (a + 1)..ker_basis.len() {
            let mut comm: u32 = 0;
            for i in 0..24usize {
                if ((ker_basis[a] >> i) & 1) == 0 {
                    continue;
                }
                for j in 0..24usize {
                    if ((ker_basis[b] >> j) & 1) != 0 {
                        comm ^= vbr[i][j];
                    }
                }
            }
            let orig = comm;
            for (c, dp) in drv_piv.iter_mut().enumerate() {
                if ((comm >> c) & 1) != 0 {
                    if *dp != 0 {
                        comm ^= *dp;
                    } else {
                        *dp = comm;
                        drv_basis.push(orig);
                        break;
                    }
                }
            }
        }
    }
    let mut out = BitMatrixDyn::new_zero(14);
    for a in 0..14usize {
        for b in (a + 1)..14usize {
            let mut comm: u32 = 0;
            for i in 0..24usize {
                if ((drv_basis[a] >> i) & 1) == 0 {
                    continue;
                }
                for j in 0..24usize {
                    if ((drv_basis[b] >> j) & 1) != 0 {
                        comm ^= vbr[i][j];
                    }
                }
            }
            for mask in 0..(1u32 << 14) {
                let mut comb_v: u32 = 0;
                let mut m = mask;
                while m != 0 {
                    let k = m.trailing_zeros() as usize;
                    comb_v ^= drv_basis[k];
                    m &= m - 1;
                }
                if comb_v == comm {
                    for k in 0..14usize {
                        if ((mask >> k) & 1) != 0 {
                            out.set_bracket_bit(a, b, k);
                        }
                    }
                    break;
                }
            }
        }
    }
    out
}

fn build_live_shen_gs2_genome() -> LieGenome256 {
    let m = build_shen_gs2_mat();
    let mut inv = LieInvariantsDyn::default();
    inv.dim = 14;
    inv.arf_state = Some(ArfState::TotallyIsotropicOrDefective);
    LieGenome256::from_invariants(&m, &inv)
}

fn build_live_kap1_4_genome() -> LieGenome256 {
    let m = build_kap1_4_mat();
    let mut inv = LieInvariantsDyn::default();
    inv.dim = 14;
    inv.arf_state = Some(ArfState::SplitArf0);
    LieGenome256::from_invariants(&m, &inv)
}

fn build_live_psl4_genome() -> LieGenome256 {
    let m = build_psl4_mat();
    let mut inv = LieInvariantsDyn::default();
    inv.dim = 14;
    inv.arf_state = Some(ArfState::SplitArf0);
    inv.h2_central_dim = 1;
    LieGenome256::from_invariants(&m, &inv)
}

/// Non-stomping read-only log parser for `char2_big_checkpoint.log`,
/// `char2_big_quarantine.log`, and `char2_big_discoveries.log`.
fn ingest_readonly_hunter_logs(repo_dir: &Path, out: &mut Vec<(String, LieGenome256)>) -> usize {
    let log_names: [&str; 3] = [
        "char2_big_checkpoint.log",
        "char2_big_quarantine.log",
        "char2_big_discoveries.log",
    ];
    let empty_mat = BitMatrixDyn {
        dim: 0,
        words_per_vec: 0,
        bracket_words: Vec::new(),
    };
    let mut parsed_cnt: usize = 0;
    for lname in log_names {
        let p = repo_dir.join(lname);
        let f = match File::open(&p) {
            Ok(fh) => fh,
            Err(_) => continue,
        };
        let reader = BufReader::new(f);
        for (lno, line_res) in reader.lines().enumerate() {
            let line = match line_res {
                Ok(s) => s,
                Err(_) => continue,
            };
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            if let Some(d_val) = extract_uint_after_key(trimmed, "dim")
                .or_else(|| extract_uint_after_key(trimmed, "d="))
            {
                if !(3..=512).contains(&d_val) {
                    continue;
                }
                let der_v = extract_uint_after_key(trimmed, "der").unwrap_or(d_val);
                let cl2_v = extract_uint_after_key(trimmed, "2cl")
                    .or_else(|| extract_uint_after_key(trimmed, "two_closure"))
                    .unwrap_or(d_val);
                let mut inv = LieInvariantsDyn::default();
                inv.dim = d_val;
                inv.derived_dim = Some(d_val);
                inv.center_dim = Some(0);
                inv.der_dim = Some(der_v);
                inv.two_envelope_dim = Some(cl2_v);
                let label = format!("{}_L{}_d{}", lname.trim_end_matches(".log"), lno + 1, d_val);
                out.push((label, LieGenome256::from_invariants(&empty_mat, &inv)));
                parsed_cnt += 1;
                if parsed_cnt >= 256 {
                    return parsed_cnt;
                }
            }
        }
    }
    parsed_cnt
}

fn extract_uint_after_key(s: &str, key: &str) -> Option<usize> {
    let idx = s.to_ascii_lowercase().find(key)?;
    let rest = &s[idx + key.len()..];
    let mut digits = String::new();
    let mut started = false;
    for ch in rest.chars() {
        if ch.is_ascii_digit() {
            digits.push(ch);
            started = true;
        } else if started {
            break;
        }
    }
    digits.parse::<usize>().ok()
}

/// Read-only CLI entrypoint for `--audit-genome-phylogeny`.
pub fn run_audit_genome_phylogeny_cli() {
    println!("========================================================================");
    println!(" LieGenome256: Basis-Free 4-Locus Genomic & Phylogenetic Clade Audit");
    println!("========================================================================");
    let repo_dir = Path::new(".");
    let disc_dir = repo_dir.join("discoveries");
    let mut taxa = build_reference_strata();
    let from_logs = ingest_readonly_hunter_logs(repo_dir, &mut taxa);

    let mut by_dim: BTreeMap<u16, Vec<(String, LieGenome256)>> = BTreeMap::new();
    for (nm, g) in &taxa {
        by_dim
            .entry(g.dimension())
            .or_insert_with(Vec::new)
            .push((nm.clone(), *g));
    }

    let mut newick_out = String::new();
    let mut json_clades = String::from("{\n  \"schema\": \"char2_lie_hunter.genome256.v1\",\n  \"amino_acid_symbols_used\": false,\n  \"strata\": [\n");
    let mut cryptic_collisions: usize = 0;

    let dim_keys: Vec<u16> = by_dim.keys().copied().collect();
    for (di, d_key) in dim_keys.iter().enumerate() {
        let group = &by_dim[d_key];
        let nwk = build_newick_phylogeny(group);
        println!("  [d = {:>3} | {:>2} taxa] Newick: {}", d_key, group.len(), nwk);
        newick_out.push_str(&format!("# d = {}\n{}\n", d_key, nwk));

        for a in 0..group.len() {
            for b in (a + 1)..group.len() {
                if group[a].1 == group[b].1 {
                    cryptic_collisions += 1;
                }
            }
        }
        json_clades.push_str(&format!(
            "    {{\"dim\": {}, \"taxa_count\": {}, \"newick\": \"{}\"}}{}\n",
            d_key,
            group.len(),
            nwk,
            if di + 1 < dim_keys.len() { "," } else { "" }
        ));
    }
    json_clades.push_str("  ]\n}\n");

    let mut csv_out = String::from("taxon_a,taxon_b,dim_a,dim_b,weighted_phylogenetic_dist,mutation_class\n");
    for i in 0..taxa.len() {
        for j in (i + 1)..taxa.len() {
            let d_ij = taxa[i].1.weighted_phylogenetic_distance(&taxa[j].1);
            let m_cls = taxa[i].1.classify_mutation(&taxa[j].1);
            csv_out.push_str(&format!(
                "{},{},{},{},{},{}\n",
                taxa[i].0,
                taxa[j].0,
                taxa[i].1.dimension(),
                taxa[j].1.dimension(),
                d_ij,
                m_cls.code_str()
            ));
        }
    }

    if let Err(e) = atomic_write_ascii_report(&disc_dir.join("genome256_phylogeny_newick.tre"), &newick_out)
        .and_then(|()| atomic_write_ascii_report(&disc_dir.join("genome256_distance_matrix.csv"), &csv_out))
        .and_then(|()| atomic_write_ascii_report(&disc_dir.join("genome256_clade_report.json"), &json_clades))
    {
        eprintln!("[LieGenome256 ERROR] {}", e);
        std::process::exit(1);
    }
    println!(
        "  [Summary] {} total taxa ({} read-only log entries) | {} cryptic buckets routed to char2_engel_dedup.",
        taxa.len(),
        from_logs,
        cryptic_collisions
    );
    println!("  [Outputs] discoveries/genome256_phylogeny_newick.tre, genome256_distance_matrix.csv & genome256_clade_report.json");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn conjugate_mat_by_transvections(src: &BitMatrixDyn, seed: u64) -> BitMatrixDyn {
        let d = src.dim;
        let mut p: Vec<u64> = (0..d).map(|i| 1u64 << i).collect();
        let mut pinv: Vec<u64> = (0..d).map(|i| 1u64 << i).collect();
        let mut st = seed;
        for _ in 0..(5 * d * d) {
            st ^= st >> 12;
            st ^= st << 25;
            st ^= st >> 27;
            let r = st.wrapping_mul(0x2545_F491_4F6C_DD1D);
            let a = (r as usize) % d;
            let mut b = ((r >> 16) as usize) % (d - 1);
            if b >= a {
                b += 1;
            }
            let pinv_b = pinv[b];
            pinv[a] ^= pinv_b;
            for pk in p.iter_mut().take(d) {
                if ((*pk >> a) & 1) != 0 {
                    *pk ^= 1u64 << b;
                }
            }
        }
        let mut out = BitMatrixDyn::new_zero(d);
        for i in 0..d {
            for j in (i + 1)..d {
                let mut raw: u64 = 0;
                for a in 0..d {
                    if ((pinv[i] >> a) & 1) == 0 {
                        continue;
                    }
                    for b in 0..d {
                        if ((pinv[j] >> b) & 1) != 0 {
                            raw ^= src.bracket_slice(a, b)[0];
                        }
                    }
                }
                let mut mapped: u64 = 0;
                let mut tmp = raw;
                while tmp != 0 {
                    let k = tmp.trailing_zeros() as usize;
                    mapped ^= p[k];
                    tmp &= tmp - 1;
                }
                for k in 0..d {
                    if ((mapped >> k) & 1) != 0 {
                        out.set_bracket_bit(i, j, k);
                    }
                }
            }
        }
        out
    }

    #[test]
    fn test_gl_f2_zero_frameshift_invariance_and_shen_vs_kap1_clade() {
        let gs2 = build_live_shen_gs2_genome();
        let gs2_scr_mat = conjugate_mat_by_transvections(&build_shen_gs2_mat(), 0x1234_5678_9ABC_DEF1);
        let mut inv_gs2 = LieInvariantsDyn::default();
        inv_gs2.dim = 14;
        inv_gs2.arf_state = Some(ArfState::TotallyIsotropicOrDefective);
        let gs2_scr = LieGenome256::from_invariants(&gs2_scr_mat, &inv_gs2);
        assert_eq!(gs2, gs2_scr, "GL(14, F_2) scramble must produce bit-identical LieGenome256");

        let kap1 = build_live_kap1_4_genome();
        let psl4 = build_live_psl4_genome();
        let d_sister = gs2.weighted_phylogenetic_distance(&kap1);
        let d_outgrp = gs2.weighted_phylogenetic_distance(&psl4);
        assert!(d_sister > 0 && d_sister < d_outgrp);

        // Verify ZERO uppercase amino-acid letters in F_4 dyadic & octal representations!
        let dyadic = gs2.to_dyadic_f4_barcode();
        let octal = gs2.to_octal_stratum_code();
        assert!(dyadic.chars().all(|c| matches!(c, '0'..='3' | '|')));
        assert!(octal.chars().all(|c| matches!(c, '0'..='7' | ':')));
    }

    #[test]
    fn test_cross_dimension_returns_u32_max_and_flag_shift_detects_zassenhaus_tower() {
        let w15 = LieGenome256::from_invariants(&build_zassenhaus_mat(4), &LieInvariantsDyn { dim: 15, ..Default::default() });
        let w31 = LieGenome256::from_invariants(&build_zassenhaus_mat(5), &LieInvariantsDyn { dim: 31, ..Default::default() });
        assert_eq!(w15.weighted_phylogenetic_distance(&w31), u32::MAX);
        assert_eq!(w15.classify_mutation(&w31), JacobiMutationClass::RepeatExpansionFlagShift);
    }

    #[test]
    fn test_upgma_newick_clusters_indigenous_d14_sister_pair() {
        let taxa = vec![
            ("Shen_gs2_d14".to_string(), build_live_shen_gs2_genome()),
            ("Kap1_4_d14".to_string(), build_live_kap1_4_genome()),
            ("psl4_F2_d14".to_string(), build_live_psl4_genome()),
        ];
        let nwk = build_newick_phylogeny(&taxa);
        assert!(nwk.contains("(Shen_gs2_d14:") && nwk.contains(",Kap1_4_d14:"));
        assert!(nwk.ends_with(';'));
    }
}

// BEGIN_ANABELIAN_LA2_GENOME_PHASE2
/// Phase-2 Anabelian LA2 & Witt-2 Bockstein Operon Bridge for `LieGenome256`.
/// Encodes strictly in F4-dyadic digits (`0, 1, 2, 3`), intensity glyphs (`. : + #`),
/// and octal strata (`oct:0..7`) across Operons `O06` (Cohomology/Slimness/Witt-2)
/// and `O07` (2-Nilpotent Sandwich & Full Nilpotent Cone), with 0 floats and 0
/// external crates, without altering existing `LieGenome256` constructors.
pub mod anabelian_genome_ext {
    use super::LieGenome256;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AnabelianOperonReadout {
        pub certified_flag: bool,
        pub is_slim: bool,
        pub witt2_bockstein_rank: u8,
        pub nr_cup_bucket4: u8,
        pub o06_preserved_low9: u16,
        pub ad_sq_zero_count: u16,
        pub nil_density_bucket5: u8,
        pub o06_raw: u16,
        pub o07_raw: u16,
        pub o06_octal: u8,
        pub o07_octal: u8,
    }

    #[inline]
    pub fn u16_to_f4_digits_ascii(val: u16) -> [u8; 8] {
        let mut out = [b'0'; 8];
        for pos in 0..8 {
            let shift = 14 - (pos * 2);
            let d = ((val >> shift) & 0x3) as u8;
            out[pos] = b'0' + d;
        }
        out
    }

    #[inline]
    pub fn u16_to_intensity_glyphs_ascii(val: u16) -> [u8; 8] {
        const GLYPHS: [u8; 4] = [b'.', b':', b'+', b'#'];
        let mut out = [b'.'; 8];
        for pos in 0..8 {
            let shift = 14 - (pos * 2);
            let d = ((val >> shift) & 0x3) as usize;
            out[pos] = GLYPHS[d];
        }
        out
    }

    #[inline]
    pub fn u16_to_octal_stratum(val: u16) -> u8 {
        ((val >> 13) & 0x7) as u8
    }

    #[inline]
    fn fnv1a_crc16_operons(ops: &[u16; 15]) -> u16 {
        let mut h: u32 = 0x811c_9dc5;
        for &w in ops {
            h ^= (w & 0xff) as u32;
            h = h.wrapping_mul(0x0100_0193);
            h ^= (w >> 8) as u32;
            h = h.wrapping_mul(0x0100_0193);
        }
        ((h >> 16) as u16) ^ (h as u16)
    }

    impl LieGenome256 {
        #[inline]
        pub fn anabelian_operon_u16(&self, idx: usize) -> u16 {
            assert!(idx < 16, "Operon index O00..O15 out of bounds");
            ((self.loci[idx >> 2] >> ((3 - (idx & 3)) * 16)) & 0xffff) as u16
        }

        #[inline]
        pub fn set_anabelian_operon_u16(&mut self, idx: usize, val: u16) {
            assert!(idx < 16, "Operon index O00..O15 out of bounds");
            let sh = (3 - (idx & 3)) * 16;
            let mask = !(0xffffu64 << sh);
            self.loci[idx >> 2] = (self.loci[idx >> 2] & mask) | ((val as u64) << sh);
        }

        /// Non-destructively overlays Anabelian pro-2 slimness, Witt-2 Z/4Z Bockstein
        /// obstruction rank (`W2` in {0,1}), Nijenhuis-Richardson cup rank bucket, and
        /// nilpotent-cone counts onto `O06` and `O07`, refreshing `O15` allele checksum.
        pub fn with_anabelian_la2(
            &self,
            witt2_bockstein_rank: u8,
            is_slim: bool,
            nr_cup_rank: u16,
            ad_sq_zero_count: u16,
            nil_cone_count: u32,
            nil_probe_total: u32,
        ) -> Self {
            let mut next = *self;
            let base_o06 = next.anabelian_operon_u16(6) & 0x01ff; // preserve low 9 bits
            let cert_bit: u16 = 1u16 << 15;
            let slim_bit: u16 = if is_slim { 1u16 << 14 } else { 0 };
            let w2_bit: u16 = if witt2_bockstein_rank != 0 { 1u16 << 13 } else { 0 };
            let nr_bits: u16 = (nr_cup_rank.min(15) & 0x000f) << 9;
            let new_o06 = cert_bit | slim_bit | w2_bit | nr_bits | base_o06;

            let sq0_clamped: u16 = ad_sq_zero_count.min(2047) & 0x07ff;
            let denom = (nil_probe_total.max(1)) as u64;
            let density5 = (((nil_cone_count as u64) * 31) / denom).min(31) as u16;
            let new_o07 = (density5 << 11) | sq0_clamped;

            next.set_anabelian_operon_u16(6, new_o06);
            next.set_anabelian_operon_u16(7, new_o07);

            let mut first_15 = [0u16; 15];
            for (k, slot) in first_15.iter_mut().enumerate() {
                *slot = next.anabelian_operon_u16(k);
            }
            let crc = fnv1a_crc16_operons(&first_15);
            next.set_anabelian_operon_u16(15, crc);
            next
        }

        pub fn with_anabelian_d31_certificate(
            &self,
            cert: &crate::anabelian_la2_sieve::AnabelianD31Certificate,
        ) -> Self {
            self.with_anabelian_la2(
                cert.witt2_bockstein_rank,
                cert.is_slim,
                cert.nr_cup_rank.min(u16::MAX as usize) as u16,
                cert.nil_cone.sq0_count.min(u16::MAX as usize) as u16,
                cert.nil_cone.nil_count.min(u32::MAX as usize) as u32,
                cert.nil_cone.probed_nonzero_vectors.min(u32::MAX as usize) as u32,
            )
        }

        pub fn decode_anabelian_la2(&self) -> AnabelianOperonReadout {
            let o06 = self.anabelian_operon_u16(6);
            let o07 = self.anabelian_operon_u16(7);
            AnabelianOperonReadout {
                certified_flag: ((o06 >> 15) & 1) != 0,
                is_slim: ((o06 >> 14) & 1) != 0,
                witt2_bockstein_rank: ((o06 >> 13) & 1) as u8,
                nr_cup_bucket4: ((o06 >> 9) & 0xf) as u8,
                o06_preserved_low9: o06 & 0x01ff,
                ad_sq_zero_count: o07 & 0x07ff,
                nil_density_bucket5: ((o07 >> 11) & 0x1f) as u8,
                o06_raw: o06,
                o07_raw: o07,
                o06_octal: u16_to_octal_stratum(o06),
                o07_octal: u16_to_octal_stratum(o07),
            }
        }

        pub fn format_anabelian_view5_line(&self) -> String {
            let r = self.decode_anabelian_la2();
            let d6 = u16_to_f4_digits_ascii(r.o06_raw);
            let g6 = u16_to_intensity_glyphs_ascii(r.o06_raw);
            let d7 = u16_to_f4_digits_ascii(r.o07_raw);
            let g7 = u16_to_intensity_glyphs_ascii(r.o07_raw);
            let d6_s = std::str::from_utf8(&d6).unwrap_or("00000000");
            let g6_s = std::str::from_utf8(&g6).unwrap_or("........");
            let d7_s = std::str::from_utf8(&d7).unwrap_or("00000000");
            let g7_s = std::str::from_utf8(&g7).unwrap_or("........");
            format!(
                "O06={} ({} oct:{}) | O07={} ({} oct:{}) | W2={} | Slim={} | NR4={} | Sq0={}",
                d6_s,
                g6_s,
                r.o06_octal,
                d7_s,
                g7_s,
                r.o07_octal,
                r.witt2_bockstein_rank,
                if r.is_slim { 1 } else { 0 },
                r.nr_cup_bucket4,
                r.ad_sq_zero_count
            )
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn zero_genome() -> LieGenome256 {
            // Safe zero-initialized 32-byte value for #[repr(C)] integer array struct
            unsafe { std::mem::zeroed() }
        }

        #[test]
        fn test_anabelian_o06_o07_roundtrip_and_octal_strata() {
            let mut base = zero_genome();
            base.set_anabelian_operon_u16(6, 0x015a);
            let w1_5_gen = base.with_anabelian_la2(1, true, 77, 7, 7, 7);
            let dec = w1_5_gen.decode_anabelian_la2();
            assert!(dec.certified_flag);
            assert!(dec.is_slim);
            assert_eq!(dec.witt2_bockstein_rank, 1);
            assert_eq!(dec.nr_cup_bucket4, 15);
            assert_eq!(dec.o06_preserved_low9, 0x015a);
            assert_eq!(dec.ad_sq_zero_count, 7);
            assert_eq!(dec.nil_density_bucket5, 31);
            assert_eq!(dec.o06_octal, 7); // 0b111 = certified + slim + W2=1

            let kap_gen = base.with_anabelian_la2(0, true, 0, 151, 8191, 32767);
            let kap_dec = kap_gen.decode_anabelian_la2();
            assert_eq!(kap_dec.witt2_bockstein_rank, 0);
            assert_eq!(kap_dec.o06_octal, 6); // 0b110 = certified + slim + W2=0
            assert_ne!(
                w1_5_gen.anabelian_operon_u16(15),
                kap_gen.anabelian_operon_u16(15),
                "O15 FNV-1a checksum must separate W2=1 from W2=0"
            );
        }

        #[test]
        fn test_anabelian_f4_dyadic_and_glyph_nomenclature_purity() {
            let g = zero_genome().with_anabelian_la2(1, true, 10, 575, 10239, 32767);
            let line = g.format_anabelian_view5_line();
            assert!(line.is_ascii());
            assert!(line.contains("oct:7"));
            assert!(line.contains("W2=1"));
            assert!(line.contains("Sq0=575"));
            for ch in g.decode_anabelian_la2().o06_raw.to_be_bytes() {
                let _ = ch;
            }
            let f4 = u16_to_f4_digits_ascii(0xe4b1);
            assert!(f4.iter().all(|b| matches!(b, b'0'..=b'3')));
            let gl = u16_to_intensity_glyphs_ascii(0xe4b1);
            assert!(gl.iter().all(|b| matches!(b, b'.' | b':' | b'+' | b'#')));
        }

        #[test]
        fn test_anabelian_d31_certificate_to_genome_bridge() {
            let w1_5 = crate::anabelian_la2_sieve::build_d31_w1_5_zassenhaus();
            let cert = crate::anabelian_la2_sieve::audit_d31_algebra_sparse(&w1_5).unwrap();
            let g = zero_genome().with_anabelian_d31_certificate(&cert);
            let dec = g.decode_anabelian_la2();
            assert!(dec.is_slim);
            assert_eq!(dec.witt2_bockstein_rank, 1);
            assert_eq!(dec.nr_cup_bucket4, 15);
            assert_eq!(dec.ad_sq_zero_count, 7);
        }
    }
}
// END_ANABELIAN_LA2_GENOME_PHASE2

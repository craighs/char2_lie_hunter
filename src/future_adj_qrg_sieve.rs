//! `src/future_adj_qrg_sieve.rs`
//! ============================================================================
//! Unified Characteristic-2 Adjoint Square-Zero, Persymmetric Commutator Cube,
//! and Quantum Riemannian Geometry (QRG) Sieve for `char2_lie_hunter`.
//!
//! # Mathematical & Literature Grounding (November 2026 Synthesis)
//!
//! 1. **Entry 1 -- Khalid Amnchar, Zakariae Aznay, Adel Babbah & Fadil Chabbabi**
//!    *Surjective Maps Preserving Products with Square Zero*,
//!    [arXiv:2611.39938](https://arxiv.org/pdf/2611.39938) (29 Nov 2026):
//!    - **Directed Square-Zero Adjoint Graph `Z_2(L)`**: On dimension `d`
//!      (`3 <= d <= 2048` packed into `[u64; 32]` bit-rows with active-word
//!      slicing `words = (d + 63) / 64`), sets `Z_{i,j} = 1 <=> (A_i * A_j)^2 == 0`
//!      where `A_i = ad(e_i)`, testing via bitwise word operations whether every
//!      column of `M = A_i * A_j` lies in the right kernel of `M` (equivalently
//!      every row of `M` annihilates `M`). Unlike trace or symmetric bilinear
//!      forms, `(A * B)^2 == 0` rules out the transpose map `A -> A^T` for `d >= 3`
//!      (Section 4 counterexample `A = E_12 + E_23`, `B = E_11 + E_22`), so
//!      `chirality_count = |{(i, j) : Z_{i,j} != Z_{j,i}}|` and sorted
//!      `(out_deg, in_deg, sym_deg)` triples capture orientation chirality.
//!    - **Lemma 2.3 Gaussian-Free Rank-1 Nilpotent Symmetry Probe**: For `d >= 3`
//!      and `A != 0` with `A^4 == 0`, `rank(A) == 1` implies `(A * B)^2 == 0 <=>
//!      (B * A)^2 == 0` for all `B`. Checking `row_mask[i] == col_mask[i]` in
//!      `O(words)` rejects higher-rank asymmetric nilpotents before running exact
//!      bit-matrix `rank == 1` verification.
//!    - **Lemma 2.4 Zero-Scalar Projective Collinearity Deduplicator**: Over
//!      `GF(2)`, `GF(2)* = {1}` and `Aut(GF(2)) = {id}`, collapsing scalar
//!      proportionality `Z(A) == Z(C) <=> C = lambda * A` to strict operator
//!      equality `Z(A) == Z(C) <=> A == C`. Against elementary rank-1 probes
//!      `E_{r,c}`, `(A * E_{r,c})^2 == 0 <=> A_{c,r} == 0`.
//!
//! 2. **Entry 2 -- Muhammad Ahsan Khan**
//!    *Binormal Toeplitz Matrices over Commutative Quaternions*,
//!    [arXiv:2611.39344](https://arxiv.org/pdf/2611.39344) (29 Nov 2026):
//!    - **Devil's Advocate Characteristic-2 Audit**:
//!      [a] Naive port of `j^2 = 1` with `e_plus = (1 + j) / 2` fails fatally in
//!          char 2 because `1/2` does not exist and `(1 + j)^2 = 1 + j^2 = 0`,
//!          collapsing to dual numbers `GF(2)[eps]/(eps^2)`! Two-lane orthogonal
//!          idempotent splitting over `GF(2)` requires the Artin-Schreier relation
//!          `j^2 + j = 0` (`e_plus = j`, `e_minus = 1 + j`), whereas `j^2 = 1`
//!          is trapped and quarantined via `QuarantineError::DualNumberNilpotentTrap`.
//!      [b] Over `GF(2)`, `+1 == -1`, so skew-persymmetry `J * D^T * J = -D` and
//!          persymmetry `J * D^T * J = +D` coincide, and `[C, A] = C*A + A*C`.
//!    - **Persymmetric `3x3` Commutator Cube Sieve (`D^3 = delta^2 * D`)**:
//!      In Theorem 3.16, `D = [C, A]` has charpoly `x^3 - (delta^2 + 2*eps*eps_prime)*x`.
//!      Over `GF(2)`, `2 * eps * eps_prime == 0 (mod 2)` vanishes identically,
//!      collapsing `chi_D(x)` to `x^3 + delta^2 * x = x * (x + delta)^2`:
//!      * `delta == 0 => D^3 == 0` unconditionally with `rank(D^2) <= 1`;
//!      * `delta == 1 => D^3 == D` unconditionally (`[2]`-semisimple inner step).
//!      Notably, `ad(W(1;2)')` is literally isomorphic to the 3-parameter `GF(2)`
//!      persymmetric family `D(delta, eps, eps_prime)`!
//!    - **Non-Derogatory Polynomial Centralizer & 5D Exterior Wedge Sieve**:
//!      Precomputes bitwise RREF over `GF(2)^{d^2}` of `{I, D, D^2, ..., D^{k-1}}`
//!      for `O(k * d^2 / 64)` centralizer membership testing, plus the 10-minor
//!      5D Plucker exterior wedge test `w ^ v == 0` over `GF(2)` certifying
//!      `W in span{I_3, D^2}`.
//!
//! 3. **Entry 7 -- Shahn Majid**
//!    *Quantum Riemannian Geometries on Graphs over F_2*,
//!    [arXiv:2611.39915](https://arxiv.org/pdf/2611.39915) &
//!    [shahnmajid/F2QRG](https://github.com/shahnmajid/F2QRG) (29 Nov 2026):
//!    - **Devil's Advocate Basis-Dependence Guardrail**: Naive commutation graphs
//!      `[e_i, e_j] != 0` are only `S_d`-invariant on locked root/monomial grids,
//!      NOT `GL(d, GF(2))`-invariant (shearing `psl_3(GF(2))` changes edge count
//!      from `17` to `22`). `GraphAdapterMode` separates opt-in canonical root-grid
//!      analysis from `SymmetrizedZ2MutualAnnihilation` and strictly
//!      `GL(d, GF(2))`-canonical projective (`L \ {0}`) and sandwich-cone
//!      (`{x in L \ {0} : ad(x)^2 == 0}`) graphs.
//!    - **Generalized `BitGraph` QRG Sieve**:
//!      * `O(n^2 / 64)` Eulerian (`q = 0`) and Co-Eulerian (`q = 1`) parity;
//!      * `A^2 = 0` vs `A^2 = I` dichotomy and even-order de Morgan complementation
//!        `A_bar = J + I + A` (Prop 3.10, Cor 3.12);
//!      * Zero-heap stack Disjoint Set Union (DSU) for `n <= 128` computing
//!        `d*(G)` (anti-Gallai `D_*(G)`), `d(G)` (oriented double cover `D(G)`),
//!        and `s(G) = d(G) - d*(G)` (Theorems 3.5 & 3.8);
//!      * Bare Laplacian `L = D + A` bitwise Gaussian rank, `jordan_size1_blocks =
//!        n - 2 * rank(L)` separating `C_4` (`0`) from `K_4` (`2`), and exact
//!        incidence bicycle space `edge_bicycle_dim = (n - c) - rank(L)` (Prop A.2);
//!      * Theorem 4.1(ii) Eulerian flatness and Lemma 4.2 / Prop 4.3 co-Eulerian
//!        flatness & Yang-Baxter braid-relation triple-intersection parity check.
//!
//! # Hard Engineering Guarantees
//! - 100% pure Rust `std` (`0` external crates).
//! - 100% 7-bit ASCII (`0` non-ASCII bytes).
//! - 100% exact integer / bitwise arithmetic (`0` floating-point types or literals).
//! - Red-Team `QuarantineError` isolation, atomic `.tmp` + `sync_all()` +
//!   `fs::rename()` persistence, and crash-safe checkpoint/resume batch execution.

#![allow(dead_code, unused_mut)]

use std::collections::HashMap;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};

/// Maximum matrix / Lie algebra / graph dimension supported by `[u64; 32]` rows.
pub const MAX_DIM: usize = 2048;
/// Number of `u64` words required to pack `MAX_DIM = 2048` bits (`32 * 64 = 2048`).
pub const WORDS: usize = 32;
/// Maximum vertex count handled by the zero-heap stack-allocated triangle DSU.
pub const MAX_STACK_DSU_N: usize = 128;
/// Maximum undirected simple edges on `MAX_STACK_DSU_N = 128` vertices (`128 * 127 / 2`).
pub const MAX_STACK_DSU_EDGES: usize = 8128;

/// Computes active `u64` word count `(d + 63) / 64` for fast-path loop slicing.
#[inline]
pub const fn active_words(d: usize) -> usize {
    (d + 63) / 64
}

// ============================================================================
// RED-TEAM ERROR & TRAP QUARANTINE TAXONOMY
// ============================================================================

/// Explicit Red-Team error and mathematical trap quarantine reasons.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuarantineError {
    DimensionOutOfBounds { found: usize, min_allowed: usize, max_allowed: usize },
    DimensionMismatch { left: usize, right: usize },
    IndexOutOfBounds { index: usize, dim: usize },
    NonAlternatingDiagonalBracket { basis_idx: usize },
    AsymmetricLieBracket { i: usize, j: usize },
    JacobiIdentityViolation { i: usize, j: usize },
    DimensionTooSmallForLemma23 { dim: usize },
    DualNumberNilpotentTrap { description: &'static str },
    IrreducibleQuadraticFieldExtension,
    InvalidPersymmetricCommutatorBlock { reason: &'static str },
    GraphSelfLoopDetected { vertex: usize },
    GraphAsymmetricAdjacency { u: usize, v: usize },
    GraphStrayBitsAboveOrder { vertex: usize, n: usize },
    ProjectiveAdapterDimensionTooLarge { dim: usize, max_dim: usize },
    InsufficientDerivedGraphVertices { count: usize },
}

impl fmt::Display for QuarantineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DimensionOutOfBounds { found, min_allowed, max_allowed } => {
                write!(f, "dimension {} outside [{}..={}]", found, min_allowed, max_allowed)
            }
            Self::DimensionMismatch { left, right } => {
                write!(f, "dimension mismatch ({} vs {})", left, right)
            }
            Self::IndexOutOfBounds { index, dim } => {
                write!(f, "index {} out of bounds for dim {}", index, dim)
            }
            Self::NonAlternatingDiagonalBracket { basis_idx } => {
                write!(f, "non-zero self-bracket [e_{0}, e_{0}] != 0", basis_idx)
            }
            Self::AsymmetricLieBracket { i, j } => {
                write!(f, "bracket asymmetry [e_{}, e_{}] != [e_{}, e_{}]", i, j, j, i)
            }
            Self::JacobiIdentityViolation { i, j } => {
                write!(f, "Jacobi violation at pair ({}, {})", i, j)
            }
            Self::DimensionTooSmallForLemma23 { dim } => {
                write!(f, "Lemma 2.3 requires d >= 3, got d = {}", dim)
            }
            Self::DualNumberNilpotentTrap { description } => {
                write!(f, "dual-number nilpotent trap: {}", description)
            }
            Self::IrreducibleQuadraticFieldExtension => {
                write!(f, "j^2 + j + 1 = 0 yields GF(4), not GF(2) x GF(2) idempotents")
            }
            Self::InvalidPersymmetricCommutatorBlock { reason } => {
                write!(f, "invalid 3x3 persymmetric commutator block: {}", reason)
            }
            Self::GraphSelfLoopDetected { vertex } => {
                write!(f, "self-loop detected at vertex {}", vertex)
            }
            Self::GraphAsymmetricAdjacency { u, v } => {
                write!(f, "asymmetric adjacency between {} and {}", u, v)
            }
            Self::GraphStrayBitsAboveOrder { vertex, n } => {
                write!(f, "stray bit >= {} in row {}", n, vertex)
            }
            Self::ProjectiveAdapterDimensionTooLarge { dim, max_dim } => {
                write!(f, "projective graph dim {} exceeds cap {}", dim, max_dim)
            }
            Self::InsufficientDerivedGraphVertices { count } => {
                write!(f, "derived graph has {} vertices (Majid QRG requires n >= 2)", count)
            }
        }
    }
}

// ============================================================================
// WORD-PACKED BIT-MATRIX & CHAR-2 LIE ALGEBRA INFRASTRUCTURE (`d <= 2048`)
// ============================================================================

/// Single word-packed `GF(2)` row of up to `2048` columns (`32 * 64` bits = 256 bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BitRow2048 {
    pub words: [u64; WORDS],
}

impl BitRow2048 {
    #[inline]
    pub const fn zero() -> Self {
        Self { words: [0u64; WORDS] }
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        self.words[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn clear_bit(&mut self, idx: usize) {
        self.words[idx >> 6] &= !(1u64 << (idx & 63));
    }

    #[inline]
    pub fn xor_bit(&mut self, idx: usize, bit: u8) {
        self.words[idx >> 6] ^= ((bit & 1) as u64) << (idx & 63);
    }

    #[inline]
    pub fn get_bit(&self, idx: usize) -> u8 {
        ((self.words[idx >> 6] >> (idx & 63)) & 1) as u8
    }

    #[inline]
    pub fn is_zero_words(&self, w_cnt: usize) -> bool {
        self.words[..w_cnt].iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn eq_words(&self, other: &Self, w_cnt: usize) -> bool {
        self.words[..w_cnt] == other.words[..w_cnt]
    }

    #[inline]
    pub fn xor_assign_words(&mut self, rhs: &Self, w_cnt: usize) {
        for i in 0..w_cnt {
            self.words[i] ^= rhs.words[i];
        }
    }

    #[inline]
    pub fn popcnt_words(&self, w_cnt: usize) -> u32 {
        self.words[..w_cnt].iter().map(|w| w.count_ones()).sum()
    }

    #[inline]
    pub fn and_popcnt_words(&self, rhs: &Self, w_cnt: usize) -> u32 {
        let mut acc = 0u32;
        for i in 0..w_cnt {
            acc += (self.words[i] & rhs.words[i]).count_ones();
        }
        acc
    }

    #[inline]
    pub fn triple_and_popcnt_words(&self, b: &Self, c: &Self, w_cnt: usize) -> u32 {
        let mut acc = 0u32;
        for i in 0..w_cnt {
            acc += (self.words[i] & b.words[i] & c.words[i]).count_ones();
        }
        acc
    }

    #[inline]
    pub fn xor_diff_popcnt_words(&self, rhs: &Self, w_cnt: usize) -> u32 {
        let mut acc = 0u32;
        for i in 0..w_cnt {
            acc += (self.words[i] ^ rhs.words[i]).count_ones();
        }
        acc
    }

    /// Visits every set bit index `< bound` in `self.words[..w_cnt]` via `trailing_zeros()`.
    #[inline]
    pub fn for_each_one<F: FnMut(usize)>(&self, w_cnt: usize, bound: usize, mut f: F) {
        for w in 0..w_cnt {
            let mut bits = self.words[w];
            let base = w << 6;
            while bits != 0 {
                let idx = base + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                if idx < bound {
                    f(idx);
                }
            }
        }
    }

    /// Clears all bits in `[0..=upto]` safely without `<< 64` shift UB.
    #[inline]
    pub fn clear_prefix_inclusive(&mut self, upto: usize) {
        let full_words = upto >> 6;
        for w in 0..full_words.min(WORDS) {
            self.words[w] = 0;
        }
        if full_words < WORDS {
            let bit = upto & 63;
            if bit == 63 {
                self.words[full_words] = 0;
            } else {
                self.words[full_words] &= !((1u64 << (bit + 1)) - 1);
            }
        }
    }

    #[inline]
    pub fn has_stray_bits_above(&self, d: usize) -> bool {
        let w_cnt = active_words(d);
        let rem = d & 63;
        if rem != 0 && w_cnt > 0 {
            let valid_mask = (1u64 << rem) - 1;
            if (self.words[w_cnt - 1] & !valid_mask) != 0 {
                return true;
            }
        }
        self.words[w_cnt..].iter().any(|&w| w != 0)
    }
}

/// Square `d x d` matrix over `GF(2)` supporting `1 <= d <= 2048` with active-word slicing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitMat2048 {
    pub dim: usize,
    pub rows: Vec<BitRow2048>,
}

impl BitMat2048 {
    pub fn zero(dim: usize) -> Result<Self, QuarantineError> {
        if dim == 0 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: dim,
                min_allowed: 1,
                max_allowed: MAX_DIM,
            });
        }
        Ok(Self { dim, rows: vec![BitRow2048::zero(); dim] })
    }

    pub fn identity(dim: usize) -> Result<Self, QuarantineError> {
        let mut m = Self::zero(dim)?;
        for i in 0..dim {
            m.rows[i].set_bit(i);
        }
        Ok(m)
    }

    #[inline]
    pub fn words(&self) -> usize {
        active_words(self.dim)
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> u8 {
        self.rows[r].get_bit(c)
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, val: u8) {
        if (val & 1) == 1 {
            self.rows[r].set_bit(c);
        } else {
            self.rows[r].clear_bit(c);
        }
    }

    pub fn is_zero(&self) -> bool {
        let w_cnt = self.words();
        self.rows.iter().all(|r| r.is_zero_words(w_cnt))
    }

    pub fn add_xor(&self, rhs: &Self) -> Result<Self, QuarantineError> {
        if self.dim != rhs.dim {
            return Err(QuarantineError::DimensionMismatch { left: self.dim, right: rhs.dim });
        }
        let w_cnt = self.words();
        let mut out = self.clone();
        for r in 0..self.dim {
            out.rows[r].xor_assign_words(&rhs.rows[r], w_cnt);
        }
        Ok(out)
    }

    pub fn transpose(&self) -> Self {
        let mut t = Self { dim: self.dim, rows: vec![BitRow2048::zero(); self.dim] };
        let w_cnt = self.words();
        for r in 0..self.dim {
            self.rows[r].for_each_one(w_cnt, self.dim, |c| t.rows[c].set_bit(r));
        }
        t
    }

    /// Word-parallel `GF(2)` bit-matrix multiplication `C = self * rhs` in `O(d^2 * words)`.
    pub fn mul(&self, rhs: &Self) -> Result<Self, QuarantineError> {
        if self.dim != rhs.dim {
            return Err(QuarantineError::DimensionMismatch { left: self.dim, right: rhs.dim });
        }
        let mut out = Self { dim: self.dim, rows: vec![BitRow2048::zero(); self.dim] };
        let w_cnt = self.words();
        for r in 0..self.dim {
            let mut acc = BitRow2048::zero();
            self.rows[r].for_each_one(w_cnt, self.dim, |k| {
                acc.xor_assign_words(&rhs.rows[k], w_cnt);
            });
            out.rows[r] = acc;
        }
        Ok(out)
    }

    /// Characteristic-2 Lie commutator `[self, rhs] = self * rhs ^ rhs * self`.
    pub fn commutator(&self, rhs: &Self) -> Result<Self, QuarantineError> {
        self.mul(rhs)?.add_xor(&rhs.mul(self)?)
    }

    /// Tests whether column vector `v` lies in the right kernel `ker_R(self)` (`self * v == 0`).
    #[inline]
    pub fn in_right_kernel(&self, v: &BitRow2048) -> bool {
        let w_cnt = self.words();
        self.rows.iter().all(|row| (row.and_popcnt_words(v, w_cnt) & 1) == 0)
    }

    /// Tests `self^2 == 0` over `GF(2)` without allocating `self^2` via bitwise word XORs
    /// (verifying every row of `self` lies in the left annihilator / right kernel of `self^T`).
    pub fn is_square_zero(&self) -> bool {
        let w_cnt = self.words();
        for r in 0..self.dim {
            let mut acc = BitRow2048::zero();
            self.rows[r].for_each_one(w_cnt, self.dim, |k| {
                acc.xor_assign_words(&self.rows[k], w_cnt);
            });
            if !acc.is_zero_words(w_cnt) {
                return false;
            }
        }
        true
    }

    /// Dual verification of `self^2 == 0` testing `self.in_right_kernel(&col)` on every column.
    pub fn is_square_zero_via_right_kernel_cols(&self) -> bool {
        let cols = self.transpose();
        cols.rows.iter().all(|col| self.in_right_kernel(col))
    }

    /// Tests `self^4 == 0` via `S = self^2` followed by `S.is_square_zero()`.
    pub fn is_fourth_power_zero(&self) -> bool {
        self.mul(self).map(|sq| sq.is_square_zero()).unwrap_or(false)
    }

    /// Exact `O(d * words)` rank-1 check over `GF(2)`: since `GF(2)* = {1}`, `rank == 1`
    /// holds iff at least one row `r0` is non-zero and every other non-zero row equals `r0`.
    pub fn is_rank_one_fast(&self) -> bool {
        let w_cnt = self.words();
        let mut proto: Option<BitRow2048> = None;
        for r in 0..self.dim {
            if self.rows[r].is_zero_words(w_cnt) {
                continue;
            }
            if let Some(ref p) = proto {
                if !self.rows[r].eq_words(p, w_cnt) {
                    return false;
                }
            } else {
                proto = Some(self.rows[r]);
            }
        }
        proto.is_some()
    }

    /// Full bitwise Gaussian elimination rank over `GF(2)` in `O(d^2 * words)`.
    pub fn rank_gf2(&self) -> usize {
        let w_cnt = self.words();
        let mut work = self.rows.clone();
        let mut rank = 0usize;
        for col in 0..self.dim {
            if rank >= self.dim {
                break;
            }
            if let Some(piv) = (rank..self.dim).find(|&r| work[r].get_bit(col) == 1) {
                work.swap(rank, piv);
                let piv_row = work[rank];
                for row in (rank + 1)..self.dim {
                    if work[row].get_bit(col) == 1 {
                        work[row].xor_assign_words(&piv_row, w_cnt);
                    }
                }
                rank += 1;
            }
        }
        rank
    }
}

/// Characteristic-2 Lie algebra `L` over `GF(2)` represented by bit-packed adjoint matrices
/// `A_i = ad(e_i)` (`(A_i)_{k, j} = c^k_{i, j}` where `[e_i, e_j] = sum_k c^k_{i, j} e_k`).
#[derive(Clone, Debug)]
pub struct Char2LieAlgebra {
    pub name: String,
    pub dim: usize,
    pub ad_mats: Vec<BitMat2048>,
}

impl Char2LieAlgebra {
    pub fn from_brackets(
        name: &str,
        dim: usize,
        brackets: &[(usize, usize, &[usize])],
    ) -> Result<Self, QuarantineError> {
        if dim == 0 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: dim,
                min_allowed: 1,
                max_allowed: MAX_DIM,
            });
        }
        let mut ad_mats = (0..dim).map(|_| BitMat2048::zero(dim)).collect::<Result<Vec<_>, _>>()?;
        for &(i, j, targets) in brackets {
            if i >= dim || j >= dim {
                return Err(QuarantineError::IndexOutOfBounds { index: i.max(j), dim });
            }
            if i == j && !targets.is_empty() {
                return Err(QuarantineError::NonAlternatingDiagonalBracket { basis_idx: i });
            }
            for &k in targets {
                if k >= dim {
                    return Err(QuarantineError::IndexOutOfBounds { index: k, dim });
                }
                ad_mats[i].rows[k].xor_bit(j, 1);
                ad_mats[j].rows[k].xor_bit(i, 1);
            }
        }
        let alg = Self { name: name.to_string(), dim, ad_mats };
        alg.validate_lie_axioms()?;
        Ok(alg)
    }

    /// Verifies `[e_i, e_i] == 0`, `[e_i, e_j] == [e_j, e_i]`, and `ad([e_i, e_j]) == [A_i, A_j]`.
    pub fn validate_lie_axioms(&self) -> Result<(), QuarantineError> {
        let d = self.dim;
        if d == 0 || d > MAX_DIM || self.ad_mats.len() != d {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: d,
                min_allowed: 1,
                max_allowed: MAX_DIM,
            });
        }
        let w_cnt = active_words(d);
        for i in 0..d {
            if (0..d).any(|k| self.ad_mats[i].get(k, i) != 0) {
                return Err(QuarantineError::NonAlternatingDiagonalBracket { basis_idx: i });
            }
            for j in (i + 1)..d {
                if (0..d).any(|k| self.ad_mats[i].get(k, j) != self.ad_mats[j].get(k, i)) {
                    return Err(QuarantineError::AsymmetricLieBracket { i, j });
                }
                let mut lhs = BitMat2048::zero(d)?;
                for m in 0..d {
                    if self.ad_mats[i].get(m, j) == 1 {
                        for r in 0..d {
                            lhs.rows[r].xor_assign_words(&self.ad_mats[m].rows[r], w_cnt);
                        }
                    }
                }
                if lhs != self.ad_mats[i].commutator(&self.ad_mats[j])? {
                    return Err(QuarantineError::JacobiIdentityViolation { i, j });
                }
            }
        }
        Ok(())
    }

    pub fn ad_of_vector(&self, v: &BitRow2048) -> Result<BitMat2048, QuarantineError> {
        let mut out = BitMat2048::zero(self.dim)?;
        let w_cnt = active_words(self.dim);
        v.for_each_one(w_cnt, self.dim, |idx| {
            for r in 0..self.dim {
                out.rows[r].xor_assign_words(&self.ad_mats[idx].rows[r], w_cnt);
            }
        });
        Ok(out)
    }

    pub fn apply_basis_change(
        &self,
        s: &BitMat2048,
        s_inv: &BitMat2048,
        new_name: &str,
    ) -> Result<Self, QuarantineError> {
        let prod = s.mul(s_inv)?;
        if prod != BitMat2048::identity(self.dim)? {
            return Err(QuarantineError::DimensionMismatch {
                left: prod.rank_gf2(),
                right: self.dim,
            });
        }
        let s_cols = s.transpose();
        let mut new_ad = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let ad_old = self.ad_of_vector(&s_cols.rows[i])?;
            new_ad.push(s_inv.mul(&ad_old)?.mul(s)?);
        }
        let out = Self { name: new_name.to_string(), dim: self.dim, ad_mats: new_ad };
        out.validate_lie_axioms()?;
        Ok(out)
    }

    /// Divided-power simple Zassenhaus algebra `W(1; n)'` of dimension `d = 2^n - 1` (`2 <= n <= 11`)
    /// via Lucas's theorem mod 2: `binom(m, k) == 1 mod 2 <=> (m & k) == k`.
    pub fn w1_derived(n: usize) -> Result<Self, QuarantineError> {
        if !(2..=11).contains(&n) {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: n,
                min_allowed: 2,
                max_allowed: 11,
            });
        }
        let d = (1usize << n) - 1;
        let mut ad_mats = (0..d).map(|_| BitMat2048::zero(d)).collect::<Result<Vec<_>, _>>()?;
        for i in 0..d {
            let a = (i as isize) - 1;
            for j in (i + 1)..d {
                let b = (j as isize) - 1;
                let s = a + b;
                if s >= -1 && s <= (d as isize) - 2 {
                    let sp1 = (s + 1) as usize;
                    let c1 = u8::from(b >= 0 && (b as usize) <= sp1 && (sp1 & (b as usize)) == (b as usize));
                    let c2 = u8::from(a >= 0 && (a as usize) <= sp1 && (sp1 & (a as usize)) == (a as usize));
                    if (c1 ^ c2) == 1 {
                        let k = (s + 1) as usize;
                        ad_mats[i].set(k, j, 1);
                        ad_mats[j].set(k, i, 1);
                    }
                }
            }
        }
        let alg = Self { name: format!("W(1;{})'", n), dim: d, ad_mats };
        alg.validate_lie_axioms()?;
        Ok(alg)
    }

    /// Classical simple Chevalley algebra `psl_3(GF(2)) = sl_3(GF(2))` (`d = 8`).
    pub fn psl3_f2() -> Result<Self, QuarantineError> {
        let pairs: [(usize, usize); 6] = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
        let mut basis = [[[0u8; 3]; 3]; 8];
        for (idx, &(r, c)) in pairs.iter().enumerate() {
            basis[idx][r][c] = 1;
        }
        basis[6][0][0] = 1;
        basis[6][1][1] = 1;
        basis[7][1][1] = 1;
        basis[7][2][2] = 1;

        let mut ad_mats = (0..8).map(|_| BitMat2048::zero(8)).collect::<Result<Vec<_>, _>>()?;
        for i in 0..8 {
            for j in (i + 1)..8 {
                let ab = mul_3x3_f2(&basis[i], &basis[j]);
                let ba = mul_3x3_f2(&basis[j], &basis[i]);
                let mut comm = [[0u8; 3]; 3];
                for r in 0..3 {
                    for c in 0..3 {
                        comm[r][c] = ab[r][c] ^ ba[r][c];
                    }
                }
                let mut coords = [0u8; 8];
                for (idx, &(r, c)) in pairs.iter().enumerate() {
                    coords[idx] = comm[r][c];
                }
                coords[6] = comm[0][0];
                coords[7] = comm[2][2];
                for (k, &bit) in coords.iter().enumerate() {
                    if bit == 1 {
                        ad_mats[i].set(k, j, 1);
                        ad_mats[j].set(k, i, 1);
                    }
                }
            }
        }
        let alg = Self { name: "psl_3(F_2)".to_string(), dim: 8, ad_mats };
        alg.validate_lie_axioms()?;
        Ok(alg)
    }

    /// 7D solvable Lie algebra `GF(2)^3 |x span{A_3, B_3, E_23, E_13}` embedding Section 4's
    /// chiral pair `A_3 = E_12 + E_23`, `B_3 = E_11 + E_22` (`Z_{3,4} = 1 != Z_{4,3} = 0`).
    pub fn chiral7_semidirect() -> Result<Self, QuarantineError> {
        let ops: [[[u8; 3]; 3]; 4] = [
            [[0, 1, 0], [0, 0, 1], [0, 0, 0]],
            [[1, 0, 0], [0, 1, 0], [0, 0, 0]],
            [[0, 0, 0], [0, 0, 1], [0, 0, 0]],
            [[0, 0, 1], [0, 0, 0], [0, 0, 0]],
        ];
        let mut ad_mats = (0..7).map(|_| BitMat2048::zero(7)).collect::<Result<Vec<_>, _>>()?;
        for (idx, m) in ops.iter().enumerate() {
            let op_i = 3 + idx;
            for v_j in 0..3 {
                for r in 0..3 {
                    if m[r][v_j] == 1 {
                        ad_mats[op_i].set(r, v_j, 1);
                        ad_mats[v_j].set(r, op_i, 1);
                    }
                }
            }
        }
        for i1 in 0..4 {
            for i2 in (i1 + 1)..4 {
                let ab = mul_3x3_f2(&ops[i1], &ops[i2]);
                let ba = mul_3x3_f2(&ops[i2], &ops[i1]);
                let c0 = ab[0][1] ^ ba[0][1];
                let c1 = ab[0][0] ^ ba[0][0];
                let c2 = (ab[1][2] ^ ba[1][2]) ^ c0;
                let c3 = ab[0][2] ^ ba[0][2];
                for (sub_k, bit) in [c0, c1, c2, c3].into_iter().enumerate() {
                    if bit == 1 {
                        ad_mats[3 + i1].set(3 + sub_k, 3 + i2, 1);
                        ad_mats[3 + i2].set(3 + sub_k, 3 + i1, 1);
                    }
                }
            }
        }
        let alg = Self { name: "Chiral7_Semidirect".to_string(), dim: 7, ad_mats };
        alg.validate_lie_axioms()?;
        Ok(alg)
    }
}

// ============================================================================
// ENTRY 1: AMNCHAR-AZNAY-BABBAH-CHABBABI ([arXiv:2611.39938](https://arxiv.org/pdf/2611.39938))
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Z2AdjointReport {
    pub ambient_dim: usize,
    pub num_ops: usize,
    pub z2_rows: BitMat2048,
    pub z2_cols: BitMat2048,
    pub total_square_zero_pairs: usize,
    pub chirality_count: usize,
    pub sorted_degree_triples: Vec<(u16, u16, u16)>,
}

/// Computes `Z_{i,j} = 1 <=> (Op_i * Op_j)^2 == 0` via bitwise word operations.
pub fn compute_z2_operator_table(ops: &[BitMat2048]) -> Result<Z2AdjointReport, QuarantineError> {
    let m = ops.len();
    if m == 0 || m > MAX_DIM {
        return Err(QuarantineError::DimensionOutOfBounds {
            found: m,
            min_allowed: 1,
            max_allowed: MAX_DIM,
        });
    }
    let ambient_dim = ops[0].dim;
    for op in ops {
        if op.dim != ambient_dim {
            return Err(QuarantineError::DimensionMismatch { left: ambient_dim, right: op.dim });
        }
    }
    let mut z2_rows = BitMat2048::zero(m)?;
    let mut z2_cols = BitMat2048::zero(m)?;
    let mut total_square_zero_pairs = 0usize;

    for i in 0..m {
        for j in 0..m {
            if ops[i].mul(&ops[j])?.is_square_zero() {
                z2_rows.set(i, j, 1);
                z2_cols.set(j, i, 1);
                total_square_zero_pairs += 1;
            }
        }
    }

    let m_words = active_words(m);
    let mut chirality_count = 0usize;
    let mut triples = Vec::with_capacity(m);
    for i in 0..m {
        let out_deg = z2_rows.rows[i].popcnt_words(m_words) as u16;
        let in_deg = z2_cols.rows[i].popcnt_words(m_words) as u16;
        let sym_deg = z2_rows.rows[i].and_popcnt_words(&z2_cols.rows[i], m_words) as u16;
        chirality_count += z2_rows.rows[i].xor_diff_popcnt_words(&z2_cols.rows[i], m_words) as usize;
        triples.push((out_deg, in_deg, sym_deg));
    }
    triples.sort_unstable();

    Ok(Z2AdjointReport {
        ambient_dim,
        num_ops: m,
        z2_rows,
        z2_cols,
        total_square_zero_pairs,
        chirality_count,
        sorted_degree_triples: triples,
    })
}

pub fn compute_z2_adjoint_graph(alg: &Char2LieAlgebra) -> Result<Z2AdjointReport, QuarantineError> {
    compute_z2_operator_table(&alg.ad_mats)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lemma23ProbeSummary {
    pub ambient_dim: usize,
    pub num_operators: usize,
    pub nilpotent_a4_zero_count: usize,
    pub mask_symmetric_candidates: usize,
    pub rejected_by_o_words_mask: usize,
    pub certified_rank1_nilpotent_indices: Vec<usize>,
}

/// Entry 1 Lemma 2.3: filters `A^4 == 0` operators (`d >= 3`) in `O(words)` via
/// `row_mask[i] == col_mask[i]` before exact bit-matrix `rank == 1` verification.
pub fn probe_lemma23_rank1_nilpotents(
    ops: &[BitMat2048],
    z2_table: &Z2AdjointReport,
) -> Result<Lemma23ProbeSummary, QuarantineError> {
    if ops.len() != z2_table.num_ops {
        return Err(QuarantineError::DimensionMismatch {
            left: ops.len(),
            right: z2_table.num_ops,
        });
    }
    let d = z2_table.ambient_dim;
    if d < 3 {
        return Err(QuarantineError::DimensionTooSmallForLemma23 { dim: d });
    }
    let m_words = active_words(z2_table.num_ops);
    let mut nilpotent_a4_zero_count = 0usize;
    let mut mask_symmetric_candidates = 0usize;
    let mut rejected_by_o_words_mask = 0usize;
    let mut certified_rank1_nilpotent_indices = Vec::new();

    for (i, op) in ops.iter().enumerate() {
        if op.is_zero() || !op.is_fourth_power_zero() {
            continue;
        }
        nilpotent_a4_zero_count += 1;
        if !z2_table.z2_rows.rows[i].eq_words(&z2_table.z2_cols.rows[i], m_words) {
            rejected_by_o_words_mask += 1;
            continue;
        }
        mask_symmetric_candidates += 1;
        if op.is_rank_one_fast() {
            certified_rank1_nilpotent_indices.push(i);
        }
    }

    Ok(Lemma23ProbeSummary {
        ambient_dim: d,
        num_operators: ops.len(),
        nilpotent_a4_zero_count,
        mask_symmetric_candidates,
        rejected_by_o_words_mask,
        certified_rank1_nilpotent_indices,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lemma24DedupSummary {
    pub input_generators: usize,
    pub unique_generators: usize,
    pub duplicates_eliminated: usize,
    pub unique_indices: Vec<usize>,
    pub subprobe_bucket_splits: usize,
}

/// Elementary rank-1 `Z(A)` bitmask via `(A * E_{r,c})^2 == 0 <=> A_{c,r} == 0`.
pub fn elementary_rank1_z_mask(op: &BitMat2048) -> Vec<u64> {
    let d = op.dim;
    let mut mask = vec![0u64; (d * d + 63) / 64];
    for r in 0..d {
        for c in 0..d {
            if op.get(c, r) == 0 {
                let idx = r * d + c;
                mask[idx >> 6] |= 1u64 << (idx & 63);
            }
        }
    }
    mask
}

/// Entry 1 Lemma 2.4: deduplicates envelope generators `P(ad)` over `GF(2)` via `Z(A)` masks
/// (`GF(2)* = {1}`, `Aut(GF(2)) = {id}` => `Z(A) == Z(C) <=> A == C`).
pub fn deduplicate_envelope_lemma24(
    generators: &[BitMat2048],
    custom_probes: Option<&[BitMat2048]>,
) -> Result<Lemma24DedupSummary, QuarantineError> {
    if generators.is_empty() {
        return Ok(Lemma24DedupSummary {
            input_generators: 0,
            unique_generators: 0,
            duplicates_eliminated: 0,
            unique_indices: Vec::new(),
            subprobe_bucket_splits: 0,
        });
    }
    let d = generators[0].dim;
    for g in generators {
        if g.dim != d {
            return Err(QuarantineError::DimensionMismatch { left: d, right: g.dim });
        }
    }
    if let Some(probes) = custom_probes {
        for p in probes {
            if p.dim != d {
                return Err(QuarantineError::DimensionMismatch { left: d, right: p.dim });
            }
        }
    }

    let mut buckets: HashMap<Vec<u64>, Vec<usize>> = HashMap::new();
    let mut unique_indices = Vec::new();
    let mut subprobe_bucket_splits = 0usize;

    for (idx, gen_mat) in generators.iter().enumerate() {
        let z_mask = if let Some(probes) = custom_probes {
            let mut m = vec![0u64; (probes.len() + 63) / 64];
            for (p_idx, pr) in probes.iter().enumerate() {
                if gen_mat.mul(pr)?.is_square_zero() {
                    m[p_idx >> 6] |= 1u64 << (p_idx & 63);
                }
            }
            m
        } else {
            elementary_rank1_z_mask(gen_mat)
        };

        let entry = buckets.entry(z_mask).or_default();
        if entry.is_empty() {
            entry.push(idx);
            unique_indices.push(idx);
        } else if custom_probes.is_none() {
            debug_assert_eq!(&generators[entry[0]], gen_mat);
        } else if !entry.iter().any(|&rep| &generators[rep] == gen_mat) {
            subprobe_bucket_splits += 1;
            entry.push(idx);
            unique_indices.push(idx);
        }
    }

    let unique_generators = unique_indices.len();
    Ok(Lemma24DedupSummary {
        input_generators: generators.len(),
        unique_generators,
        duplicates_eliminated: generators.len() - unique_generators,
        unique_indices,
        subprobe_bucket_splits,
    })
}

pub fn expand_and_dedup_envelope_deg2(
    alg: &Char2LieAlgebra,
) -> Result<(Vec<BitMat2048>, Lemma24DedupSummary), QuarantineError> {
    let mut raw: Vec<BitMat2048> = alg.ad_mats.iter().filter(|a| !a.is_zero()).cloned().collect();
    for i in 0..alg.dim {
        for j in 0..alg.dim {
            let prod = alg.ad_mats[i].mul(&alg.ad_mats[j])?;
            if !prod.is_zero() {
                raw.push(prod);
            }
        }
    }
    let summary = deduplicate_envelope_lemma24(&raw, None)?;
    let uniq = summary.unique_indices.iter().map(|&idx| raw[idx].clone()).collect();
    Ok((uniq, summary))
}

// ============================================================================
// ENTRY 2: MUHAMMAD AHSAN KHAN ([arXiv:2611.39344](https://arxiv.org/pdf/2611.39344))
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Toeplitz3F2 {
    pub t_m2: u8,
    pub t_m1: u8,
    pub t_0: u8,
    pub t_p1: u8,
    pub t_p2: u8,
}

impl Toeplitz3F2 {
    pub const fn new(t_m2: u8, t_m1: u8, t_0: u8, t_p1: u8, t_p2: u8) -> Self {
        Self { t_m2: t_m2 & 1, t_m1: t_m1 & 1, t_0: t_0 & 1, t_p1: t_p1 & 1, t_p2: t_p2 & 1 }
    }

    pub const fn to_array(&self) -> [[u8; 3]; 3] {
        [
            [self.t_0, self.t_m1, self.t_m2],
            [self.t_p1, self.t_0, self.t_m1],
            [self.t_p2, self.t_p1, self.t_0],
        ]
    }

    pub fn commutator_with(&self, c_mat: &Self) -> Persymmetric3x3Block {
        let a = self.to_array();
        let c = c_mat.to_array();
        let ca = mul_3x3_f2(&c, &a);
        let ac = mul_3x3_f2(&a, &c);
        let mut d = [[0u8; 3]; 3];
        for r in 0..3 {
            for col in 0..3 {
                d[r][col] = ca[r][col] ^ ac[r][col];
            }
        }
        Persymmetric3x3Block { mat: d }
    }
}

#[inline]
fn mul_3x3_f2(a: &[[u8; 3]; 3], b: &[[u8; 3]; 3]) -> [[u8; 3]; 3] {
    let mut out = [[0u8; 3]; 3];
    for r in 0..3 {
        for c in 0..3 {
            out[r][c] = ((a[r][0] & b[0][c]) ^ (a[r][1] & b[1][c]) ^ (a[r][2] & b[2][c])) & 1;
        }
    }
    out
}

#[inline]
fn rank_3x3_f2(m: &[[u8; 3]; 3]) -> u8 {
    let mut rows = [
        (m[0][0] & 1) | ((m[0][1] & 1) << 1) | ((m[0][2] & 1) << 2),
        (m[1][0] & 1) | ((m[1][1] & 1) << 1) | ((m[1][2] & 1) << 2),
        (m[2][0] & 1) | ((m[2][1] & 1) << 1) | ((m[2][2] & 1) << 2),
    ];
    let mut rk = 0usize;
    for col in 0..3 {
        let bit = 1u8 << col;
        if let Some(p) = (rk..3).find(|&r| (rows[r] & bit) != 0) {
            rows.swap(rk, p);
            let pr = rows[rk];
            for r in (rk + 1)..3 {
                if (rows[r] & bit) != 0 {
                    rows[r] ^= pr;
                }
            }
            rk += 1;
        }
    }
    rk as u8
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Persymmetric3x3Block {
    pub mat: [[u8; 3]; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KhanPersymmetricCubeCert {
    pub delta: u8,
    pub eps: u8,
    pub eps_prime: u8,
    pub rank_d: u8,
    pub rank_d2: u8,
    pub cube_identity_holds: bool,
    pub is_nilpotent_cube_zero: bool,
    pub is_2_semisimple_step: bool,
    pub power_span_dim: u8,
    pub v_vec5: [u8; 5],
}

impl Persymmetric3x3Block {
    pub const fn from_params(delta: u8, eps: u8, eps_prime: u8) -> Self {
        let (d, e, ep) = (delta & 1, eps & 1, eps_prime & 1);
        Self { mat: [[d, e, 0], [ep, 0, e], [0, ep, d]] }
    }

    /// Certifies `D^3 = delta^2 * D` where `2 * eps * eps_prime == 0 mod 2` collapses
    /// `chi_D(x)` to `x^3 + delta^2 * x = x * (x + delta)^2`.
    pub fn audit_cube_sieve(&self) -> Result<KhanPersymmetricCubeCert, QuarantineError> {
        let m = &self.mat;
        if (m[0][0] & 1) != (m[2][2] & 1)
            || (m[0][1] & 1) != (m[1][2] & 1)
            || (m[1][0] & 1) != (m[2][1] & 1)
        {
            return Err(QuarantineError::InvalidPersymmetricCommutatorBlock {
                reason: "violates J * D^T * J == D persymmetry over GF(2)",
            });
        }
        if (m[0][2] & 1) != 0 || (m[2][0] & 1) != 0 || (m[1][1] & 1) != 0 {
            return Err(QuarantineError::InvalidPersymmetricCommutatorBlock {
                reason: "commutator block requires D_02 == D_20 == D_11 == 0",
            });
        }

        let (delta, eps, eps_prime) = (m[0][0] & 1, m[0][1] & 1, m[1][0] & 1);
        let d2 = mul_3x3_f2(m, m);
        let d3 = mul_3x3_f2(&d2, m);
        let rank_d = rank_3x3_f2(m);
        let rank_d2 = rank_3x3_f2(&d2);

        let mut target_d3 = [[0u8; 3]; 3];
        if delta == 1 {
            for r in 0..3 {
                for c in 0..3 {
                    target_d3[r][c] = m[r][c] & 1;
                }
            }
        }
        let cube_identity_holds = d3 == target_d3;
        let pack9 = |x: &[[u8; 3]; 3]| -> u16 {
            let mut bits = 0u16;
            for r in 0..3 {
                for c in 0..3 {
                    bits |= ((x[r][c] & 1) as u16) << (r * 3 + c);
                }
            }
            bits
        };
        let i3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
        let mut basis9 = [pack9(&i3), pack9(m), pack9(&d2)];
        let mut rk9 = 0usize;
        for col in 0..9 {
            let bit = 1u16 << col;
            if let Some(p) = (rk9..3).find(|&r| (basis9[r] & bit) != 0) {
                basis9.swap(rk9, p);
                let pr = basis9[rk9];
                for r in (rk9 + 1)..3 {
                    if (basis9[r] & bit) != 0 {
                        basis9[r] ^= pr;
                    }
                }
                rk9 += 1;
            }
        }

        Ok(KhanPersymmetricCubeCert {
            delta,
            eps,
            eps_prime,
            rank_d,
            rank_d2,
            cube_identity_holds,
            is_nilpotent_cube_zero: delta == 0 && cube_identity_holds && rank_d2 <= 1,
            is_2_semisimple_step: delta == 1 && cube_identity_holds,
            power_span_dim: rk9 as u8,
            v_vec5: [delta & eps, delta & eps_prime, eps, eps_prime, delta ^ (eps & eps_prime)],
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KhanLieBlockScanSummary {
    pub triples_scanned: usize,
    pub non_zero_persymmetric_blocks: usize,
    pub delta_zero_nilpotent_blocks: usize,
    pub delta_one_semisimple_blocks: usize,
    pub non_derogatory_blocks: usize,
}

pub fn scan_lie_persymmetric_3x3_blocks(
    alg: &Char2LieAlgebra,
    max_triples: usize,
) -> Result<KhanLieBlockScanSummary, QuarantineError> {
    let d = alg.dim;
    let mut comms = Vec::new();
    for i in 0..d {
        for j in (i + 1)..d {
            let c = alg.ad_mats[i].commutator(&alg.ad_mats[j])?;
            if !c.is_zero() {
                comms.push(c);
            }
        }
    }
    let mut s = KhanLieBlockScanSummary {
        triples_scanned: 0,
        non_zero_persymmetric_blocks: 0,
        delta_zero_nilpotent_blocks: 0,
        delta_one_semisimple_blocks: 0,
        non_derogatory_blocks: 0,
    };
    'triples: for t0 in 0..d {
        for t1 in (t0 + 1)..d {
            for t2 in (t1 + 1)..d {
                if s.triples_scanned >= max_triples {
                    break 'triples;
                }
                s.triples_scanned += 1;
                let idx = [t0, t1, t2];
                for comm in &comms {
                    let mut sub = [[0u8; 3]; 3];
                    let mut any = false;
                    for r in 0..3 {
                        for c in 0..3 {
                            sub[r][c] = comm.get(idx[r], idx[c]);
                            any |= sub[r][c] == 1;
                        }
                    }
                    if any {
                        if let Ok(cert) = (Persymmetric3x3Block { mat: sub }).audit_cube_sieve() {
                            s.non_zero_persymmetric_blocks += 1;
                            s.delta_zero_nilpotent_blocks += usize::from(cert.is_nilpotent_cube_zero);
                            s.delta_one_semisimple_blocks += usize::from(cert.is_2_semisimple_step);
                            s.non_derogatory_blocks += usize::from(cert.power_span_dim == 3);
                        }
                    }
                }
            }
        }
    }
    Ok(s)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArtinSchreierIdempotentSplit {
    pub e_plus_coeffs: (u8, u8),
    pub e_minus_coeffs: (u8, u8),
    pub verified_orthogonal_split: bool,
}

/// Audits `j^2 + c_1 * j + c_0 = 0` over `GF(2)`: certifies Artin-Schreier `j^2 + j = 0`
/// (`e_+ = j`, `e_- = 1 + j`) and quarantines dual-number traps (`j^2 = 1 => (1 + j)^2 = 0`).
pub fn audit_two_lane_quadratic_generator(
    c1: u8,
    c0: u8,
) -> Result<ArtinSchreierIdempotentSplit, QuarantineError> {
    match (c1 & 1, c0 & 1) {
        (1, 0) => {
            let mul_as = |a: (u8, u8), b: (u8, u8)| -> (u8, u8) {
                (a.0 & b.0, (a.0 & b.1) ^ (a.1 & b.0) ^ (a.1 & b.1))
            };
            let (ep, em) = ((0u8, 1u8), (1u8, 1u8));
            let ok = mul_as(ep, ep) == ep
                && mul_as(em, em) == em
                && mul_as(ep, em) == (0, 0)
                && ((ep.0 ^ em.0), (ep.1 ^ em.1)) == (1, 0);
            Ok(ArtinSchreierIdempotentSplit {
                e_plus_coeffs: ep,
                e_minus_coeffs: em,
                verified_orthogonal_split: ok,
            })
        }
        (0, 1) => Err(QuarantineError::DualNumberNilpotentTrap {
            description: "j^2 = 1 over GF(2) forces (1 + j)^2 = 0 (local dual-number ring)",
        }),
        (0, 0) => Err(QuarantineError::DualNumberNilpotentTrap {
            description: "j^2 = 0 is directly nilpotent (no orthogonal idempotents)",
        }),
        _ => Err(QuarantineError::IrreducibleQuadraticFieldExtension),
    }
}

/// Matrix-level Artin-Schreier idempotent split (`J^2 = J`) vs involutive dual-number quarantine.
pub fn split_operator_artin_schreier(
    j_op: &BitMat2048,
) -> Result<(BitMat2048, BitMat2048), QuarantineError> {
    let id = BitMat2048::identity(j_op.dim)?;
    if j_op.is_zero() {
        return Err(QuarantineError::DualNumberNilpotentTrap {
            description: "J == 0 operator cannot define a non-trivial two-lane split",
        });
    }
    let j_sq = j_op.mul(j_op)?;
    if j_sq == id && j_op != &id {
        return Err(QuarantineError::DualNumberNilpotentTrap {
            description: "involutive J != I satisfies J^2 = I => (I + J)^2 = 0 over GF(2)",
        });
    }
    if j_sq.is_zero() {
        return Err(QuarantineError::DualNumberNilpotentTrap {
            description: "square-zero operator J^2 = 0 has no idempotent split",
        });
    }
    if j_sq != *j_op || j_op == &id {
        return Err(QuarantineError::IrreducibleQuadraticFieldExtension);
    }
    Ok((j_op.clone(), id.add_xor(j_op)?))
}

/// 10-bit Plucker exterior wedge mask `w ^ v` in `Lambda^2(GF(2)^5)` (`0 <=> w ^ v == 0`).
#[inline]
pub fn wedge5_plucker_mask(w: [u8; 5], v: [u8; 5]) -> u16 {
    let mut mask = 0u16;
    let mut bit = 0u32;
    for p in 0..5 {
        for q in (p + 1)..5 {
            if (((w[p] & v[q]) ^ (w[q] & v[p])) & 1) != 0 {
                mask |= 1u16 << bit;
            }
            bit += 1;
        }
    }
    mask
}

/// Tests `W in span{I_3, D^2}` via 5D exterior wedge `w(W) ^ v(D) == 0` over `GF(2)`.
pub fn is_persymmetric_in_span_i_d2(
    w_mat: &[[u8; 3]; 3],
    d_cert: &KhanPersymmetricCubeCert,
) -> bool {
    let (p, q, r, qp, s, rp) = (
        w_mat[0][0] & 1,
        w_mat[0][1] & 1,
        w_mat[0][2] & 1,
        w_mat[1][0] & 1,
        w_mat[1][1] & 1,
        w_mat[2][0] & 1,
    );
    if (w_mat[2][2] & 1) != p || (w_mat[1][2] & 1) != q || (w_mat[2][1] & 1) != qp {
        return false;
    }
    wedge5_plucker_mask([q, qp, r, rp, p ^ s], d_cert.v_vec5) == 0
}

/// Bitwise RREF Non-Derogatory Polynomial Centralizer Sieve over `GF(2)^{d^2}`.
#[derive(Clone, Debug)]
pub struct NonDerogatoryCentralizerSieve {
    pub dim: usize,
    pub flat_words: usize,
    pub min_poly_degree: usize,
    pub is_strictly_non_derogatory: bool,
    pub rref_rows: Vec<Vec<u64>>,
    pub pivot_cols: Vec<usize>,
}

impl NonDerogatoryCentralizerSieve {
    fn flatten_mat(m: &BitMat2048) -> Vec<u64> {
        let d = m.dim;
        let mut flat = vec![0u64; (d * d + 63) / 64];
        let w_cnt = m.words();
        for r in 0..d {
            m.rows[r].for_each_one(w_cnt, d, |c| {
                let idx = r * d + c;
                flat[idx >> 6] |= 1u64 << (idx & 63);
            });
        }
        flat
    }

    pub fn build(d_op: &BitMat2048, max_k: usize) -> Result<Self, QuarantineError> {
        let d = d_op.dim;
        let cap = max_k.min(d).max(1);
        let flat_words = (d * d + 63) / 64;
        let mut rref_rows: Vec<Vec<u64>> = Vec::new();
        let mut pivot_cols: Vec<usize> = Vec::new();
        let mut curr = BitMat2048::identity(d)?;

        for step in 0..cap {
            if step > 0 {
                curr = curr.mul(d_op)?;
            }
            let mut vec_flat = Self::flatten_mat(&curr);
            for (r_idx, &piv_col) in pivot_cols.iter().enumerate() {
                if ((vec_flat[piv_col >> 6] >> (piv_col & 63)) & 1) != 0 {
                    for w in 0..flat_words {
                        vec_flat[w] ^= rref_rows[r_idx][w];
                    }
                }
            }
            let new_piv = vec_flat.iter().enumerate().find_map(|(w_idx, &word)| {
                (word != 0).then(|| (w_idx << 6) + (word.trailing_zeros() as usize))
            });
            if let Some(p_col) = new_piv {
                for row in &mut rref_rows {
                    if ((row[p_col >> 6] >> (p_col & 63)) & 1) != 0 {
                        for w in 0..flat_words {
                            row[w] ^= vec_flat[w];
                        }
                    }
                }
                let pos = pivot_cols.partition_point(|&c| c < p_col);
                pivot_cols.insert(pos, p_col);
                rref_rows.insert(pos, vec_flat);
            } else {
                break;
            }
        }

        let min_poly_degree = rref_rows.len();
        Ok(Self {
            dim: d,
            flat_words,
            min_poly_degree,
            is_strictly_non_derogatory: min_poly_degree == d && cap == d,
            rref_rows,
            pivot_cols,
        })
    }

    pub fn in_polynomial_span(&self, y: &BitMat2048) -> Result<bool, QuarantineError> {
        if y.dim != self.dim {
            return Err(QuarantineError::DimensionMismatch { left: self.dim, right: y.dim });
        }
        let mut vec_flat = Self::flatten_mat(y);
        for (r_idx, &piv_col) in self.pivot_cols.iter().enumerate() {
            if ((vec_flat[piv_col >> 6] >> (piv_col & 63)) & 1) != 0 {
                for w in 0..self.flat_words {
                    vec_flat[w] ^= self.rref_rows[r_idx][w];
                }
            }
        }
        Ok(vec_flat.iter().all(|&w| w == 0))
    }
}

// ============================================================================
// ENTRY 7: SHAHN MAJID ([arXiv:2611.39915](https://arxiv.org/pdf/2611.39915), F2QRG)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitGraph {
    pub n: usize,
    pub adj: Vec<BitRow2048>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MajidQrgCertificate {
    pub n: usize,
    pub num_edges: usize,
    pub connected_components: usize,
    pub is_connected: bool,
    pub is_eulerian: bool,
    pub is_co_eulerian: bool,
    pub a_sq_is_zero: bool,
    pub a_sq_is_identity: bool,
    pub d_star: usize,
    pub d_full: usize,
    pub s_split: usize,
    pub laplacian_rank: usize,
    pub l_sq_is_zero: bool,
    pub jordan_size1_blocks: usize,
    pub edge_bicycle_dim: usize,
    pub is_flat_eulerian: bool,
    pub is_flat_co_eulerian: bool,
}

impl BitGraph {
    pub fn new(n: usize) -> Result<Self, QuarantineError> {
        if n < 2 || n > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: n,
                min_allowed: 2,
                max_allowed: MAX_DIM,
            });
        }
        Ok(Self { n, adj: vec![BitRow2048::zero(); n] })
    }

    #[inline]
    pub fn words(&self) -> usize {
        active_words(self.n)
    }

    #[inline]
    pub fn add_edge(&mut self, u: usize, v: usize) -> Result<(), QuarantineError> {
        if u >= self.n || v >= self.n {
            return Err(QuarantineError::IndexOutOfBounds { index: u.max(v), dim: self.n });
        }
        if u == v {
            return Err(QuarantineError::GraphSelfLoopDetected { vertex: u });
        }
        self.adj[u].set_bit(v);
        self.adj[v].set_bit(u);
        Ok(())
    }

    pub fn validate(&self) -> Result<(), QuarantineError> {
        if self.n < 2 || self.n > MAX_DIM || self.adj.len() != self.n {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: self.n,
                min_allowed: 2,
                max_allowed: MAX_DIM,
            });
        }
        for u in 0..self.n {
            if self.adj[u].has_stray_bits_above(self.n) {
                return Err(QuarantineError::GraphStrayBitsAboveOrder { vertex: u, n: self.n });
            }
            if self.adj[u].get_bit(u) != 0 {
                return Err(QuarantineError::GraphSelfLoopDetected { vertex: u });
            }
            for v in (u + 1)..self.n {
                if self.adj[u].get_bit(v) != self.adj[v].get_bit(u) {
                    return Err(QuarantineError::GraphAsymmetricAdjacency { u, v });
                }
            }
        }
        Ok(())
    }

    /// Even-order de Morgan complement `A_bar = J + I + A` (Majid Corollary 3.12).
    pub fn demorgan_complement(&self) -> Result<Self, QuarantineError> {
        let mut comp = Self::new(self.n)?;
        for u in 0..self.n {
            for v in (u + 1)..self.n {
                if self.adj[u].get_bit(v) == 0 {
                    comp.add_edge(u, v)?;
                }
            }
        }
        Ok(comp)
    }

    pub fn connected_components_count(&self) -> usize {
        let w_cnt = self.words();
        let mut visited = BitRow2048::zero();
        let mut components = 0usize;

        for start in 0..self.n {
            if visited.get_bit(start) == 1 {
                continue;
            }
            components += 1;
            visited.set_bit(start);
            let mut frontier = BitRow2048::zero();
            frontier.set_bit(start);

            while !frontier.is_zero_words(w_cnt) {
                let mut next_frontier = BitRow2048::zero();
                frontier.for_each_one(w_cnt, self.n, |u| {
                    for k in 0..w_cnt {
                        next_frontier.words[k] |= self.adj[u].words[k];
                    }
                });
                for k in 0..w_cnt {
                    frontier.words[k] = next_frontier.words[k] & !visited.words[k];
                    visited.words[k] |= frontier.words[k];
                }
            }
        }
        components
    }

    pub fn bare_laplacian_rank_and_sq_zero(&self) -> Result<(usize, bool), QuarantineError> {
        let w_cnt = self.words();
        let mut lap = BitMat2048 { dim: self.n, rows: self.adj.clone() };
        for u in 0..self.n {
            let deg_mod2 = (self.adj[u].popcnt_words(w_cnt) & 1) as u8;
            lap.rows[u].xor_bit(u, deg_mod2);
        }
        Ok((lap.rank_gf2(), lap.is_square_zero()))
    }

    #[inline]
    fn dsu_find16(parent: &mut [u16], mut x: u16) -> u16 {
        while parent[x as usize] != x {
            let p = parent[x as usize];
            parent[x as usize] = parent[p as usize];
            x = p;
        }
        x
    }

    #[inline]
    fn dsu_union16(parent: &mut [u16], a: u16, b: u16) {
        let (ra, rb) = (Self::dsu_find16(parent, a), Self::dsu_find16(parent, b));
        if ra != rb {
            if ra < rb {
                parent[rb as usize] = ra;
            } else {
                parent[ra as usize] = rb;
            }
        }
    }

    /// Zero-heap stack Disjoint Set Union fast path for `n <= 128` (`0` heap allocations!),
    /// computing `(d_star, d_full, s_split)` for `D_*(G)` and its double cover `D(G)`.
    fn compute_triangle_moduli_stack128(&self) -> (usize, usize, usize) {
        let mut edge_id = [u16::MAX; MAX_STACK_DSU_N * MAX_STACK_DSU_N];
        let mut num_edges = 0usize;
        let w_cnt = self.words();

        for u in 0..self.n {
            let mut row = self.adj[u];
            row.clear_prefix_inclusive(u);
            row.for_each_one(w_cnt, self.n, |v| {
                edge_id[u * MAX_STACK_DSU_N + v] = num_edges as u16;
                edge_id[v * MAX_STACK_DSU_N + u] = num_edges as u16;
                num_edges += 1;
            });
        }
        if num_edges == 0 {
            return (0, 0, 0);
        }

        let mut parent = [0u16; 2 * MAX_STACK_DSU_EDGES];
        let mut in_tri = [false; MAX_STACK_DSU_EDGES];
        let total_dir = 2 * num_edges;
        for (i, slot) in parent.iter_mut().take(total_dir).enumerate() {
            *slot = i as u16;
        }
        let dir = |tbl: &[u16; MAX_STACK_DSU_N * MAX_STACK_DSU_N], x: usize, y: usize| -> u16 {
            let eid = tbl[x * MAX_STACK_DSU_N + y];
            if x < y { 2 * eid } else { 2 * eid + 1 }
        };

        for u in 0..self.n {
            let mut v_row = self.adj[u];
            v_row.clear_prefix_inclusive(u);
            v_row.for_each_one(w_cnt, self.n, |v| {
                let mut w_row = BitRow2048::zero();
                for k in 0..w_cnt {
                    w_row.words[k] = self.adj[u].words[k] & self.adj[v].words[k];
                }
                w_row.clear_prefix_inclusive(v);
                w_row.for_each_one(w_cnt, self.n, |w| {
                    in_tri[edge_id[u * MAX_STACK_DSU_N + v] as usize] = true;
                    in_tri[edge_id[v * MAX_STACK_DSU_N + w] as usize] = true;
                    in_tri[edge_id[u * MAX_STACK_DSU_N + w] as usize] = true;
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, u, v), dir(&edge_id, v, w));
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, v, w), dir(&edge_id, w, u));
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, u, w), dir(&edge_id, w, v));
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, w, v), dir(&edge_id, v, u));
                });
            });
        }

        let mut d_full = 0usize;
        for (e, &tri) in in_tri.iter().take(num_edges).enumerate() {
            if tri {
                for d_idx in [(2 * e) as u16, (2 * e + 1) as u16] {
                    if Self::dsu_find16(&mut parent[..total_dir], d_idx) == d_idx {
                        d_full += 1;
                    }
                }
            }
        }
        for (e, &tri) in in_tri.iter().take(num_edges).enumerate() {
            if tri {
                Self::dsu_union16(&mut parent[..total_dir], (2 * e) as u16, (2 * e + 1) as u16);
            }
        }
        let mut d_star = 0usize;
        for (e, &tri) in in_tri.iter().take(num_edges).enumerate() {
            if tri {
                for d_idx in [(2 * e) as u16, (2 * e + 1) as u16] {
                    if Self::dsu_find16(&mut parent[..total_dir], d_idx) == d_idx {
                        d_star += 1;
                    }
                }
            }
        }
        (d_star, d_full, d_full.saturating_sub(d_star))
    }

    pub fn compute_triangle_moduli(&self) -> (usize, usize, usize) {
        if self.n <= MAX_STACK_DSU_N {
            return self.compute_triangle_moduli_stack128();
        }
        let (n, w_cnt) = (self.n, self.words());
        let mut edge_id = vec![u32::MAX; n * n];
        let mut num_edges = 0usize;
        for u in 0..n {
            let mut row = self.adj[u];
            row.clear_prefix_inclusive(u);
            row.for_each_one(w_cnt, n, |v| {
                edge_id[u * n + v] = num_edges as u32;
                edge_id[v * n + u] = num_edges as u32;
                num_edges += 1;
            });
        }
        if num_edges == 0 {
            return (0, 0, 0);
        }
        let mut parent: Vec<u32> = (0..(2 * num_edges) as u32).collect();
        let mut in_tri = vec![false; num_edges];
        fn find32(p: &mut [u32], mut x: u32) -> u32 {
            while p[x as usize] != x {
                p[x as usize] = p[p[x as usize] as usize];
                x = p[x as usize];
            }
            x
        }
        fn union32(p: &mut [u32], a: u32, b: u32) {
            let (ra, rb) = (find32(p, a), find32(p, b));
            if ra != rb {
                if ra < rb { p[rb as usize] = ra; } else { p[ra as usize] = rb; }
            }
        }
        let dir32 = |tbl: &[u32], x: usize, y: usize| -> u32 {
            let eid = tbl[x * n + y];
            if x < y { 2 * eid } else { 2 * eid + 1 }
        };
        for u in 0..n {
            let mut v_row = self.adj[u];
            v_row.clear_prefix_inclusive(u);
            v_row.for_each_one(w_cnt, n, |v| {
                let mut w_row = BitRow2048::zero();
                for k in 0..w_cnt {
                    w_row.words[k] = self.adj[u].words[k] & self.adj[v].words[k];
                }
                w_row.clear_prefix_inclusive(v);
                w_row.for_each_one(w_cnt, n, |w| {
                    in_tri[edge_id[u * n + v] as usize] = true;
                    in_tri[edge_id[v * n + w] as usize] = true;
                    in_tri[edge_id[u * n + w] as usize] = true;
                    union32(&mut parent, dir32(&edge_id, u, v), dir32(&edge_id, v, w));
                    union32(&mut parent, dir32(&edge_id, v, w), dir32(&edge_id, w, u));
                    union32(&mut parent, dir32(&edge_id, u, w), dir32(&edge_id, w, v));
                    union32(&mut parent, dir32(&edge_id, w, v), dir32(&edge_id, v, u));
                });
            });
        }
        let mut d_full = 0usize;
        for (e, &tri) in in_tri.iter().enumerate() {
            if tri {
                for d_idx in [(2 * e) as u32, (2 * e + 1) as u32] {
                    if find32(&mut parent, d_idx) == d_idx {
                        d_full += 1;
                    }
                }
            }
        }
        for (e, &tri) in in_tri.iter().enumerate() {
            if tri {
                union32(&mut parent, (2 * e) as u32, (2 * e + 1) as u32);
            }
        }
        let mut d_star = 0usize;
        for (e, &tri) in in_tri.iter().enumerate() {
            if tri {
                for d_idx in [(2 * e) as u32, (2 * e + 1) as u32] {
                    if find32(&mut parent, d_idx) == d_idx {
                        d_star += 1;
                    }
                }
            }
        }
        (d_star, d_full, d_full.saturating_sub(d_star))
    }

    /// Majid Lemma 4.2 & Prop 4.3/4.4 exact co-Eulerian flatness & braid-relation parity sieve.
    pub fn check_lemma_4_2_co_eulerian_flatness(&self, is_co_eulerian: bool) -> bool {
        if !is_co_eulerian {
            return false;
        }
        let w_cnt = self.words();
        let r = self.adj[0].popcnt_words(w_cnt) as usize;
        if (1..self.n).any(|u| (self.adj[u].popcnt_words(w_cnt) as usize) != r) {
            return false;
        }
        if (r & 1) == 0 && r > 2 * (self.n / 4) {
            return false;
        }

        for x in 0..self.n {
            for b in 0..self.n {
                let mut nx_cap_nb = BitRow2048::zero();
                let mut cap_cnt = 0u32;
                for k in 0..w_cnt {
                    nx_cap_nb.words[k] = self.adj[x].words[k] & self.adj[b].words[k];
                    cap_cnt += nx_cap_nb.words[k].count_ones();
                }
                if cap_cnt <= 1 {
                    continue;
                }
                let mut ok = true;
                self.adj[x].for_each_one(w_cnt, self.n, |y| {
                    if !ok {
                        return;
                    }
                    self.adj[b].for_each_one(w_cnt, self.n, |c| {
                        if !ok {
                            return;
                        }
                        let a_xc = self.adj[x].get_bit(c) as u32;
                        let mut first_val: Option<u32> = None;
                        nx_cap_nb.for_each_one(w_cnt, self.n, |v| {
                            let delta_vy = u32::from(v == y);
                            let one_plus_delta_vc = u32::from(v != c);
                            let t_vyc = self.adj[v].triple_and_popcnt_words(
                                &self.adj[y],
                                &self.adj[c],
                                w_cnt,
                            ) & 1;
                            let val = (delta_vy ^ (one_plus_delta_vc & (t_vyc ^ a_xc))) & 1;
                            if let Some(exp) = first_val {
                                if val != exp {
                                    ok = false;
                                }
                            } else {
                                first_val = Some(val);
                            }
                        });
                    });
                });
                if !ok {
                    return false;
                }
            }
        }
        true
    }

    pub fn analyze(&self) -> Result<MajidQrgCertificate, QuarantineError> {
        self.validate()?;
        let w_cnt = self.words();
        let connected_components = self.connected_components_count();
        let is_connected = connected_components == 1;

        let mut total_deg = 0usize;
        let mut is_eulerian = true;
        let mut all_deg_odd = true;
        let mut all_deg_two = true;

        for u in 0..self.n {
            let deg = self.adj[u].popcnt_words(w_cnt) as usize;
            total_deg += deg;
            if (deg & 1) != 0 {
                is_eulerian = false;
            } else {
                all_deg_odd = false;
            }
            if deg != 2 {
                all_deg_two = false;
            }
        }
        let num_edges = total_deg / 2;

        let mut is_co_eulerian = true;
        'co: for u in 0..self.n {
            for v in (u + 1)..self.n {
                if (self.adj[u].and_popcnt_words(&self.adj[v], w_cnt) & 1) != 0 {
                    is_co_eulerian = false;
                    break 'co;
                }
            }
        }

        let a_sq_is_zero = is_co_eulerian && is_eulerian;
        let a_sq_is_identity = is_co_eulerian && all_deg_odd;
        let (d_star, d_full, s_split) = self.compute_triangle_moduli();
        let (laplacian_rank, l_sq_is_zero) = self.bare_laplacian_rank_and_sq_zero()?;
        let jordan_size1_blocks = self.n.saturating_sub(2 * laplacian_rank);
        let edge_bicycle_dim = (self.n - connected_components).saturating_sub(laplacian_rank);
        let is_flat_eulerian = is_connected && self.n >= 3 && all_deg_two;
        let is_flat_co_eulerian =
            is_connected && self.check_lemma_4_2_co_eulerian_flatness(is_co_eulerian);

        Ok(MajidQrgCertificate {
            n: self.n,
            num_edges,
            connected_components,
            is_connected,
            is_eulerian,
            is_co_eulerian,
            a_sq_is_zero,
            a_sq_is_identity,
            d_star,
            d_full,
            s_split,
            laplacian_rank,
            l_sq_is_zero,
            jordan_size1_blocks,
            edge_bicycle_dim,
            is_flat_eulerian,
            is_flat_co_eulerian,
        })
    }

    pub fn cycle(n: usize) -> Result<Self, QuarantineError> {
        let mut g = Self::new(n)?;
        for u in 0..n {
            g.add_edge(u, (u + 1) % n)?;
        }
        Ok(g)
    }

    pub fn complete(n: usize) -> Result<Self, QuarantineError> {
        let mut g = Self::new(n)?;
        for u in 0..n {
            for v in (u + 1)..n {
                g.add_edge(u, v)?;
            }
        }
        Ok(g)
    }

    pub fn hypercube(r: usize) -> Result<Self, QuarantineError> {
        if r == 0 || r > 11 {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: 1usize << r,
                min_allowed: 2,
                max_allowed: MAX_DIM,
            });
        }
        let n = 1usize << r;
        let mut g = Self::new(n)?;
        for u in 0..n {
            for bit in 0..r {
                let v = u ^ (1usize << bit);
                if u < v {
                    g.add_edge(u, v)?;
                }
            }
        }
        Ok(g)
    }
}

/// Explicit graph adapter modes guarding against naive `[e_i, e_j] != 0` basis-dependence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphAdapterMode {
    CanonicalRootGridCommutation,
    SymmetrizedZ2MutualAnnihilation,
    GlCanonicalProjectiveZ2 { max_dim: usize },
    GlCanonicalSandwichConeZ2 { max_dim: usize },
}

impl GraphAdapterMode {
    pub const fn is_strictly_gl_invariant(&self) -> bool {
        matches!(self, Self::GlCanonicalProjectiveZ2 { .. } | Self::GlCanonicalSandwichConeZ2 { .. })
    }
}

pub fn adapt_lie_to_bitgraph(
    alg: &Char2LieAlgebra,
    z2_basis: Option<&Z2AdjointReport>,
    mode: GraphAdapterMode,
) -> Result<BitGraph, QuarantineError> {
    let d = alg.dim;
    match mode {
        GraphAdapterMode::CanonicalRootGridCommutation => {
            let mut g = BitGraph::new(d)?;
            for i in 0..d {
                for j in (i + 1)..d {
                    if (0..d).any(|k| alg.ad_mats[i].get(k, j) == 1) {
                        g.add_edge(i, j)?;
                    }
                }
            }
            Ok(g)
        }
        GraphAdapterMode::SymmetrizedZ2MutualAnnihilation => {
            let owned_z2;
            let z2 = if let Some(r) = z2_basis {
                r
            } else {
                owned_z2 = compute_z2_adjoint_graph(alg)?;
                &owned_z2
            };
            let mut g = BitGraph::new(d)?;
            for i in 0..d {
                for j in (i + 1)..d {
                    if z2.z2_rows.get(i, j) == 1 && z2.z2_rows.get(j, i) == 1 {
                        g.add_edge(i, j)?;
                    }
                }
            }
            Ok(g)
        }
        GraphAdapterMode::GlCanonicalProjectiveZ2 { max_dim } => {
            let cap = max_dim.min(11);
            if d > cap {
                return Err(QuarantineError::ProjectiveAdapterDimensionTooLarge { dim: d, max_dim: cap });
            }
            let total = (1usize << d) - 1;
            let mut ops = Vec::with_capacity(total);
            for mask in 1..=(total as u64) {
                let mut v = BitRow2048::zero();
                v.words[0] = mask;
                ops.push(alg.ad_of_vector(&v)?);
            }
            let mut g = BitGraph::new(total)?;
            for u in 0..total {
                for v in (u + 1)..total {
                    if ops[u].mul(&ops[v])?.is_square_zero() && ops[v].mul(&ops[u])?.is_square_zero() {
                        g.add_edge(u, v)?;
                    }
                }
            }
            Ok(g)
        }
        GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim } => {
            let cap = max_dim.min(11);
            if d > cap {
                return Err(QuarantineError::ProjectiveAdapterDimensionTooLarge { dim: d, max_dim: cap });
            }
            let mut sandwiches = Vec::new();
            for mask in 1..(1u64 << d) {
                let mut v = BitRow2048::zero();
                v.words[0] = mask;
                let op = alg.ad_of_vector(&v)?;
                if op.is_square_zero() {
                    sandwiches.push(op);
                    if sandwiches.len() == MAX_DIM {
                        break;
                    }
                }
            }
            if sandwiches.len() < 2 {
                return Err(QuarantineError::InsufficientDerivedGraphVertices { count: sandwiches.len() });
            }
            let n = sandwiches.len();
            let mut g = BitGraph::new(n)?;
            for u in 0..n {
                for v in (u + 1)..n {
                    if sandwiches[u].mul(&sandwiches[v])?.is_square_zero()
                        && sandwiches[v].mul(&sandwiches[u])?.is_square_zero()
                    {
                        g.add_edge(u, v)?;
                    }
                }
            }
            Ok(g)
        }
    }
}

// ============================================================================
// UNIFIED CERTIFICATE, PURE-STD JSON SERIALIZER & ATOMIC CHECKPOINT BATCH I/O
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FutureAdjQrgCertificate {
    pub algebra_name: String,
    pub dim: usize,
    pub z2_total_pairs: usize,
    pub z2_chirality_count: usize,
    pub z2_sorted_degree_triples: Vec<(u16, u16, u16)>,
    pub env_deg2_input_count: usize,
    pub env_deg2_unique_count: usize,
    pub lemma23_nilpotent_a4_count: usize,
    pub lemma23_o_words_rejected: usize,
    pub lemma23_rank1_nilpotent_count: usize,
    pub khan_triples_scanned: usize,
    pub khan_persymmetric_blocks: usize,
    pub khan_delta0_nilpotent_blocks: usize,
    pub khan_delta1_semisimple_blocks: usize,
    pub khan_max_basis_minpoly_deg: usize,
    pub khan_has_strictly_nonderogatory_basis_ad: bool,
    pub qrg_adapter_label: &'static str,
    pub qrg_strictly_gl_invariant: bool,
    pub qrg_cert: MajidQrgCertificate,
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
            0x20..=0x7e => out.push(b as char),
            _ => out.push('?'),
        }
    }
    out
}

impl FutureAdjQrgCertificate {
    pub fn to_json_line(&self) -> String {
        let mut triples_buf = String::from("[");
        for (idx, &(o, i, s)) in self.z2_sorted_degree_triples.iter().enumerate() {
            if idx > 0 {
                triples_buf.push(',');
            }
            triples_buf.push_str(&format!("[{},{},{}]", o, i, s));
        }
        triples_buf.push(']');

        let q = &self.qrg_cert;
        let mut out = String::with_capacity(640);
        out.push('{');
        out.push_str(&format!(
            "\"algebra_name\":\"{}\",\"dim\":{},",
            json_escape_ascii(&self.algebra_name),
            self.dim
        ));
        out.push_str(&format!(
            "\"z2_total_pairs\":{},\"z2_chirality_count\":{},\"z2_sorted_degree_triples\":{},",
            self.z2_total_pairs, self.z2_chirality_count, triples_buf
        ));
        out.push_str(&format!(
            "\"env_deg2_input_count\":{},\"env_deg2_unique_count\":{},",
            self.env_deg2_input_count, self.env_deg2_unique_count
        ));
        out.push_str(&format!(
            "\"lemma23_nilpotent_a4_count\":{},\"lemma23_o_words_rejected\":{},\"lemma23_rank1_nilpotent_count\":{},",
            self.lemma23_nilpotent_a4_count,
            self.lemma23_o_words_rejected,
            self.lemma23_rank1_nilpotent_count
        ));
        out.push_str(&format!(
            "\"khan_triples_scanned\":{},\"khan_persymmetric_blocks\":{},\"khan_delta0_nilpotent_blocks\":{},\"khan_delta1_semisimple_blocks\":{},",
            self.khan_triples_scanned,
            self.khan_persymmetric_blocks,
            self.khan_delta0_nilpotent_blocks,
            self.khan_delta1_semisimple_blocks
        ));
        out.push_str(&format!(
            "\"khan_max_basis_minpoly_deg\":{},\"khan_has_strictly_nonderogatory_basis_ad\":{},",
            self.khan_max_basis_minpoly_deg, self.khan_has_strictly_nonderogatory_basis_ad
        ));
        out.push_str(&format!(
            "\"qrg_adapter_label\":\"{}\",\"qrg_strictly_gl_invariant\":{},",
            self.qrg_adapter_label, self.qrg_strictly_gl_invariant
        ));
        out.push_str(&format!(
            "\"qrg_n\":{},\"qrg_edges\":{},\"qrg_components\":{},\"qrg_is_connected\":{},",
            q.n, q.num_edges, q.connected_components, q.is_connected
        ));
        out.push_str(&format!(
            "\"qrg_is_eulerian\":{},\"qrg_is_co_eulerian\":{},\"qrg_a_sq_is_zero\":{},\"qrg_a_sq_is_identity\":{},",
            q.is_eulerian, q.is_co_eulerian, q.a_sq_is_zero, q.a_sq_is_identity
        ));
        out.push_str(&format!(
            "\"qrg_d_star\":{},\"qrg_d_full\":{},\"qrg_s_split\":{},",
            q.d_star, q.d_full, q.s_split
        ));
        out.push_str(&format!(
            "\"qrg_laplacian_rank\":{},\"qrg_l_sq_is_zero\":{},\"qrg_jordan_size1_blocks\":{},\"qrg_edge_bicycle_dim\":{},",
            q.laplacian_rank, q.l_sq_is_zero, q.jordan_size1_blocks, q.edge_bicycle_dim
        ));
        out.push_str(&format!(
            "\"qrg_is_flat_eulerian\":{},\"qrg_is_flat_co_eulerian\":{}",
            q.is_flat_eulerian, q.is_flat_co_eulerian
        ));
        out.push('}');
        out
    }
}

pub fn audit_lie_algebra_full(
    alg: &Char2LieAlgebra,
    max_khan_triples: usize,
) -> Result<FutureAdjQrgCertificate, QuarantineError> {
    alg.validate_lie_axioms()?;
    if alg.dim < 3 {
        return Err(QuarantineError::DimensionTooSmallForLemma23 { dim: alg.dim });
    }
    let z2_basis = compute_z2_adjoint_graph(alg)?;
    let (uniq_env, dedup_summary) = expand_and_dedup_envelope_deg2(alg)?;
    let z2_env = compute_z2_operator_table(&uniq_env)?;
    let lemma23 = probe_lemma23_rank1_nilpotents(&uniq_env, &z2_env)?;

    let khan_scan = scan_lie_persymmetric_3x3_blocks(alg, max_khan_triples)?;
    let mut max_minpoly_deg = 0usize;
    let mut has_strict_nonderog = false;
    for ad_i in &alg.ad_mats {
        let sieve = NonDerogatoryCentralizerSieve::build(ad_i, alg.dim)?;
        max_minpoly_deg = max_minpoly_deg.max(sieve.min_poly_degree);
        has_strict_nonderog |= sieve.is_strictly_non_derogatory;
    }

    let (qrg_label, qrg_gl_inv, qrg_graph) = if alg.dim <= 5 {
        let g = adapt_lie_to_bitgraph(
            alg,
            Some(&z2_basis),
            GraphAdapterMode::GlCanonicalProjectiveZ2 { max_dim: 5 },
        )?;
        ("gl_projective_z2", true, g)
    } else if alg.dim <= 10 {
        match adapt_lie_to_bitgraph(
            alg,
            Some(&z2_basis),
            GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim: 10 },
        ) {
            Ok(g) => ("gl_sandwich_cone_z2", true, g),
            Err(_) => (
                "symmetrized_basis_z2",
                false,
                adapt_lie_to_bitgraph(alg, Some(&z2_basis), GraphAdapterMode::SymmetrizedZ2MutualAnnihilation)?,
            ),
        }
    } else {
        (
            "symmetrized_basis_z2",
            false,
            adapt_lie_to_bitgraph(alg, Some(&z2_basis), GraphAdapterMode::SymmetrizedZ2MutualAnnihilation)?,
        )
    };
    let qrg_cert = qrg_graph.analyze()?;

    Ok(FutureAdjQrgCertificate {
        algebra_name: alg.name.clone(),
        dim: alg.dim,
        z2_total_pairs: z2_basis.total_square_zero_pairs,
        z2_chirality_count: z2_basis.chirality_count,
        z2_sorted_degree_triples: z2_basis.sorted_degree_triples,
        env_deg2_input_count: dedup_summary.input_generators,
        env_deg2_unique_count: dedup_summary.unique_generators,
        lemma23_nilpotent_a4_count: lemma23.nilpotent_a4_zero_count,
        lemma23_o_words_rejected: lemma23.rejected_by_o_words_mask,
        lemma23_rank1_nilpotent_count: lemma23.certified_rank1_nilpotent_indices.len(),
        khan_triples_scanned: khan_scan.triples_scanned,
        khan_persymmetric_blocks: khan_scan.non_zero_persymmetric_blocks,
        khan_delta0_nilpotent_blocks: khan_scan.delta_zero_nilpotent_blocks,
        khan_delta1_semisimple_blocks: khan_scan.delta_one_semisimple_blocks,
        khan_max_basis_minpoly_deg: max_minpoly_deg,
        khan_has_strictly_nonderogatory_basis_ad: has_strict_nonderog,
        qrg_adapter_label: qrg_label,
        qrg_strictly_gl_invariant: qrg_gl_inv,
        qrg_cert,
    })
}

/// Atomic `.tmp` + `flush()` + `sync_all()` + `fs::rename()` persistence.
pub fn atomic_write_bytes(target: &Path, payload: &[u8]) -> io::Result<()> {
    let mut tmp_os = target.as_os_str().to_owned();
    tmp_os.push(".tmp");
    let tmp_path = PathBuf::from(tmp_os);
    {
        let mut f = OpenOptions::new().create(true).write(true).truncate(true).open(&tmp_path)?;
        f.write_all(payload)?;
        f.flush()?;
        f.sync_all()?;
    }
    fs::rename(&tmp_path, target)?;
    if let Some(parent) = target.parent() {
        if !parent.as_os_str().is_empty() {
            if let Ok(dir_file) = File::open(parent) {
                let _ = dir_file.sync_all();
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchRunStats {
    pub resumed_from_idx: usize,
    pub newly_certified: usize,
    pub newly_quarantined: usize,
    pub final_next_idx: usize,
}

/// Crash-safe checkpoint/resume batch runner with isolated `QuarantineError` JSONL logging.
pub fn run_checkpointed_lie_audit_batch(
    candidates: &[Result<Char2LieAlgebra, QuarantineError>],
    max_khan_triples: usize,
    checkpoint_path: &Path,
    certified_jsonl_path: &Path,
    quarantine_jsonl_path: &Path,
) -> io::Result<BatchRunStats> {
    let mut start_idx = 0usize;
    if checkpoint_path.exists() {
        let reader = BufReader::new(File::open(checkpoint_path)?);
        for line in reader.lines().map_while(Result::ok) {
            if let Some(rest) = line.trim().strip_prefix("NEXT_IDX=") {
                if let Ok(parsed) = rest.trim().parse::<usize>() {
                    start_idx = parsed;
                }
            }
        }
    }
    let mut cert_file = OpenOptions::new().create(true).append(true).open(certified_jsonl_path)?;
    let mut quar_file = OpenOptions::new().create(true).append(true).open(quarantine_jsonl_path)?;
    let (mut newly_certified, mut newly_quarantined) = (0usize, 0usize);

    for (idx, item) in candidates.iter().enumerate().skip(start_idx) {
        let outcome = match item {
            Ok(alg) => audit_lie_algebra_full(alg, max_khan_triples),
            Err(pre_err) => Err(pre_err.clone()),
        };
        match outcome {
            Ok(cert) => {
                let mut line = cert.to_json_line();
                line.push('\n');
                cert_file.write_all(line.as_bytes())?;
                cert_file.flush()?;
                cert_file.sync_all()?;
                newly_certified += 1;
            }
            Err(err) => {
                let mut qline = String::from("{");
                qline.push_str(&format!(
                    "\"idx\":{},\"quarantine_reason\":\"{}\"",
                    idx,
                    json_escape_ascii(&err.to_string())
                ));
                qline.push_str("}\n");
                quar_file.write_all(qline.as_bytes())?;
                quar_file.flush()?;
                quar_file.sync_all()?;
                newly_quarantined += 1;
            }
        }
        let ckpt = format!(
            "NEXT_IDX={}\nNEW_CERTIFIED={}\nNEW_QUARANTINED={}\n",
            idx + 1,
            newly_certified,
            newly_quarantined
        );
        atomic_write_bytes(checkpoint_path, ckpt.as_bytes())?;
    }

    Ok(BatchRunStats {
        resumed_from_idx: start_idx,
        newly_certified,
        newly_quarantined,
        final_next_idx: candidates.len().max(start_idx),
    })
}

// ============================================================================
// EXHAUSTIVE UNIT TEST SUITE
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_entry1_w1_2_psl3_w1_4_and_chiral7() {
        let w12 = Char2LieAlgebra::w1_derived(2).expect("W(1;2)' valid");
        assert_eq!(w12.dim, 3);
        let z_w12 = compute_z2_adjoint_graph(&w12).unwrap();
        assert_eq!(z_w12.total_square_zero_pairs, 6);
        assert_eq!(z_w12.chirality_count, 0);
        assert_eq!(z_w12.sorted_degree_triples, vec![(2, 2, 2), (2, 2, 2), (2, 2, 2)]);
        for op in &w12.ad_mats {
            assert_eq!(op.is_square_zero(), op.is_square_zero_via_right_kernel_cols());
        }
        let (env_w12, dedup_w12) = expand_and_dedup_envelope_deg2(&w12).unwrap();
        assert_eq!(dedup_w12.input_generators, 12);
        assert_eq!(dedup_w12.unique_generators, 11);
        assert_eq!(dedup_w12.duplicates_eliminated, 1);
        let z_env_w12 = compute_z2_operator_table(&env_w12).unwrap();
        assert_eq!(z_env_w12.chirality_count, 8);
        let l23_w12 = probe_lemma23_rank1_nilpotents(&env_w12, &z_env_w12).unwrap();
        assert_eq!(l23_w12.certified_rank1_nilpotent_indices.len(), 6);

        let psl3 = Char2LieAlgebra::psl3_f2().expect("psl_3(F_2) valid");
        let z_psl3 = compute_z2_adjoint_graph(&psl3).unwrap();
        assert_eq!(z_psl3.total_square_zero_pairs, 42);
        assert_eq!(z_psl3.chirality_count, 0);
        assert_eq!(
            z_psl3.sorted_degree_triples,
            vec![(5, 5, 5), (5, 5, 5), (5, 5, 5), (5, 5, 5), (5, 5, 5), (5, 5, 5), (6, 6, 6), (6, 6, 6)]
        );
        let (env_psl3, dedup_psl3) = expand_and_dedup_envelope_deg2(&psl3).unwrap();
        assert_eq!((dedup_psl3.input_generators, dedup_psl3.unique_generators), (66, 53));
        let z_env_psl3 = compute_z2_operator_table(&env_psl3).unwrap();
        assert_eq!(z_env_psl3.chirality_count, 176);
        let l23_psl3 = probe_lemma23_rank1_nilpotents(&env_psl3, &z_env_psl3).unwrap();
        assert_eq!(l23_psl3.certified_rank1_nilpotent_indices.len(), 0);
        assert!(l23_psl3.rejected_by_o_words_mask > 0);

        let w14 = Char2LieAlgebra::w1_derived(4).expect("W(1;4)' valid");
        assert_eq!(w14.dim, 15);
        let z_w14 = compute_z2_adjoint_graph(&w14).unwrap();
        assert_eq!((z_w14.total_square_zero_pairs, z_w14.chirality_count), (217, 0));
        assert_eq!(z_w14.sorted_degree_triples[0], (11, 11, 11));
        assert_eq!(z_w14.sorted_degree_triples[1], (14, 14, 14));
        assert_eq!(z_w14.sorted_degree_triples[5], (15, 15, 15));
        let (env_w14, dedup_w14) = expand_and_dedup_envelope_deg2(&w14).unwrap();
        assert_eq!((dedup_w14.input_generators, dedup_w14.unique_generators), (132, 47));
        let z_env_w14 = compute_z2_operator_table(&env_w14).unwrap();
        assert_eq!(z_env_w14.chirality_count, 4);
        let l23_w14 = probe_lemma23_rank1_nilpotents(&env_w14, &z_env_w14).unwrap();
        assert_eq!(l23_w14.certified_rank1_nilpotent_indices.len(), 3);

        let ch7 = Char2LieAlgebra::chiral7_semidirect().unwrap();
        let z_ch7 = compute_z2_adjoint_graph(&ch7).unwrap();
        assert_eq!((z_ch7.total_square_zero_pairs, z_ch7.chirality_count), (47, 2));
        assert_eq!((z_ch7.z2_rows.get(3, 4), z_ch7.z2_rows.get(4, 3)), (1, 0));
    }

    #[test]
    fn test_entry2_khan_persymmetric_artin_schreier_and_centralizer() {
        for bits in 0u8..8u8 {
            let (delta, eps, eps_p) = (bits & 1, (bits >> 1) & 1, (bits >> 2) & 1);
            let blk = Persymmetric3x3Block::from_params(delta, eps, eps_p);
            let cert = blk.audit_cube_sieve().unwrap();
            assert!(cert.cube_identity_holds);
            if delta == 0 {
                assert!(cert.is_nilpotent_cube_zero && cert.rank_d2 <= 1);
            } else {
                assert!(cert.is_2_semisimple_step);
            }
            let expected_span = if bits == 0 { 1 } else if bits == 1 { 2 } else { 3 };
            assert_eq!(cert.power_span_dim, expected_span);

            if bits != 0 {
                let d2 = mul_3x3_f2(&blk.mat, &blk.mat);
                let i3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
                for w_bits in 0u8..64u8 {
                    let (p, q, qp, r, rp, s) = (
                        w_bits & 1,
                        (w_bits >> 1) & 1,
                        (w_bits >> 2) & 1,
                        (w_bits >> 3) & 1,
                        (w_bits >> 4) & 1,
                        (w_bits >> 5) & 1,
                    );
                    let w_mat = [[p, q, r], [qp, s, q], [rp, qp, p]];
                    let mut in_span = false;
                    for a in 0u8..2u8 {
                        for g in 0u8..2u8 {
                            let mut cand = [[0u8; 3]; 3];
                            for rr in 0..3 {
                                for cc in 0..3 {
                                    cand[rr][cc] = (a & i3[rr][cc]) ^ (g & d2[rr][cc]);
                                }
                            }
                            in_span |= cand == w_mat;
                        }
                    }
                    assert_eq!(is_persymmetric_in_span_i_d2(&w_mat, &cert), in_span);
                }
            }
        }

        let ta = Toeplitz3F2::new(1, 0, 1, 1, 0);
        let tc = Toeplitz3F2::new(0, 1, 1, 0, 1);
        assert!(ta.commutator_with(&tc).audit_cube_sieve().unwrap().cube_identity_holds);

        let as_split = audit_two_lane_quadratic_generator(1, 0).unwrap();
        assert!(as_split.verified_orthogonal_split);
        assert!(matches!(
            audit_two_lane_quadratic_generator(0, 1),
            Err(QuarantineError::DualNumberNilpotentTrap { .. })
        ));
        assert!(matches!(
            audit_two_lane_quadratic_generator(1, 1),
            Err(QuarantineError::IrreducibleQuadraticFieldExtension)
        ));

        let mut trap_j = BitMat2048::identity(3).unwrap();
        trap_j.set(0, 2, 1);
        assert!(matches!(
            split_operator_artin_schreier(&trap_j),
            Err(QuarantineError::DualNumberNilpotentTrap { .. })
        ));
        let mut idem_j = BitMat2048::zero(3).unwrap();
        idem_j.set(0, 0, 1);
        idem_j.set(2, 2, 1);
        let (ep, em) = split_operator_artin_schreier(&idem_j).unwrap();
        assert_eq!(ep.mul(&ep).unwrap(), ep);
        assert_eq!(em.mul(&em).unwrap(), em);
        assert!(ep.mul(&em).unwrap().is_zero());
        assert_eq!(ep.add_xor(&em).unwrap(), BitMat2048::identity(3).unwrap());

        let w14 = Char2LieAlgebra::w1_derived(4).unwrap();
        let d_reg = &w14.ad_mats[0];
        let c_sieve = NonDerogatoryCentralizerSieve::build(d_reg, 15).unwrap();
        assert_eq!(c_sieve.min_poly_degree, 15);
        assert!(c_sieve.is_strictly_non_derogatory);
        let poly_cand = BitMat2048::identity(15).unwrap().add_xor(&d_reg.mul(d_reg).unwrap()).unwrap();
        assert!(c_sieve.in_polynomial_span(&poly_cand).unwrap());
        assert!(!c_sieve.in_polynomial_span(&w14.ad_mats[1]).unwrap());
    }

    #[test]
    fn test_entry7_majid_c4_vs_k4_k3_q3_demorgan_and_gl_invariance() {
        let c4 = BitGraph::cycle(4).unwrap();
        let cert_c4 = c4.analyze().unwrap();
        assert!(cert_c4.is_connected && cert_c4.is_eulerian && cert_c4.is_co_eulerian);
        assert!(cert_c4.a_sq_is_zero && !cert_c4.a_sq_is_identity);
        assert_eq!((cert_c4.d_star, cert_c4.d_full, cert_c4.s_split), (0, 0, 0));
        assert_eq!((cert_c4.laplacian_rank, cert_c4.jordan_size1_blocks, cert_c4.edge_bicycle_dim), (2, 0, 1));
        assert!(cert_c4.is_flat_eulerian && cert_c4.is_flat_co_eulerian);

        let k4 = BitGraph::complete(4).unwrap();
        let cert_k4 = k4.analyze().unwrap();
        assert!(cert_k4.is_connected && !cert_k4.is_eulerian && cert_k4.is_co_eulerian);
        assert!(!cert_k4.a_sq_is_zero && cert_k4.a_sq_is_identity);
        assert_eq!((cert_k4.d_star, cert_k4.d_full, cert_k4.s_split), (1, 1, 0));
        assert_eq!((cert_k4.laplacian_rank, cert_k4.jordan_size1_blocks, cert_k4.edge_bicycle_dim), (1, 2, 2));
        assert!(!cert_k4.is_flat_eulerian && cert_k4.is_flat_co_eulerian);

        // Even-order De Morgan duality (Cor 3.12): K_4 (A^2 = I) <-> K_4_bar (A^2 = 0),
        // and C_4 (A^2 = 0) <-> C_4_bar = 2 * K_2 (A^2 = I).
        let cert_k4_bar = k4.demorgan_complement().unwrap().analyze().unwrap();
        assert!(cert_k4_bar.a_sq_is_zero && !cert_k4_bar.a_sq_is_identity);
        let cert_c4_bar = c4.demorgan_complement().unwrap().analyze().unwrap();
        assert!(cert_c4_bar.a_sq_is_identity && !cert_c4_bar.a_sq_is_zero);

        let cert_k3 = BitGraph::complete(3).unwrap().analyze().unwrap();
        assert!(cert_k3.is_eulerian && !cert_k3.is_co_eulerian);
        assert_eq!((cert_k3.d_star, cert_k3.d_full, cert_k3.s_split), (1, 2, 1));
        assert_eq!((cert_k3.laplacian_rank, cert_k3.edge_bicycle_dim), (2, 0));
        assert!(cert_k3.is_flat_eulerian && !cert_k3.is_flat_co_eulerian);

        let cert_q3 = BitGraph::hypercube(3).unwrap().analyze().unwrap();
        assert_eq!((cert_q3.n, cert_q3.num_edges), (8, 12));
        assert!(!cert_q3.is_eulerian && cert_q3.is_co_eulerian && cert_q3.a_sq_is_identity);
        assert_eq!((cert_q3.d_star, cert_q3.d_full, cert_q3.s_split), (0, 0, 0));
        assert_eq!((cert_q3.laplacian_rank, cert_q3.jordan_size1_blocks, cert_q3.edge_bicycle_dim), (4, 0, 3));
        assert!(!cert_q3.is_flat_eulerian && cert_q3.is_flat_co_eulerian);

        let psl3 = Char2LieAlgebra::psl3_f2().unwrap();
        let mut s8 = BitMat2048::identity(8).unwrap();
        s8.set(0, 6, 1);
        s8.set(2, 7, 1);
        s8.set(1, 3, 1);
        let psl3_sheared = psl3.apply_basis_change(&s8, &s8, "psl_3_sheared").unwrap();

        let g_raw_std = adapt_lie_to_bitgraph(&psl3, None, GraphAdapterMode::CanonicalRootGridCommutation).unwrap();
        let g_raw_shr = adapt_lie_to_bitgraph(&psl3_sheared, None, GraphAdapterMode::CanonicalRootGridCommutation).unwrap();
        assert_eq!(g_raw_std.analyze().unwrap().num_edges, 17);
        assert_eq!(g_raw_shr.analyze().unwrap().num_edges, 22);

        let c_sand_std = adapt_lie_to_bitgraph(&psl3, None, GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim: 8 })
            .unwrap()
            .analyze()
            .unwrap();
        let c_sand_shr = adapt_lie_to_bitgraph(&psl3_sheared, None, GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim: 8 })
            .unwrap()
            .analyze()
            .unwrap();
        assert_eq!(c_sand_std, c_sand_shr);
        assert_eq!((c_sand_std.n, c_sand_std.num_edges), (21, 42));
        assert!(c_sand_std.is_eulerian);
        assert_eq!((c_sand_std.d_star, c_sand_std.d_full, c_sand_std.s_split), (14, 28, 14));
        assert_eq!(c_sand_std.edge_bicycle_dim, 8);
    }

    #[test]
    fn test_checkpoint_resume_and_quarantine_persistence() {
        let dir = std::env::temp_dir().join("char2_future_adj_qrg_sieve_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let (ckpt, cert_p, quar_p) = (dir.join("batch.ckpt"), dir.join("certified.jsonl"), dir.join("quarantine.jsonl"));

        let cands = vec![
            Char2LieAlgebra::w1_derived(2),
            Err(QuarantineError::DualNumberNilpotentTrap { description: "synthetic j^2 = 1 trap" }),
            Char2LieAlgebra::psl3_f2(),
        ];

        let stats1 = run_checkpointed_lie_audit_batch(&cands[..2], 32, &ckpt, &cert_p, &quar_p).unwrap();
        assert_eq!((stats1.resumed_from_idx, stats1.newly_certified, stats1.newly_quarantined, stats1.final_next_idx), (0, 1, 1, 2));

        let stats2 = run_checkpointed_lie_audit_batch(&cands, 32, &ckpt, &cert_p, &quar_p).unwrap();
        assert_eq!((stats2.resumed_from_idx, stats2.newly_certified, stats2.newly_quarantined, stats2.final_next_idx), (2, 1, 0, 3));

        let _ = fs::remove_dir_all(&dir);
    }
}

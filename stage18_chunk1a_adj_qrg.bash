#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 1 (Entries 1, 2-Khan, 7-Majid) -- Part A
# Pure `python3 << 'EOF'` chunk installer -- 100% of math/DB logic is pure Rust.
# Usage on stevec@steve-imac131 (/home/stevec/rust_projects/char2_lie_hunter):
#   bash stage18_chunk1a_adj_qrg.sh
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse
import hashlib
import os
import sys
from pathlib import Path

REL_TARGET = "src/future_adj_qrg_sieve.rs"
MODE = "write_part_a"
EXPECTED_FULL_SHA256 = ""

RUST_CHUNK = r'''//! `src/future_adj_qrg_sieve.rs`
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
'''

def resolve_root(arg_root: str) -> Path:
    cand = Path(arg_root).resolve()
    if (cand / "Cargo.toml").exists():
        return cand
    host_default = Path("/home/stevec/rust_projects/char2_lie_hunter")
    if arg_root == "." and (host_default / "Cargo.toml").exists():
        return host_default
    return cand

def fsync_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.tmp_{os.getpid()}")
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--project-root", default=".", help="Path to char2_lie_hunter")
    args, _ = ap.parse_known_args()
    root = resolve_root(args.project_root)
    target = root / REL_TARGET

    clean_chunk = RUST_CHUNK.replace("\u00a0", " ")
    raw_bytes = clean_chunk.encode("ascii")

    if MODE == "write_part_a":
        part_a_path = target.with_name(target.name + ".part_a")
        fsync_write_bytes(part_a_path, raw_bytes)
        print(f"[CHUNK OK] Wrote Part A -> {part_a_path} ({len(raw_bytes)} ASCII bytes)")
    elif MODE == "append_part_b":
        part_a_path = target.with_name(target.name + ".part_a")
        if not part_a_path.exists():
            raise FileNotFoundError(f"Missing {part_a_path} -- run Part A chunk first!")
        combined = part_a_path.read_bytes() + raw_bytes
        got_sha = hashlib.sha256(combined).hexdigest()
        if EXPECTED_FULL_SHA256 and got_sha != EXPECTED_FULL_SHA256:
            raise RuntimeError(f"SHA-256 mismatch on {target}: got {got_sha}, expected {EXPECTED_FULL_SHA256}")
        fsync_write_bytes(target, combined)
        part_a_path.unlink(missing_ok=True)
        print(f"[MODULE COMPLETE] Assembled & SHA-256 verified {target} ({len(combined)} bytes, sha256={got_sha[:16]}...)")

if __name__ == "__main__":
    main()
EOF
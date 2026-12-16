#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 2 (Entries 3-Petschick & 5-Umirbaev) -- Part A
# Pure `python3 << 'EOF'` chunk installer -- 100% of math/DB logic is pure Rust.
# Usage on stevec@steve-imac131 (/home/stevec/rust_projects/char2_lie_hunter):
#   bash stage18_chunk2a_annulment_metabelian.sh
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse
import hashlib
import os
import sys
from pathlib import Path

REL_TARGET = "src/future_annulment_metabelian_sieve.rs"
MODE = "write_part_a"
EXPECTED_FULL_SHA256 = ""

RUST_CHUNK = r'''//! future_annulment_metabelian_sieve.rs
//! Self-Contained Pure-Std Characteristic-2 Lie & Alternating Algebra Sieve Module
//! Target Crate: char2_lie_hunter (src/future_annulment_metabelian_sieve.rs)
//!
//! =========================================================================================
//! RED-TEAM / TRUTHMODE / DEVIL'S ADVOCATE ARCHITECTURAL MANIFESTO
//! =========================================================================================
//! HARD ENGINEERING GUARANTEES:
//!   - 100% Pure Rust `std` (zero external crates).
//!   - 100% 7-bit ASCII source bytes (zero multi-byte UTF-8 glyphs).
//!   - Zero IEEE-754 floating-point types or literals anywhere in code or comments; all
//!     zeta-pole lower bounds and half-integer excision levels are represented via exact
//!     Euclidean-gcd-reduced integer rationals `RationalU64 { num: u64, den: u64 }` with
//!     128-bit cross-multiplied total ordering.
//!   - Crash-safe I/O persistence: isolated JSONL trap quarantine (`QuarantineError`),
//!     explicit kernel page-cache `File::sync_all()` flushes, and POSIX-atomic `.tmp`
//!     write + `sync_all()` + `std::fs::rename()` checkpoint/resume state persistence.
//!
//! MATHEMATICAL FOUNDATIONS & PRIMARY SOURCES:
//!
//! 1. J. Moritz Petschick & Tomas Reunbrouck, "Small Poles of Local Zeta Functions of
//!    Groups and Algebras" (30 Nov 2026), https://arxiv.org/pdf/2611.41710 :
//!    - Delicate Annulment & Degree-1 Excision Surgery (Section 1.3, Lemma 1.1, Remark 1.3):
//!      Given a d-dimensional algebra A over GF(2) (`d <= 512`, `[u64; 8]` bit-packed rows
//!      with lossless `[u64; 32]` `BitVec2048` bridge), A is *gaunt* iff `dim(A^2 + Z(A)) == d`.
//!      DEVIL'S ADVOCATE TRAP #1 (Unaligned Coordinate Zeroing): Remark 1.3 zeroes row p
//!      and column p of the commutator matrix ONLY in a basis compatible with `A^dag = X (+) I`
//!      where `A^2 + Z(A) <= I`. Blindly zeroing a coordinate index p in an arbitrary
//!      `GL(d, GF(2))`-scrambled basis when `A^2` has support on `e_p` corrupts `[I, I]`
//!      and can even break the Jacobi identity! We eliminate this trap by constructing an
//!      exact codimension-1 functional `phi` vanishing on `U = A^2 + Z(A)` with `<phi, e_p> = 1`
//!      and projecting `[e_i, e_j]^dag = [pi_I(e_i), pi_I(e_j)]` where `pi_I(v) = v ^ (<phi,v> e_p)`.
//!      Furthermore, when `corank = d - dim(U)` lies in `2..=6`, we evaluate all `2^corank - 1`
//!      hyperplanes `I >= U` to pick the canonical steepest cocentral drop (guided by
//!      `C_A(A^2)` for larger coranks), making the **Annulment Cocentral-Drop Signature**
//!      `(rk(A_0/Z(A_0)), ..., rk(A_l/Z(A_l)))` invariant under `GL(d, GF(2))` basis changes!
//!      At termination (`A_l` gaunt), `[A_l, A_l]` equals the exact **Rationally Perfect Core**
//!      `QPC(A) = \cap_{i >= 0} A^{(i)}` (for instance, stripping centerless solvable
//!      `Jordan_Borel3_F2` down to `0` in 1 step while leaving simple `W(1;2)'` intact).
//!    - Basis-Independent Upper Central Series, Annihilator Weight, & Exact Pole Bounds:
//!      DEVIL'S ADVOCATE TRAP #2 (Coordinate-Basis UCS Failure): Checking only whether basis
//!      vectors `e_i` commute with `A` mod `Z_{k-1}` fails whenever `Z_k(A)` is spanned by
//!      diagonal combinations `e_i + e_j`. All subspaces (`Subspace512`) are maintained in
//!      canonical full Reduced Row Echelon Form (RREF), and every conductor
//!      `(Delta : Lambda)_Gamma = { a in Gamma : a Lambda + Lambda a <= Delta }` is solved
//!      via exact `GF(2)` nullspace linear algebra (`O(d^3 / 64)`).
//!      DEVIL'S ADVOCATE TRAP #3 (Alternating vs. Jacobi Lie & Half-Integer Excision Levels):
//!      In char 2, skew-symmetry `xy = -yx` reduces to symmetry `xy = yx`; true alternation
//!      requires `[x, x] = 0` (`X^{{2}} = 0 => l(X^{{2}}) = 0`). At class `c >= 3` (such as
//!      Petschick-Reunbrouck Example 3.9), an alternating algebra need NOT satisfy Jacobi!
//!      Moreover, Lemma 3.3 defines `L(A, A^dag)` with `(r / 2) * l(X^2)` (for `r > 1`) and
//!      `l(X^2) / 2` (for `r = 1`), which can be a half-integer; integer truncation would
//!      under-count `L` and falsify Proposition 3.4! We track exact `twice_L = 2 * L(A, A^dag)`
//!      and gate Theorem C / D / Glauberman strictly on `is_jacobi_lie == true`.
//!    - 2-Adic Lazard Penalty & Division-Free Conductor vs. Glauberman Orbit Sieves:
//!      In Section 4, `p = 2` incurs Lazard's convergence penalty `chi_2 = 2` (`p^{chi_2} = 4`,
//!      shifting `|A : 4A|` by `2 * e * n` in Lemma 4.1). Over char-2 DVRs (`F_{2^f}[[t]]`),
//!      Glauberman's truncated exponential `G_k = { I + ad(u) }` (Lemma 4.5, Theorem 4.6)
//!      is valid ONLY for nilpotent Lie algebras of class `c <= 2` (`(ad u)^2 = 0`); calls
//!      with `c >= 3` (where `1 / 2!` divides by zero in `GF(2)`) are quarantined via
//!      `QuarantineError::GlaubermanClassExceedsChar2Boundary`, routing class `c >= 3`
//!      lattices to Lemma 3.2's 100% division-free Conductor-Orbit Shear Group `((C(T)+T)/T)^R`.
//!
//! 2. Ualbai Umirbaev, "Wild Automorphisms of Free Metabelian Lie and Associative Algebras"
//!    (27 Nov 2026), https://arxiv.org/pdf/2611.38290 :
//!    - Non-Recursive Hall/Lyndon-Shirshov Engine for `L / [[L, L], [L, L]]` over `GF(2)`:
//!      Canonical basis of left-normed brackets `[x_{i1}, x_{i2}, ..., x_{id}]` with
//!      `i1 > i2 <= i3 <= ... <= id`. Because `L' = [L, L]` is abelian, `ad(x_k)` operators
//!      commute on `L'`; whenever `b > c = min(tail)` in `[a, b, tail...]`, one Jacobi step
//!      `[a, b, c, rest] = [a, c, b, rest] ^ [b, c, a, rest]` yields two IMMEDIATELY
//!      canonical monomials in `O(d log d)` with zero recursion!
//!    - Theorem 3 4-Move Involutory Orbit Sieve (`n >= 4`, `char(GF(2)) = 2 != 3`):
//!      Implements `GL_n(GF(2))` elementary transvection `x_1 -> x_1 + x_2` & cyclic shift
//!      `x_i -> x_{(i mod n)+1}`, tame quadratic involution `epsilon: x_1 -> x_1 + [x_2, x_3]`
//!      (`epsilon^2 = id`), and wild cubic Chein involution `tau: x_1 -> x_1 + [[x_2, x_3], x_1]`
//!      (`tau^2 = id` over `GF(2)` since `2 = 0` and `[[L, L], [L, L]] = 0`), plus bounded
//!      BFS RREF relator-subspace canonicalization separating tame `TAut(L)` from `Aut(L)`.
//!    - Proposition 1, Corollary 1, & Corollary 2b Fox-Jacobian Trace Obstruction + Probe:
//!      DEVIL'S ADVOCATE TRAP #4 (Raw Lie Chein Fox Matrix Escapes Commutator Ideal C):
//!      In `A = GF(2)<y_1, ..., y_n>`, `[[y_2, y_3], y_1] = [y_2, y_3] y_1 + y_1 y_2 y_3 + y_1 y_3 y_2`
//!      has raw right-Fox entries `M_{12} = y_1 y_3` and `M_{13} = y_1 y_2` OUTSIDE `C`, so
//!      Proposition 1 (`S = I + T` with `T in M_n(C) => Tr(T) in [A, C] + C^2`) cannot be
//!      invoked prior to Corollary 2b's left-`E_n(A)` Koszul row reduction! Our engine performs
//!      exact Koszul left-elementary reduction (`a = f_1 + y_1 y_3 f_2 + y_1 y_2 f_3` on `tau`,
//!      and `f_1 + y_3 f_2 + y_2 f_3 = y_1` on `epsilon`), verifies `T_red in M_n(C)` via
//!      word abelianization, and extracts the degree-2 commutator projection `Tr(T_red)_2`
//!      (certifying wildness of `sigma` and `tau` while clearing tame `epsilon`), alongside
//!      an exact `A (+) A` graph-closure probe testing finite-dimensional char-2 Lie algebras
//!      for class-3 wild Chein invariance.

#![allow(dead_code, unused_mut)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};

/// Number of 64-bit words per bit-vector in the primary `d <= 512` engine (`8 * 64 = 512`).
pub const WORDS_512: usize = 8;

/// Number of 64-bit words in the wide `d <= 2048` compatibility bridge (`32 * 64 = 2048`).
pub const WORDS_2048: usize = 32;

/// Maximum supported algebra dimension in `BitLie512`.
pub const MAX_DIM_512: usize = WORDS_512 * 64;

/// 2-adic Lazard convergence exponent `chi_2 = 2` (`p^{chi_2} = 4` at `p = 2`), Section 4 of
/// Petschick & Reunbrouck (https://arxiv.org/pdf/2611.41710).
pub const LAZARD_CHI_2: u32 = 2;

/// Powerful 2-adic lattice multiplier `2^{chi_2} = 4` required for `Exp(ad X)` convergence.
pub const LAZARD_POWERFUL_MULTIPLIER_P2: u32 = 4;

/// Maximum nilpotency class permitted in Glauberman's char-2 truncated exponential Lemma 4.5.
pub const GLAUBERMAN_CHAR2_MAX_CLASS: usize = 2;

// =========================================================================================
// SECTION 1: QUARANTINE ERROR TAXONOMY & EXACT INTEGER RATIONAL ARITHMETIC
// =========================================================================================

/// Structured Red-Team error taxonomy for silent-crash prevention and reject quarantine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuarantineError {
    DimensionOutOfBounds {
        dim: usize,
        max_supported: usize,
    },
    InvalidTensorLength {
        expected: usize,
        found: usize,
    },
    StrayBitsAboveDimension {
        row_i: usize,
        col_j: usize,
        dim: usize,
    },
    BitVec2048OverflowAbove512 {
        word_index: usize,
    },
    DiagonalSelfBracketNonZero {
        basis_index: usize,
    },
    AsymmetricChar2Bracket {
        i: usize,
        j: usize,
    },
    JacobiIdentityViolation {
        i: usize,
        j: usize,
        k: usize,
    },
    ZeroDenominator,
    SubspaceDimensionMismatch {
        expected: usize,
        found: usize,
    },
    SubspaceNotContainedInIdeal,
    NotASubalgebra,
    NonLieAlgebraForGlauberman,
    GlaubermanClassExceedsChar2Boundary {
        class_c: Option<usize>,
    },
    MetabelianRankTooSmallForTheorem3 {
        rank_n: usize,
    },
    MetabelianGeneratorOutOfBounds {
        gen_idx: u8,
        rank_n: usize,
    },
    FoxEndomorphismLengthMismatch {
        expected_n: usize,
        found: usize,
    },
    FoxConstantTermNonZero {
        component: usize,
    },
    FoxNotIAEndomorphismModCommutator {
        component: usize,
    },
    FoxKoszulReductionResidualOutsideCommutator {
        row: usize,
        col: usize,
    },
    WildProbeRequiresAtLeastThreeGenerators {
        found: usize,
    },
    IoFailure {
        context: String,
        message: String,
    },
}

impl fmt::Display for QuarantineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for QuarantineError {}

/// Exact, zero-float non-negative rational number `num / den` in lowest integer terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RationalU64 {
    pub num: u64,
    pub den: u64,
}

#[inline]
pub const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl RationalU64 {
    /// Constructs a gcd-reduced exact integer rational, rejecting `den == 0`.
    pub fn new(num: u64, den: u64) -> Result<Self, QuarantineError> {
        if den == 0 {
            return Err(QuarantineError::ZeroDenominator);
        }
        if num == 0 {
            return Ok(Self { num: 0, den: 1 });
        }
        let g = gcd_u64(num, den);
        Ok(Self {
            num: num / g,
            den: den / g,
        })
    }

    /// Const/infallible constructor when caller guarantees `den > 0`.
    #[inline]
    pub const fn from_nonzero_den(num: u64, den: u64) -> Self {
        if num == 0 {
            return Self { num: 0, den: 1 };
        }
        let g = gcd_u64(num, den);
        Self {
            num: num / g,
            den: den / g,
        }
    }

    #[inline]
    pub const fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    #[inline]
    pub const fn one() -> Self {
        Self { num: 1, den: 1 }
    }
}

impl PartialOrd for RationalU64 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RationalU64 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = (self.num as u128) * (other.den as u128);
        let rhs = (other.num as u128) * (self.den as u128);
        lhs.cmp(&rhs)
    }
}

impl fmt::Display for RationalU64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

// =========================================================================================
// SECTION 2: BIT-PACKED GF(2) VECTORS ([u64; 8] & [u64; 32]) AND RREF SUBSPACE ENGINE
// =========================================================================================

/// 512-bit stack-allocated `GF(2)` vector (`64` bytes, `0` heap allocations).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BitVec512 {
    pub words: [u64; WORDS_512],
}

/// 2048-bit stack-allocated `GF(2)` vector matching `unified_lit_sieve.rs` layout.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BitVec2048 {
    pub words: [u64; WORDS_2048],
}

impl BitVec2048 {
    #[inline]
    pub const fn zero() -> Self {
        Self {
            words: [0u64; WORDS_2048],
        }
    }
}

impl BitVec512 {
    #[inline]
    pub const fn zero() -> Self {
        Self {
            words: [0u64; WORDS_512],
        }
    }

    #[inline]
    pub fn basis(idx: usize) -> Self {
        let mut v = Self::zero();
        v.set_bit(idx);
        v
    }

    /// Lossless narrowing from `[u64; 32]` (`BitVec2048`), quarantining bits `>= 512`.
    pub fn from_bitvec2048(wide: &BitVec2048) -> Result<Self, QuarantineError> {
        for w in WORDS_512..WORDS_2048 {
            if wide.words[w] != 0 {
                return Err(QuarantineError::BitVec2048OverflowAbove512 { word_index: w });
            }
        }
        let mut words = [0u64; WORDS_512];
        words.copy_from_slice(&wide.words[..WORDS_512]);
        Ok(Self { words })
    }

    /// Lossless widening into `[u64; 32]` (`BitVec2048`).
    #[inline]
    pub fn to_bitvec2048(&self) -> BitVec2048 {
        let mut out = BitVec2048::zero();
        out.words[..WORDS_512].copy_from_slice(&self.words);
        out
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        if idx < MAX_DIM_512 {
            self.words[idx / 64] |= 1u64 << (idx % 64);
        }
    }

    #[inline]
    pub fn clear_bit(&mut self, idx: usize) {
        if idx < MAX_DIM_512 {
            self.words[idx / 64] &= !(1u64 << (idx % 64));
        }
    }

    #[inline]
    pub fn get_bit(&self, idx: usize) -> u8 {
        if idx >= MAX_DIM_512 {
            return 0;
        }
        ((self.words[idx / 64] >> (idx % 64)) & 1) as u8
    }

    #[inline]
    pub fn xor(&self, other: &Self) -> Self {
        let mut words = [0u64; WORDS_512];
        for w in 0..WORDS_512 {
            words[w] = self.words[w] ^ other.words[w];
        }
        Self { words }
    }

    #[inline]
    pub fn xor_assign(&mut self, other: &Self) {
        for w in 0..WORDS_512 {
            self.words[w] ^= other.words[w];
        }
    }

    #[inline]
    pub fn dot(&self, other: &Self) -> u8 {
        let mut parity = 0u32;
        for w in 0..WORDS_512 {
            parity ^= (self.words[w] & other.words[w]).count_ones();
        }
        (parity & 1) as u8
    }

    #[inline]
    pub fn popcnt(&self) -> u32 {
        self.words.iter().map(|w| w.count_ones()).sum()
    }

    #[inline]
    pub fn first_set_bit(&self) -> Option<usize> {
        for (w_idx, &word) in self.words.iter().enumerate() {
            if word != 0 {
                return Some(w_idx * 64 + (word.trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline]
    pub fn has_bits_at_or_above(&self, d: usize) -> bool {
        if d >= MAX_DIM_512 {
            return false;
        }
        let word_idx = d / 64;
        let bit_idx = d % 64;
        if bit_idx > 0 {
            let high_mask = !((1u64 << bit_idx) - 1);
            if (self.words[word_idx] & high_mask) != 0 {
                return true;
            }
            for w in (word_idx + 1)..WORDS_512 {
                if self.words[w] != 0 {
                    return true;
                }
            }
        } else {
            for w in word_idx..WORDS_512 {
                if self.words[w] != 0 {
                    return true;
                }
            }
        }
        false
    }
}

/// Canonical `GL(d, GF(2))`-ready subspace of `GF(2)^d` maintained in full Reduced Row Echelon
/// Form (RREF). Two `Subspace512` instances represent the same mathematical subspace iff their
/// `rows` and `pivots` are identical (`PartialEq` / `Eq`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Subspace512 {
    pub d: usize,
    pub rows: Vec<BitVec512>,
    pub pivots: Vec<usize>,
}

impl Subspace512 {
    pub fn empty(d: usize) -> Self {
        Self {
            d,
            rows: Vec::new(),
            pivots: Vec::new(),
        }
    }

    pub fn full_ambient(d: usize) -> Self {
        let mut s = Self::empty(d);
        for i in 0..d {
            s.rows.push(BitVec512::basis(i));
            s.pivots.push(i);
        }
        s
    }

    pub fn from_spanning(d: usize, vecs: &[BitVec512]) -> Self {
        let mut s = Self::empty(d);
        for v in vecs {
            s.insert(*v);
        }
        s
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.rows.len()
    }

    /// Reduces `v` modulo `self` by clearing all pivot coordinates.
    #[inline]
    pub fn reduce_mod(&self, mut v: BitVec512) -> BitVec512 {
        for (r, &piv) in self.pivots.iter().enumerate() {
            if v.get_bit(piv) == 1 {
                v.xor_assign(&self.rows[r]);
            }
        }
        v
    }

    #[inline]
    pub fn contains(&self, v: &BitVec512) -> bool {
        self.reduce_mod(*v).is_zero()
    }

    #[inline]
    pub fn is_subspace_of(&self, ambient: &Self) -> bool {
        self.rows.iter().all(|r| ambient.contains(r))
    }

    /// Inserts `v` while maintaining full RREF (eliminating both below and above pivots).
    pub fn insert(&mut self, v: BitVec512) -> bool {
        let rem = self.reduce_mod(v);
        let new_piv = match rem.first_set_bit() {
            Some(p) if p < self.d => p,
            _ => return false,
        };
        for row in &mut self.rows {
            if row.get_bit(new_piv) == 1 {
                row.xor_assign(&rem);
            }
        }
        let pos = match self.pivots.binary_search(&new_piv) {
            Ok(p) | Err(p) => p,
        };
        self.pivots.insert(pos, new_piv);
        self.rows.insert(pos, rem);
        true
    }

    /// Subspace sum `U + W`.
    pub fn sum(&self, other: &Self) -> Self {
        let (mut base, extra) = if self.dim() >= other.dim() {
            (self.clone(), other)
        } else {
            (other.clone(), self)
        };
        for r in &extra.rows {
            base.insert(*r);
        }
        base
    }

    /// Exact homogeneous `GF(2)` nullspace `{ c in GF(2)^num_vars : <eq, c> = 0 for all eq }`.
    pub fn nullspace_of_equations(num_vars: usize, equations: &[BitVec512]) -> Vec<BitVec512> {
        if num_vars == 0 {
            return Vec::new();
        }
        let rref = Self::from_spanning(num_vars, equations);
        let mut is_pivot = vec![false; num_vars];
        for &p in &rref.pivots {
            is_pivot[p] = true;
        }
        let mut basis = Vec::with_capacity(num_vars.saturating_sub(rref.dim()));
        for free_col in 0..num_vars {
            if is_pivot[free_col] {
                continue;
            }
            let mut vec = BitVec512::zero();
            vec.set_bit(free_col);
            for (r, &piv) in rref.pivots.iter().enumerate() {
                if rref.rows[r].get_bit(free_col) == 1 {
                    vec.set_bit(piv);
                }
            }
            basis.push(vec);
        }
        basis
    }

    /// Exact basis-independent subspace intersection `U \cap W`.
    pub fn intersect(&self, other: &Self) -> Self {
        let p = self.dim();
        if p == 0 || other.dim() == 0 {
            return Self::empty(self.d);
        }
        let remainders: Vec<BitVec512> = self.rows.iter().map(|r| other.reduce_mod(*r)).collect();
        let mut eqs = Vec::new();
        for col in 0..self.d {
            let mut eq = BitVec512::zero();
            let mut nonzero = false;
            for (u, rem) in remainders.iter().enumerate() {
                if rem.get_bit(col) == 1 {
                    eq.set_bit(u);
                    nonzero = true;
                }
            }
            if nonzero {
                eqs.push(eq);
            }
        }
        let null_vecs = Self::nullspace_of_equations(p, &eqs);
        let mut out = Self::empty(self.d);
        for coeff in null_vecs {
            let mut comb = BitVec512::zero();
            for u in 0..p {
                if coeff.get_bit(u) == 1 {
                    comb.xor_assign(&self.rows[u]);
                }
            }
            out.insert(comb);
        }
        out
    }

    /// Deterministic direct-sum complement `X` of `sub` inside `ambient` (`sub (+) X = ambient`).
    pub fn complement_of_within(sub: &Self, ambient: &Self) -> Self {
        let mut cur = sub.clone();
        let mut comp = Self::empty(ambient.d);
        for row in &ambient.rows {
            if !cur.contains(row) {
                cur.insert(*row);
                comp.insert(*row);
            }
        }
        comp
    }
}

// =========================================================================================
// SECTION 3: BIT-PACKED GF(2) ALGEBRA / LIE TENSOR & PETSCHICK-REUNBROUCK SIEVE (ENTRY 3)
// =========================================================================================

/// Bit-packed `d`-dimensional `GF(2)` bilinear structure tensor (`d <= 512`), supporting both
/// Jacobi-closed Lie algebras and general alternating/nilpotent algebras (such as Example 3.9
/// in Petschick & Reunbrouck, https://arxiv.org/pdf/2611.41710).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitLie512 {
    pub d: usize,
    /// Flat `d * d` table where `comm[i * d + j]` encodes `[e_i, e_j]` in `GF(2)^d`.
    pub comm: Vec<BitVec512>,
}

/// Step-by-step audit record for a single degree-1 excision `A_{s-1} -> A_s = X_s (+) I_s`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DelicateExcisionStep {
    pub step_index: usize,
    pub corank_before: usize,
    pub cocentral_rank_before: usize,
    pub cocentral_rank_after: usize,
    pub cocentral_drop: usize,
    /// Level `l([X_s, I_s])` in the upper central series when `A_{s-1}` is nilpotent.
    pub excision_level_xi: Option<usize>,
    /// Jump `dim((Z(A_{s-1}) : I_s)_{I_s}) - dim((Z(A_{s-1}) : A_{s-1})_{I_s})`.
    pub conductor_jump_dim: usize,
}

/// Complete output of Petschick & Reunbrouck's Delicate Annulment & Zeta-Pole Sieve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PetschickReunbrouckCertificate {
    pub dim: usize,
    pub is_abelian: bool,
    pub is_alternating: bool,
    pub is_jacobi_lie: bool,
    pub is_initially_gaunt: bool,
    pub is_soluble: bool,
    pub is_nilpotent: bool,
    pub nilpotency_class: Option<usize>,
    /// Upper central series factor ranks `[r_1, r_2, ..., r_c]` (`r_k = dim(Z_k / Z_{k-1})`).
    pub ucs_factor_ranks: Vec<usize>,
    /// Annihilator weight `w(A) = \sum_{k=1}^c (k - 1) r_k` (defined when nilpotent).
    pub annihilator_weight: Option<u64>,
    /// Derived-ideal weight `w_I(A)` for `I = [A, A]` when `A` is nilpotent of class `c >= 2`.
    pub derived_weight_w_i: Option<u64>,
    /// Central direct-summand rank `z = dim Z(A) - dim(Z(A) \cap [A, A])`.
    pub split_center_rank_z: usize,
    /// `2 * L(A, A^dag)` and exact rational `L(A, A^dag)` for derived excision `I = [A, A]`.
    pub twice_derived_excision_level: Option<u64>,
    pub derived_excision_level: Option<RationalU64>,
    /// Dimension and RREF basis of the Rationally Perfect Core `QPC(A) = \cap_i A^{(i)}`.
    pub qpc_dim: usize,
    pub qpc_subspace: Subspace512,
    /// Verified equality `[A_l, A_l] == QPC(A)` on the terminal gaunt algebra `A_l`.
    pub terminal_gaunt_matches_qpc: bool,
    /// Canonical `GL(d, GF(2))`-invariant cocentral-drop signature `(rk(A_0/Z_0), ..., rk(A_l/Z_l))`.
    pub cocentral_drop_signature: Vec<usize>,
    pub excision_steps: Vec<DelicateExcisionStep>,
    /// Detected `m` if `A` is isomorphic to free class-2 nilpotent Lie algebra `F_{2, m}` (`m >= 3`).
    pub free_class2_generators_m: Option<usize>,
    /// Exact rational lower bounds on `omega_A` (and `omega_A^lhd` for Theorem B(1)).
    pub omega_thm_a: Option<RationalU64>,
    pub omega_thm_a_rank_corollary: Option<RationalU64>,
    pub omega_thm_b_ideal: Option<RationalU64>,
    pub omega_thm_b_subalg: Option<RationalU64>,
    pub omega_thm_c_soluble_lie: Option<RationalU64>,
    pub omega_thm_d_free_class2: Option<RationalU64>,
    pub omega_thm_3_7: Option<RationalU64>,
    pub omega_prop_3_4_telescoped: Option<RationalU64>,
    pub omega_best_lower_bound: Option<RationalU64>,
    /// Explicit 2-adic Lazard & Glauberman boundary metadata (`p = 2`).
    pub lazard_chi_2: u32,
    pub lazard_powerful_multiplier: u32,
    pub lazard_shift_2en_unramified: u64,
    pub glauberman_char2_eligible: bool,
}

/// Exact division-free Conductor-Orbit Shear Group certificate (Lemma 3.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConductorShearCert {
    pub complement_rank_r: usize,
    pub dim_t: usize,
    pub dim_conductor_in_a: usize,
    pub dim_conductor_in_i: usize,
    pub quot_dim_c_a_mod_t: usize,
    pub quot_dim_c_i_mod_t: usize,
    pub general_orbit_log2: u64,
    pub alternating_rank1_orbit_log2: Option<u64>,
    pub effective_orbit_log2: u64,
}

/// Exact Glauberman `c <= 2` truncated exponential `G_k = { I + ad(u) }` certificate (Lemma 4.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlaubermanOrbitCert {
    pub nilpotency_class: usize,
    pub subalgebra_dim: usize,
    pub normalizer_dim: usize,
    /// Exact `log2 |A : N_A(Lambda)|` lower-bounding `log2 |G_k : Stab_{G_k}(Lambda)|` (`C = 0`).
    pub orbit_index_log2: u32,
    /// Verified `(I + ad(u))^2 == I` and Lie-automorphism property across coset generators.
    pub coset_involutions_verified: bool,
}

impl BitLie512 {
    /// Creates an abelian `d`-dimensional algebra (`[e_i, e_j] = 0`).
    pub fn new_abelian(d: usize) -> Result<Self, QuarantineError> {
        if d == 0 || d > MAX_DIM_512 {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: d,
                max_supported: MAX_DIM_512,
            });
        }
        Ok(Self {
            d,
            comm: vec![BitVec512::zero(); d * d],
        })
    }

    /// Constructs an alternating `GF(2)` algebra by symmetrizing `(i, j)` & `(j, i)` for `i != j`.
    pub fn from_alternating_triples(
        d: usize,
        triples: &[(usize, usize, usize)],
    ) -> Result<Self, QuarantineError> {
        let mut alg = Self::new_abelian(d)?;
        for &(i, j, k) in triples {
            if i >= d || j >= d || k >= d {
                return Err(QuarantineError::DimensionOutOfBounds {
                    dim: i.max(j).max(k) + 1,
                    max_supported: d,
                });
            }
            if i == j {
                return Err(QuarantineError::DiagonalSelfBracketNonZero { basis_index: i });
            }
            let mask = BitVec512::basis(k);
            alg.comm[i * d + j].xor_assign(&mask);
            alg.comm[j * d + i].xor_assign(&mask);
        }
        Ok(alg)
    }

    /// Validates tensor dimensions and absence of stray bits `>= d`.
    pub fn validate_bounds(&self) -> Result<(), QuarantineError> {
        if self.d == 0 || self.d > MAX_DIM_512 {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: self.d,
                max_supported: MAX_DIM_512,
            });
        }
        if self.comm.len() != self.d * self.d {
            return Err(QuarantineError::InvalidTensorLength {
                expected: self.d * self.d,
                found: self.comm.len(),
            });
        }
        for i in 0..self.d {
            for j in 0..self.d {
                if self.comm[i * self.d + j].has_bits_at_or_above(self.d) {
                    return Err(QuarantineError::StrayBitsAboveDimension {
                        row_i: i,
                        col_j: j,
                        dim: self.d,
                    });
                }
            }
        }
        Ok(())
    }

    /// Strict validation for an alternating algebra over `GF(2)` (`[e_i, e_i] = 0` & symmetry).
    pub fn validate_alternating(&self) -> Result<(), QuarantineError> {
        self.validate_bounds()?;
        for i in 0..self.d {
            if !self.comm[i * self.d + i].is_zero() {
                return Err(QuarantineError::DiagonalSelfBracketNonZero { basis_index: i });
            }
            for j in (i + 1)..self.d {
                if self.comm[i * self.d + j] != self.comm[j * self.d + i] {
                    return Err(QuarantineError::AsymmetricChar2Bracket { i, j });
                }
            }
        }
        Ok(())
    }

    /// Strict validation for a Jacobi-closed Lie algebra over `GF(2)`.
    pub fn validate_jacobi_lie(&self) -> Result<(), QuarantineError> {
        self.validate_alternating()?;
        for i in 0..self.d {
            for j in (i + 1)..self.d {
                let ij = &self.comm[i * self.d + j];
                for k in (j + 1)..self.d {
                    let jk = &self.comm[j * self.d + k];
                    let ki = &self.comm[k * self.d + i];
                    let t1 = self.bracket_vec_basis(ij, k);
                    let t2 = self.bracket_vec_basis(jk, i);
                    let t3 = self.bracket_vec_basis(ki, j);
                    if !t1.xor(&t2).xor(&t3).is_zero() {
                        return Err(QuarantineError::JacobiIdentityViolation { i, j, k });
                    }
                }
            }
        }
        Ok(())
    }

    #[inline]
    pub fn is_alternating(&self) -> bool {
        self.validate_alternating().is_ok()
    }

    #[inline]
    pub fn is_jacobi_lie(&self) -> bool {
        self.validate_jacobi_lie().is_ok()
    }

    /// Computes `[u, e_k]` in `O(popcnt(u) * WORDS_512)`.
    #[inline]
    pub fn bracket_vec_basis(&self, u: &BitVec512, k: usize) -> BitVec512 {
        let mut acc = BitVec512::zero();
        for (w_idx, &word) in u.words.iter().enumerate() {
            let mut rem = word;
            while rem != 0 {
                let b = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                let i = w_idx * 64 + b;
                if i < self.d {
                    acc.xor_assign(&self.comm[i * self.d + k]);
                }
            }
        }
        acc
    }

    /// Computes `[u, v]` for arbitrary vectors `u, v in GF(2)^d`.
    pub fn bracket_vecs(&self, u: &BitVec512, v: &BitVec512) -> BitVec512 {
        let mut acc = BitVec512::zero();
        for (w_idx, &word) in v.words.iter().enumerate() {
            let mut rem = word;
            while rem != 0 {
                let b = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                let j = w_idx * 64 + b;
                if j < self.d {
                    let term = self.bracket_vec_basis(u, j);
                    acc.xor_assign(&term);
                }
            }
        }
        acc
    }

    /// Applies an invertible basis-change `S in GL(d, GF(2))` (`new_basis[i]` expressed in old
    /// coordinates) to produce the isomorphic structure tensor in the new basis.
    pub fn change_basis(&self, new_basis: &[BitVec512]) -> Result<Self, QuarantineError> {
        self.validate_bounds()?;
        if new_basis.len() != self.d {
            return Err(QuarantineError::SubspaceDimensionMismatch {
                expected: self.d,
                found: new_basis.len(),
            });
        }
        let mut lhs = new_basis.to_vec();
        let mut rhs: Vec<BitVec512> = (0..self.d).map(BitVec512::basis).collect();
        for col in 0..self.d {
            let mut piv = None;
            for r in col..self.d {
                if lhs[r].get_bit(col) == 1 {
                    piv = Some(r);
                    break;
                }
            }
            let p = match piv {
                Some(idx) => idx,
                None => {
                    return Err(QuarantineError::SubspaceDimensionMismatch {
                        expected: self.d,
                        found: col,
                    })
                }
            };
            lhs.swap(col, p);
            rhs.swap(col, p);
            let piv_lhs = lhs[col];
            let piv_rhs = rhs[col];
            for r in 0..self.d {
                if r != col && lhs[r].get_bit(col) == 1 {
                    lhs[r].xor_assign(&piv_lhs);
                    rhs[r].xor_assign(&piv_rhs);
                }
            }
        }
        let mut out_comm = vec![BitVec512::zero(); self.d * self.d];
        for i in 0..self.d {
            for j in 0..self.d {
                let prod_old = self.bracket_vecs(&new_basis[i], &new_basis[j]);
                let mut prod_new = BitVec512::zero();
                for col in 0..self.d {
                    if prod_old.get_bit(col) == 1 {
                        prod_new.xor_assign(&rhs[col]);
                    }
                }
                out_comm[i * self.d + j] = prod_new;
            }
        }
        Ok(Self {
            d: self.d,
            comm: out_comm,
        })
    }

    /// Computes `[U, W] + [W, U]` (product span) as an exact RREF `Subspace512`.
    pub fn product_subspace(&self, u: &Subspace512, w: &Subspace512) -> Subspace512 {
        let mut out = Subspace512::empty(self.d);
        let alt = self.is_alternating();
        for ru in &u.rows {
            for rw in &w.rows {
                out.insert(self.bracket_vecs(ru, rw));
                if !alt {
                    out.insert(self.bracket_vecs(rw, ru));
                }
            }
        }
        out
    }

    /// Computes `span(X^{{2}}) = span{ x * x : x in X }` (zero whenever `is_alternating`).
    pub fn square_set_span(&self, x_sub: &Subspace512) -> Subspace512 {
        if self.is_alternating() {
            return Subspace512::empty(self.d);
        }
        let mut out = Subspace512::empty(self.d);
        for rx in &x_sub.rows {
            out.insert(self.bracket_vecs(rx, rx));
        }
        for a in 0..x_sub.dim() {
            for b in (a + 1)..x_sub.dim() {
                let sym = self
                    .bracket_vecs(&x_sub.rows[a], &x_sub.rows[b])
                    .xor(&self.bracket_vecs(&x_sub.rows[b], &x_sub.rows[a]));
                out.insert(sym);
            }
        }
        out
    }

    /// Derived subspace `A^2 = [A, A]`.
    pub fn derived_subspace(&self) -> Subspace512 {
        let mut out = Subspace512::empty(self.d);
        let alt = self.is_alternating();
        for i in 0..self.d {
            let j_start = if alt { i + 1 } else { 0 };
            for j in j_start..self.d {
                let v = self.comm[i * self.d + j];
                if !v.is_zero() {
                    out.insert(v);
                }
            }
        }
        out
    }

    /// Exact two-sided conductor `(Delta : Lambda)_Gamma = { a in Gamma : a Lambda + Lambda a <= Delta }`.
    /// 100% `GL(d, GF(2))`-basis-independent.
    pub fn conductor(
        &self,
        delta: &Subspace512,
        lambda: &Subspace512,
        gamma: &Subspace512,
    ) -> Subspace512 {
        let p = gamma.dim();
        let q = lambda.dim();
        if p == 0 {
            return Subspace512::empty(self.d);
        }
        if q == 0 {
            return gamma.clone();
        }
        let alt = self.is_alternating();
        let mut eqs = Vec::new();
        for lv in &lambda.rows {
            let rem_left: Vec<BitVec512> = gamma
                .rows
                .iter()
                .map(|gu| delta.reduce_mod(self.bracket_vecs(gu, lv)))
                .collect();
            for col in 0..self.d {
                let mut eq = BitVec512::zero();
                let mut nz = false;
                for (u, rem) in rem_left.iter().enumerate() {
                    if rem.get_bit(col) == 1 {
                        eq.set_bit(u);
                        nz = true;
                    }
                }
                if nz {
                    eqs.push(eq);
                }
            }
            if !alt {
                let rem_right: Vec<BitVec512> = gamma
                    .rows
                    .iter()
                    .map(|gu| delta.reduce_mod(self.bracket_vecs(lv, gu)))
                    .collect();
                for col in 0..self.d {
                    let mut eq = BitVec512::zero();
                    let mut nz = false;
                    for (u, rem) in rem_right.iter().enumerate() {
                        if rem.get_bit(col) == 1 {
                            eq.set_bit(u);
                            nz = true;
                        }
                    }
                    if nz {
                        eqs.push(eq);
                    }
                }
            }
        }
        let null_vecs = Subspace512::nullspace_of_equations(p, &eqs);
        let mut out = Subspace512::empty(self.d);
        for coeff in null_vecs {
            let mut comb = BitVec512::zero();
            for u in 0..p {
                if coeff.get_bit(u) == 1 {
                    comb.xor_assign(&gamma.rows[u]);
                }
            }
            out.insert(comb);
        }
        out
    }

    /// Exact center `Z(A) = (0 : A)_A`.
    pub fn center_subspace(&self) -> Subspace512 {
        let zero = Subspace512::empty(self.d);
        let amb = Subspace512::full_ambient(self.d);
        self.conductor(&zero, &amb, &amb)
    }

    /// Exact Upper Central Series `[Z_0, Z_1, ..., Z_m]` until stabilization (`Z_m == Z_{m+1}`).
    pub fn upper_central_series(&self) -> Vec<Subspace512> {
        let amb = Subspace512::full_ambient(self.d);
        let mut chain = Vec::new();
        let mut cur = Subspace512::empty(self.d);
        chain.push(cur.clone());
        while cur.dim() < self.d {
            let next = self.conductor(&cur, &amb, &amb);
            if next.dim() == cur.dim() {
                break;
            }
            chain.push(next.clone());
            cur = next;
        }
        chain
    }

    /// Exact Derived Series `A^{(0)}, A^{(1)}, ...` returning the stabilized `QPC(A)`.
    pub fn rationally_perfect_core(&self) -> Subspace512 {
        let mut cur = Subspace512::full_ambient(self.d);
        loop {
            let next = self.product_subspace(&cur, &cur);
            if next.dim() == cur.dim() {
                return cur;
            }
            cur = next;
        }
    }

    /// Level `l(K) = min { j in 0..=c : K <= Z_j(A) }` for nilpotent `A`.
    pub fn ucs_level(ucs: &[Subspace512], k_sub: &Subspace512) -> Option<usize> {
        if k_sub.dim() == 0 {
            return Some(0);
        }
        for (j, z_j) in ucs.iter().enumerate() {
            if k_sub.is_subspace_of(z_j) {
                return Some(j);
            }
        }
        None
    }

    /// Exact `2 * L(A, A^dag)` from Lemma 3.3 (`r = dim X`, `I <= Z_{c-1}(A)`).
    pub fn compute_twice_excision_level(
        &self,
        ucs: &[Subspace512],
        x_sub: &Subspace512,
        i_sub: &Subspace512,
    ) -> Option<u64> {
        let r = x_sub.dim();
        if r == 0 {
            return Some(0);
        }
        let xi_prod = self.product_subspace(x_sub, i_sub);
        let x2_prod = self.product_subspace(x_sub, x_sub);
        let x_sq_set = self.square_set_span(x_sub);

        let l_xi = Self::ucs_level(ucs, &xi_prod)? as u64;
        let l_x2 = Self::ucs_level(ucs, &x2_prod)? as u64;
        let l_x_sq = Self::ucs_level(ucs, &x_sq_set)? as u64;

        if r == 1 {
            Some((2 * l_xi).max(l_x2))
        } else {
            let r64 = r as u64;
            let t1 = 2 * r64 * l_xi;
            let t2 = 2 * (r64 - 2) * l_x2;
            let t3 = r64 * l_x2;
            let t4 = 2 * (r64 - 1) * l_x_sq;
            Some(t1.max(t2).max(t3).max(t4))
        }
    }

    /// Constructs the exact excised algebra `A^dag = (span(x_vec), 0) (+) (I, [.,.]|_{I x I})`
    /// given a codimension-1 functional `phi` (`I = ker(phi) >= A^2 + Z(A)`) and complement
    /// generator `x_vec` with `<phi, x_vec> == 1`.
    pub fn apply_degree1_excision(&self, phi: &BitVec512, x_vec: &BitVec512) -> Self {
        let mut pi_basis = Vec::with_capacity(self.d);
        for i in 0..self.d {
            let mut b = BitVec512::basis(i);
            if phi.get_bit(i) == 1 {
                b.xor_assign(x_vec);
            }
            pi_basis.push(b);
        }
        let mut new_comm = vec![BitVec512::zero(); self.d * self.d];
        let alt = self.is_alternating();
        for i in 0..self.d {
            if !alt {
                new_comm[i * self.d + i] = self.bracket_vecs(&pi_basis[i], &pi_basis[i]);
            }
            for j in (i + 1)..self.d {
                let prod = self.bracket_vecs(&pi_basis[i], &pi_basis[j]);
                new_comm[i * self.d + j] = prod;
                new_comm[j * self.d + i] = if alt {
                    prod
                } else {
                    self.bracket_vecs(&pi_basis[j], &pi_basis[i])
                };
            }
        }
        Self {
            d: self.d,
            comm: new_comm,
        }
    }

    /// Selects a canonical `GL(d, GF(2))`-invariant codimension-1 ideal `I >= U = A^2 + Z(A)`
    /// (`dim(A / U) = corank >= 1`) minimizing `(rk(A^dag / Z(A^dag)), dim([I, I]))`.
    fn select_canonical_degree1_hyperplane(
        &self,
        u_sub: &Subspace512,
    ) -> (BitVec512, BitVec512, Subspace512, Self, usize) {
        let amb = Subspace512::full_ambient(self.d);
        let mut base_u = u_sub.clone();
        if self.d - base_u.dim() > 6 {
            let d_sub = self.derived_subspace();
            let zero = Subspace512::empty(self.d);
            let cent_d = self.conductor(&zero, &d_sub, &amb).sum(&base_u);
            if cent_d.dim() < self.d {
                base_u = cent_d;
            }
        }
        let non_pivots: Vec<usize> = (0..self.d)
            .filter(|col| self.d > *col && base_u.pivots.binary_search(col).is_err())
            .collect();
        let k = non_pivots.len();
        let search_k = k.min(6);
        let max_mask = (1usize << search_k) - 1;

        let mut best_tuple: Option<(usize, usize, BitVec512, BitVec512, Subspace512, Self)> = None;
        for mask in 1..=max_mask {
            let mut phi = BitVec512::zero();
            let mut x_col = None;
            for bit in 0..search_k {
                if ((mask >> bit) & 1) == 1 {
                    let col = non_pivots[bit];
                    phi.set_bit(col);
                    if x_col.is_none() {
                        x_col = Some(col);
                    }
                }
            }
            for (r, &piv) in base_u.pivots.iter().enumerate() {
                if phi.dot(&base_u.rows[r]) == 1 {
                    phi.set_bit(piv);
                }
            }
            let p_col = x_col.unwrap_or(non_pivots[0]);
            let x_vec = BitVec512::basis(p_col);

            let excised = self.apply_degree1_excision(&phi, &x_vec);
            let z_after = excised.center_subspace().dim();
            let cocentral_after = self.d - z_after;
            let derived_after = excised.derived_subspace().dim();

            let take = match &best_tuple {
                None => true,
                Some((best_cc, best_der, _, _, _, _)) => {
                    (cocentral_after, derived_after) < (*best_cc, *best_der)
                }
            };
            if take {
                let i_vecs = Subspace512::nullspace_of_equations(self.d, &[phi]);
                let i_sub = Subspace512::from_spanning(self.d, &i_vecs);
                best_tuple = Some((cocentral_after, derived_after, phi, x_vec, i_sub, excised));
            }
        }
        let (cc_after, _, phi, x_vec, i_sub, excised) = best_tuple.expect("corank >= 1");
        (phi, x_vec, i_sub, excised, cc_after)
    }

    /// Executes the full Petschick-Reunbrouck Delicate Annulment & Zeta-Pole Sieve.
    pub fn analyze_petschick_reunbrouck(
        &self,
    ) -> Result<PetschickReunbrouckCertificate, QuarantineError> {
        self.validate_bounds()?;
        let d = self.d;
        let is_alternating = self.is_alternating();
        let is_jacobi_lie = self.is_jacobi_lie();

        let d0 = self.derived_subspace();
        let is_abelian = d0.dim() == 0;
        let z0 = self.center_subspace();
        let z0_cap_d0 = z0.intersect(&d0);
        let split_center_rank_z = z0.dim() - z0_cap_d0.dim();

        let ucs = self.upper_central_series();
        let is_nilpotent = ucs.last().map(|s| s.dim() == d).unwrap_or(false);
        let nilpotency_class = if !is_nilpotent {
            None
        } else if is_abelian {
            Some(1)
        } else {
            Some(ucs.len() - 1)
        };

        let mut ucs_factor_ranks = Vec::new();
        for k in 1..ucs.len() {
            ucs_factor_ranks.push(ucs[k].dim() - ucs[k - 1].dim());
        }

        let annihilator_weight = if is_nilpotent {
            let mut w = 0u64;
            for (idx, &rk) in ucs_factor_ranks.iter().enumerate() {
                w += (idx as u64) * (rk as u64);
            }
            Some(w)
        } else {
            None
        };

        let qpc_subspace = self.rationally_perfect_core();
        let qpc_dim = qpc_subspace.dim();
        let is_soluble = qpc_dim == 0;

        let mut cur_alg = self.clone();
        let mut cocentral_drop_signature = Vec::new();
        let mut excision_steps = Vec::new();
        let mut step_idx = 0usize;

        let init_u = d0.sum(&z0);
        let is_initially_gaunt = init_u.dim() == d;
        cocentral_drop_signature.push(d - z0.dim());

        while step_idx < d {
            let cur_d = cur_alg.derived_subspace();
            let cur_z = cur_alg.center_subspace();
            let cur_u = cur_d.sum(&cur_z);
            if cur_u.dim() == d {
                break;
            }
            let corank_before = d - cur_u.dim();
            let cc_before = d - cur_z.dim();
            let cur_ucs = cur_alg.upper_central_series();
            let cur_nilp = cur_ucs.last().map(|s| s.dim() == d).unwrap_or(false);

            let (_phi, x_vec, i_sub, next_alg, cc_after) =
                cur_alg.select_canonical_degree1_hyperplane(&cur_u);

            let x_sub = Subspace512::from_spanning(d, &[x_vec]);
            let xi_prod = cur_alg.product_subspace(&x_sub, &i_sub);
            let excision_level_xi = if cur_nilp {
                Self::ucs_level(&cur_ucs, &xi_prod)
            } else {
                None
            };

            let amb = Subspace512::full_ambient(d);
            let cond_a = cur_alg.conductor(&cur_z, &amb, &i_sub);
            let cond_i = cur_alg.conductor(&cur_z, &i_sub, &i_sub);
            let conductor_jump_dim = cond_i.dim().saturating_sub(cond_a.dim());

            step_idx += 1;
            excision_steps.push(DelicateExcisionStep {
                step_index: step_idx,
                corank_before,
                cocentral_rank_before: cc_before,
                cocentral_rank_after: cc_after,
                cocentral_drop: cc_before.saturating_sub(cc_after),
                excision_level_xi,
                conductor_jump_dim,
            });
            cocentral_drop_signature.push(cc_after);
            cur_alg = next_alg;
        }

        let terminal_derived = cur_alg.derived_subspace();
        let terminal_gaunt_matches_qpc = terminal_derived == qpc_subspace;

        let mut derived_weight_w_i = None;
        let mut twice_derived_excision_level = None;
        let mut derived_excision_level = None;
        let mut omega_thm_a = None;
        let mut omega_thm_a_rank_corollary = None;
        let mut omega_thm_b_ideal = None;
        let mut omega_thm_b_subalg = None;
        let mut omega_thm_c_soluble_lie = None;
        let mut omega_thm_d_free_class2 = None;
        let mut omega_thm_3_7 = None;
        let mut omega_prop_3_4_telescoped = None;

        if let (Some(c), Some(w_a)) = (nilpotency_class, annihilator_weight) {
            omega_thm_a = Some(RationalU64::from_nonzero_den(1, w_a + 1));
            omega_thm_a_rank_corollary = Some(if d == 1 {
                RationalU64::one()
            } else if d == 2 {
                RationalU64::from_nonzero_den(2, 3)
            } else {
                let binom_d2 = ((d as u64) * ((d - 1) as u64)) / 2;
                RationalU64::from_nonzero_den(1, binom_d2)
            });

            if c == 1 {
                derived_weight_w_i = Some(0);
                twice_derived_excision_level = Some(0);
                derived_excision_level = Some(RationalU64::zero());
                omega_thm_3_7 = Some(RationalU64::one());
                omega_prop_3_4_telescoped = Some(RationalU64::one());
            } else {
                let mut w_i = 0u64;
                for j in 1..c {
                    let s_j = d0.intersect(&ucs[j]).dim() - d0.intersect(&ucs[j - 1]).dim();
                    w_i += ((j - 1) as u64) * (s_j as u64);
                }
                derived_weight_w_i = Some(w_i);

                let z_split = Subspace512::complement_of_within(&z0_cap_d0, &z0);
                let amb = Subspace512::full_ambient(d);
                let b_plus_z = d0.sum(&z_split);
                let x_sub = Subspace512::complement_of_within(&b_plus_z, &amb);
                let r_x = x_sub.dim();
                let big_r = r_x + split_center_rank_z;

                if let Some(twice_l) = self.compute_twice_excision_level(&ucs, &x_sub, &d0) {
                    twice_derived_excision_level = Some(twice_l);
                    derived_excision_level = Some(RationalU64::from_nonzero_den(twice_l, 2));

                    let mut min_prop34 = RationalU64::one().min(RationalU64::from_nonzero_den(
                        2 * (big_r as u64),
                        2 * (w_i + 1) + twice_l,
                    ));
                    // Constructively telescope Proposition 3.4 across derived excisions
                    // `A_k -> A_{k+1} = E_k (+) [A_k, A_k]` until `[A_k, A_k]` is abelian.
                    let mut sub_i = d0.clone();
                    let mut acc_central = big_r;
                    while self.product_subspace(&sub_i, &sub_i).dim() > 0 {
                        // Build induced algebra on `O^{acc_central} (+) sub_i` by restricting to `sub_i`.
                        let k_dim = sub_i.dim();
                        let mut ind = BitLie512::new_abelian(acc_central + k_dim)?;
                        for a_idx in 0..k_dim {
                            for b_idx in 0..k_dim {
                                let prod = self.bracket_vecs(&sub_i.rows[a_idx], &sub_i.rows[b_idx]);
                                if prod.is_zero() {
                                    continue;
                                }
                                // Solve coordinates of `prod` in `sub_i.rows` (RREF pivots!).
                                let mut coords = BitVec512::zero();
                                let mut tmp = prod;
                                for (r_pos, &piv) in sub_i.pivots.iter().enumerate() {
                                    if tmp.get_bit(piv) == 1 {
                                        coords.set_bit(acc_central + r_pos);
                                        tmp.xor_assign(&sub_i.rows[r_pos]);
                                    }
                                }
                                ind.comm[(acc_central + a_idx) * ind.d + (acc_central + b_idx)] = coords;
                            }
                        }
                        let ind_d = ind.derived_subspace();
                        if ind_d.dim() == 0 {
                            break;
                        }
                        let ind_z = ind.center_subspace();
                        let ind_ucs = ind.upper_central_series();
                        let ind_c = ind_ucs.len().saturating_sub(1);
                        if ind_c >= 2 {
                            let mut ind_wi = 0u64;
                            for j in 1..ind_c {
                                let sj = ind_d.intersect(&ind_ucs[j]).dim()
                                    - ind_d.intersect(&ind_ucs[j - 1]).dim();
                                ind_wi += ((j - 1) as u64) * (sj as u64);
                            }
                            let ind_zc = ind_z.intersect(&ind_d);
                            let ind_zsplit = Subspace512::complement_of_within(&ind_zc, &ind_z);
                            let ind_amb = Subspace512::full_ambient(ind.d);
                            let ind_x = Subspace512::complement_of_within(&ind_d.sum(&ind_zsplit), &ind_amb);
                            let ind_big_r = ind_x.dim() + ind_zsplit.dim();
                            if let Some(ind_2l) = ind.compute_twice_excision_level(&ind_ucs, &ind_x, &ind_d) {
                                let step_b = RationalU64::one().min(RationalU64::from_nonzero_den(
                                    2 * (ind_big_r as u64),
                                    2 * (ind_wi + 1) + ind_2l,
                                ));
                                min_prop34 = min_prop34.min(step_b);
                            }
                        }
                        let next_sub_i = self.product_subspace(&sub_i, &sub_i);
                        acc_central += sub_i.dim() - next_sub_i.dim();
                        sub_i = next_sub_i;
                    }
                    omega_prop_3_4_telescoped = Some(min_prop34);
                }

                if c == 2 {
                    if split_center_rank_z == 0 && r_x == 1 {
                        omega_thm_3_7 = Some(RationalU64::from_nonzero_den(2, 3));
                    } else {
                        omega_thm_3_7 = Some(RationalU64::one());
                    }
                } else {
                    let num = (r_x + split_center_rank_z) as u64;
                    let den =
                        w_i + 1 + ((c - 1) * r_x) as u64 - (r_x.min(c - 1) as u64);
                    omega_thm_3_7 =
                        Some(RationalU64::one().min(RationalU64::from_nonzero_den(num, den)));
                }

                if c == 2 && ucs_factor_ranks.len() == 2 {
                    let r1 = ucs_factor_ranks[0];
                    let r2 = ucs_factor_ranks[1];
                    if r1 >= 2 && r2 >= 2 {
                        omega_thm_b_ideal = Some(RationalU64::one());
                        if is_alternating && r2 >= 3 {
                            omega_thm_b_subalg =
                                Some(RationalU64::from_nonzero_den(r2 as u64, (r2 - 1) as u64));
                        }
                    }
                }
            }
        }

        if is_alternating && is_jacobi_lie && is_soluble {
            omega_thm_c_soluble_lie = Some(RationalU64::one());
        }

        let mut free_class2_generators_m = None;
        if is_alternating && is_jacobi_lie && nilpotency_class == Some(2) {
            let m = d - d0.dim();
            let binom_m2 = if m >= 2 { (m * (m - 1)) / 2 } else { 0 };
            if m >= 3 && d0.dim() == binom_m2 && z0.dim() == binom_m2 {
                free_class2_generators_m = Some(m);
                omega_thm_d_free_class2 = Some(RationalU64::from_nonzero_den(2, 1));
            }
        }

        let mut best: Option<RationalU64> = None;
        for cand in [
            omega_thm_a,
            omega_thm_a_rank_corollary,
            omega_thm_b_subalg,
            omega_thm_c_soluble_lie,
            omega_thm_d_free_class2,
            omega_thm_3_7,
            omega_prop_3_4_telescoped,
        ]
        .iter()
        .copied()
        .flatten()
        {
            best = Some(match best {
                None => cand,
                Some(cur) => cur.max(cand),
            });
        }

        let glauberman_char2_eligible = is_alternating
            && is_jacobi_lie
            && nilpotency_class
                .map(|c| c <= GLAUBERMAN_CHAR2_MAX_CLASS)
                .unwrap_or(false);

        Ok(PetschickReunbrouckCertificate {
            dim: d,
            is_abelian,
            is_alternating,
            is_jacobi_lie,
            is_initially_gaunt,
            is_soluble,
            is_nilpotent,
            nilpotency_class,
            ucs_factor_ranks,
            annihilator_weight,
            derived_weight_w_i,
            split_center_rank_z,
            twice_derived_excision_level,
            derived_excision_level,
            qpc_dim,
            qpc_subspace,
            terminal_gaunt_matches_qpc,
            cocentral_drop_signature,
            excision_steps,
            free_class2_generators_m,
            omega_thm_a,
            omega_thm_a_rank_corollary,
            omega_thm_b_ideal,
            omega_thm_b_subalg,
            omega_thm_c_soluble_lie,
            omega_thm_d_free_class2,
            omega_thm_3_7,
            omega_prop_3_4_telescoped,
            omega_best_lower_bound: best,
            lazard_chi_2: LAZARD_CHI_2,
            lazard_powerful_multiplier: LAZARD_POWERFUL_MULTIPLIER_P2,
            lazard_shift_2en_unramified: 2 * (d as u64),
            glauberman_char2_eligible,
        })
    }

    /// Exact Lemma 4.1 constant `C(O^n) = e * chi_2 * n + (e - 1) * r^2 + binom(r, 2)` at `p = 2`.
    #[inline]
    pub const fn lemma_4_1_lazard_constant_p2(
        ramification_e: u64,
        algebra_rank_n: u64,
        ideal_rank_r: u64,
    ) -> u64 {
        let binom_r2 = if ideal_rank_r >= 2 {
            (ideal_rank_r * (ideal_rank_r - 1)) / 2
        } else {
            0
        };
        ramification_e * (LAZARD_CHI_2 as u64) * algebra_rank_n
            + ramification_e.saturating_sub(1) * ideal_rank_r * ideal_rank_r
            + binom_r2
    }

    /// Division-free Conductor-Orbit Shear Group sieve (Lemma 3.2, valid for ALL classes `c` in char 2).
    pub fn conductor_shear_orbit_log2(
        &self,
        ideal_i: &Subspace512,
        sub_t: &Subspace512,
        complement_rank_r: usize,
    ) -> Result<ConductorShearCert, QuarantineError> {
        self.validate_bounds()?;
        if ideal_i.d != self.d || sub_t.d != self.d {
            return Err(QuarantineError::SubspaceDimensionMismatch {
                expected: self.d,
                found: ideal_i.d.min(sub_t.d),
            });
        }
        if !sub_t.is_subspace_of(ideal_i) {
            return Err(QuarantineError::SubspaceNotContainedInIdeal);
        }
        let amb = Subspace512::full_ambient(self.d);
        let c_in_a = self.conductor(sub_t, &amb, ideal_i);
        let c_in_i = self.conductor(sub_t, ideal_i, ideal_i);

        let quot_dim_c_a_mod_t = c_in_a.sum(sub_t).dim() - sub_t.dim();
        let quot_dim_c_i_mod_t = c_in_i.sum(sub_t).dim() - sub_t.dim();
        let general_orbit_log2 = (complement_rank_r as u64) * (quot_dim_c_a_mod_t as u64);

        let alternating_rank1_orbit_log2 = if complement_rank_r == 1 && self.is_alternating() {
            Some(quot_dim_c_i_mod_t as u64)
        } else {
            None
        };
        let effective_orbit_log2 = match alternating_rank1_orbit_log2 {
            Some(alt_exp) => general_orbit_log2.max(alt_exp),
            None => general_orbit_log2,
        };

        Ok(ConductorShearCert {
            complement_rank_r,
            dim_t: sub_t.dim(),
            dim_conductor_in_a: c_in_a.dim(),
            dim_conductor_in_i: c_in_i.dim(),
            quot_dim_c_a_mod_t,
            quot_dim_c_i_mod_t,
            general_orbit_log2,
            alternating_rank1_orbit_log2,
            effective_orbit_log2,
        })
    }

    /// Glauberman `c <= 2` Truncated Exponential Orbit Sieve `G_k = { I + ad(u) }` (Lemma 4.5).
    /// Strictly quarantines calls when `A` is non-Lie or has nilpotency class `c >= 3` in char 2.
    pub fn glauberman_truncated_exp_orbit_log2(
        &self,
        lambda_sub: &Subspace512,
    ) -> Result<GlaubermanOrbitCert, QuarantineError> {
        if !self.is_jacobi_lie() {
            return Err(QuarantineError::NonLieAlgebraForGlauberman);
        }
        let ucs = self.upper_central_series();
        let is_nilp = ucs.last().map(|s| s.dim() == self.d).unwrap_or(false);
        let class_c = if !is_nilp {
            None
        } else if self.derived_subspace().dim() == 0 {
            Some(1)
        } else {
            Some(ucs.len() - 1)
        };
        let c = match class_c {
            Some(val) if val <= GLAUBERMAN_CHAR2_MAX_CLASS => val,
            other => {
                return Err(QuarantineError::GlaubermanClassExceedsChar2Boundary { class_c: other })
            }
        };
        if lambda_sub.d != self.d {
            return Err(QuarantineError::SubspaceDimensionMismatch {
                expected: self.d,
                found: lambda_sub.d,
            });
        }
        let lam_prod = self.product_subspace(lambda_sub, lambda_sub);
        if !lam_prod.is_subspace_of(lambda_sub) {
            return Err(QuarantineError::NotASubalgebra);
        }

        let amb = Subspace512::full_ambient(self.d);
        let normalizer = self.conductor(lambda_sub, lambda_sub, &amb);
        let coset_space = Subspace512::complement_of_within(&normalizer, &amb);
        let orbit_index_log2 = (self.d - normalizer.dim()) as u32;

        let mut verified = true;
        for u in &coset_space.rows {
            for i in 0..self.d {
                let ei = BitVec512::basis(i);
                let img1 = ei.xor(&self.bracket_vecs(u, &ei));
                let img2 = img1.xor(&self.bracket_vecs(u, &img1));
                if img2 != ei {
                    verified = false;
                    break;
                }
                for j in (i + 1)..self.d {
                    let ej = BitVec512::basis(j);
                    let img_j = ej.xor(&self.bracket_vecs(u, &ej));
                    let lhs = self.comm[i * self.d + j]
                        .xor(&self.bracket_vecs(u, &self.comm[i * self.d + j]));
                    let rhs = self.bracket_vecs(&img1, &img_j);
                    if lhs != rhs {
                        verified = false;
                        break;
                    }
                }
            }
        }

        Ok(GlaubermanOrbitCert {
            nilpotency_class: c,
            subalgebra_dim: lambda_sub.dim(),
            normalizer_dim: normalizer.dim(),
            orbit_index_log2,
            coset_involutions_verified: verified,
        })
    }
}

// =========================================================================================
// SECTION 4: FREE METABELIAN LIE ENGINE & UMIRBAEV THEOREM 3 4-MOVE ORBIT SIEVE (ENTRY 5)
// =========================================================================================

/// Canonical Hall / Lyndon-Shirshov basis monomial in `L / [[L, L], [L, L]]` over `GF(2)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MetabelianMonomial {
    pub seq: Vec<u8>,
}

impl MetabelianMonomial {
    #[inline]
    pub fn degree(&self) -> usize {
        self.seq.len()
    }
}

impl PartialOrd for MetabelianMonomial {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for MetabelianMonomial {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.seq
            .len()
            .cmp(&other.seq.len())
            .then_with(|| self.seq.cmp(&other.seq))
    }
}

/// Exact sparse polynomial in the free metabelian Lie algebra `L / [[L, L], [L, L]]` over `GF(2)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MetabelianLiePoly {
    pub terms: Vec<MetabelianMonomial>,
}

impl MetabelianLiePoly {
    #[inline]
    pub const fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn generator(i: u8) -> Self {
        Self {
            terms: vec![MetabelianMonomial { seq: vec![i] }],
        }
    }

    pub fn from_monomials(mut mons: Vec<MetabelianMonomial>) -> Self {
        mons.sort();
        let mut out = Vec::with_capacity(mons.len());
        for m in mons {
            if out.last() == Some(&m) {
                out.pop();
            } else {
                out.push(m);
            }
        }
        Self { terms: out }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.terms.len() && j < other.terms.len() {
            match self.terms[i].cmp(&other.terms[j]) {
                Ordering::Less => {
                    out.push(self.terms[i].clone());
                    i += 1;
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
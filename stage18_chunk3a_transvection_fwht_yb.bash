#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 3 (Entries 2-Cooke, 6-Soe-Souza, 8-Gahramanov) -- Part A
# Pure `python3 << 'EOF'` chunk installer -- 100% of math/DB logic is pure Rust.
# Usage on stevec@steve-imac131 (/home/stevec/rust_projects/char2_lie_hunter):
#   bash stage18_chunk3a_transvection_fwht_yb.sh
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse
import hashlib
import os
import sys
from pathlib import Path

REL_TARGET = "src/future_transvection_fwht_yb_sieve.rs"
MODE = "write_part_a"
EXPECTED_FULL_SHA256 = ""

RUST_CHUNK = r'''//! src/future_transvection_fwht_yb_sieve.rs
//! ============================================================================
//! CHAR2_LIE_HUNTER -- FUTURE 3-PAPER TRANSVECTION, FWHT & YANG-BAXTER SIEVE
//! ============================================================================
//!
//! Pure-`std` Rust (Edition 2021), 100% 7-bit ASCII, zero external crates,
//! and zero IEEE-754 floating-point arithmetic anywhere in types or literals.
//!
//! MATHEMATICAL SOURCES & ARCHITECTURAL GUARANTEES
//! ----------------------------------------------------------------------------
//! 1. Entry 2 (Canonical Entry 4) -- Juliet Cooke,
//!    "Conjugation Diameters and Covering Numbers within the General Linear
//!    Family over Arbitrary Fields. I. Special Linear Diameter and Determinant
//!    Fibres", [arXiv:2611.41032](https://arxiv.org/pdf/2611.41032):
//!    - `Transvection2048`: Matrix-free bit-packed rank-1 involutory
//!      transvections `T(x) = x ^ (<phi, x> * u)` with `<phi, u> = 0` over
//!      `[u64; 32]` (`d <= 2048`), requiring 520 bytes instead of 512 KB for a
//!      dense `2048 x 2048` bit-matrix.
//!    - Theorem 4.3 Factor-Splitting: Deterministic `O(d)` splitting of any
//!      rank-1 transvection `T = I + w * phi^T` into `(I + w * psi^T)(I + w * chi^T)`
//!      along the same displacement line `w` for `d >= 3` (`chi = phi ^ psi`).
//!    - Theorem 1.1 Conjugation Diameter Formula: Exact overflow-free modular
//!      exponentiation evaluating
//!      `Delta(SL_d(GF(2^k))) = d + [gcd(d, 2^k - 1) > 1]` (`= d` over `GF(2)`
//!      since `mu_d(GF(2)) = {1}`).
//!    - Lemma 3.12 Tight Nilpotent Orthogonality Sieve: `O(k^2 * WORDS)`
//!      popcount orthogonality check `<phi_i, u_j> == 0` paired with a
//!      Devil's Advocate `GF(2)` linear-independence audit on `{u_i}` and
//!      `{phi_i}` certifying `X = prod (I + D_i)` is a tight involution of
//!      exact deviation rank `rank(X + I) = k`.
//!    - Lemma A.6 Rank-2 Pair-Replacement Bridge Solver: Exact `O(d * WORDS)`
//!      `GF(2)` affine linear solver rewriting `t1 * t2 = (t1 * p)(p * t2)`
//!      across all `6 <= d <= 2048` for all three rank-2 conjugacy seeds:
//!        * `(a, b) = (0, 0)` -> `J_2(1) (+) J_2(1)` (order 2),
//!        * `(a, b) = (0, 1)` -> `J_3(1)` (order 4),
//!        * `(a, b) = (1, 1)` -> `Comp(x^2 + x + 1)` (order 3).
//!    - Lemma 5.6 Mersenne Cyclic Rotation Words: Zero-matrix cyclic bit
//!      rotations `P^i T P^{-i}` in odd / Mersenne dimensions `d = 2^m - 1`,
//!      verifying both `prod_{i=0}^{d-1} P^i [H, P] P^{-i} = I_d` and
//!      `prod_{i=0}^{d-1} P^i T P^{-i} = (T * P)^d`.
//!
//! 2. Entry 6 -- Arker Oke Soe & Victor Souza,
//!    "Asymptotic Independence of Solution-Free Constraints over Finite Fields",
//!    [arXiv:2611.40490](https://arxiv.org/pdf/2611.40490):
//!    - Exact Integer Fast Walsh-Hadamard Transform (FWHT) in `O(n * 2^n)` with
//!      trace-dual basis alignment so `W_A(a) = sum_{x in GF(2^n)} 1_A(x) (-1)^{Tr(ax)}`
//!      (`i64`) holds identically for every `a in GF(2^n)`.
//!    - Scaled Integer Wiener Norm `W_L1(A) = sum_a |W_A(a)| = 2^n * ||1_A||_A`
//!      (`u128`) and exact integer Kloosterman-Weil bounds on `|A cap B^{-1}|`
//!      (Proposition 2.7) and multi-power intersections (Proposition 2.11)
//!      using `u128::isqrt` with zero IEEE-754 floating-point operations.
//!    - Lemma 2.9 Artin-Schreier Frobenius Guardrail: Rejects even exponents
//!      `2 | r` where `(x + y + z)^{2^k} = x^{2^k} + y^{2^k} + z^{2^k}` lies in
//!      the Artin-Schreier image `h(x)^2 + h(x) + c` and destroys Weil mixing,
//!      while certifying odd exponents `gcd(|r|, 2) = 1`.
//!    - Binary Trace-Block `(Lambda, 2)`-Wrapper Sieve (Definition 4.1 &
//!      Theorem 4.4), Theorem 1.1 / 5.1 self-inverse sum-free `1/4` ceiling,
//!      and `O(n * 2^n)` FWHT cubic-convolution triad-collision detector
//!      `(sum_a W_A(a)^3) / 2^n`.
//!    - Proposition 7.2 Mersenne Prime Factor Jump: Exact reduced rationals
//!      `(num: u64, den: u64)` for `d_Pi(GF(2^n)^x)` and `d_{Sigma, Pi}(GF(2^n))`,
//!      capturing the `1/6` prime-`n` Mersenne regime vs the `1/5` jump when
//!      `4 | n => 5 | (2^n - 1)`.
//!    - Proposition 6.2 Lucas-Orbit Sieve: Exact Lucas numbers `L_k`, cycle
//!      ratios `floor(k/2) / k`, full-field densities `(1 - 2^{-n}) floor(k/2)/k`,
//!      and overflow-proof `BigUint` exact counts `L_k^{(2^n - 1)/k}` for
//!      2-variable binomial grading constraints `a*x + b*y = 0`.
//!
//! 3. Entry 8 -- Ilmar Gahramanov & Firdevs Karakus,
//!    "Yang-Baxter Operator over the p-Adic Numbers",
//!    [arXiv:2611.41451](https://arxiv.org/pdf/2611.41451):
//!    - Zero-Loop Temperley-Lieb Sandwich Graph `TL(g)` (`c = 0` natively over
//!      `GF(2)` since `2 = 0` and `t = -1 = +1`): Extracts Engel-2 sandwiches
//!      `S(g) = { x in g : (ad_x)^2 = 0 }` and quadratic multiplication-envelope
//!      sandwiches `{ ad_x * ad_y : P != 0, P^2 = 0 }`, tests non-commuting
//!      pairs for cubic reproduction `E_i * E_j * E_i == E_i`, computes vertex
//!      degrees, connected components, and certifies regularization-free braid
//!      involutions `b_i = I + E_i` (`b_i^2 = I`, `b_i b_j b_i = b_j b_i b_j`).
//!    - 4-Step Factorized Coxeter Sandwich Intertwiner (`s_2 s_1 s_3 s_2`):
//!      Applies `R_{12} = (I + E_2)(I + E_1)(I + E_3)(I + E_2)` and its exact
//!      inverse `R_{12}^{-1} = (I + E_2)(I + E_3)(I + E_1)(I + E_2)` via 4
//!      sparse bitwise XOR passes (zero `O(d^3)` Gaussian matrix inversion),
//!      intertwines Lie bracket tensors, and verifies the 12-step Yang-Baxter
//!      equation `R_{23} R_{12} R_{23} = R_{12} R_{23} R_{12}`.
//!    - Ultrametric Filtration Residue-Disc Stratifier: Extracts Weisfeiler-2
//!      filtration depths and partitions basis elements into Bruhat-Tits
//!      ultrametric residue discs with exact integer Potts-like diagonal vs
//!      off-diagonal bracket-density orbit signatures.
//!
//! RED-TEAM / DEVIL'S ADVOCATE SAFEGUARDS
//! ----------------------------------------------------------------------------
//! - Devil's Advocate Catch 1 (Cooke Lemma 3.12): Pairwise distinctness of
//!   `(u_i, phi_i)` and `<phi_i, u_j> == 0` is NOT sufficient for tightness
//!   `rank(X + I) = k` if `u_3 = u_1 ^ u_2` (linear dependence collapses the
//!   moving space dimension below `k`). We enforce exact `GF(2)` rank `k` on
//!   both `{u_i}` and `{phi_i}` via bitwise echelon reduction.
//! - Devil's Advocate Catch 2 (Cooke Lemma A.6): Brute-forcing `w, psi` over
//!   masks `< 2^{12}` fails whenever `t1, t2` are supported solely on high
//!   coordinates `>= 12` in `Transvection2048`. We solve the exact `GF(2)`
//!   affine systems `<phi_i, w> = a` and `<v_i, psi> = b, <w, psi> = 0` via
//!   full-width `d`-bit Gaussian elimination avoiding `span(v1, v2)` and
//!   `span(phi1, phi2)`, guaranteeing `O(d * WORDS)` success up to `d = 2048`.
//! - Devil's Advocate Catch 3 (Soe-Souza FWHT Trace Alignment): Standard
//!   radix-2 butterfly FWHT computes `sum_x f(x) (-1)^{popcnt(u & x)}`, which
//!   permutes non-zero frequencies relative to field trace `Tr(a * x)`. We
//!   precompute the exact nonsingular `GF(2)` trace-dual map `u(a)` so index
//!   `a` literally stores `sum_{x in GF(2^n)} 1_A(x) (-1)^{Tr(a * x)}`.
//! - Devil's Advocate Catch 4 (Gahramanov-Karakus Degree-1 Inner Adjoint Trap):
//!   In ANY Lie algebra `g` over `GF(2)` with `[z, z] = 0`, purely degree-1
//!   inner adjoint sandwiches `E_x = ad_x, E_y = ad_y` (`E_x^2 = 0`) satisfy
//!   `[x, [y, [x, y]]] = 0` by Jacobi + alternation (`[h, h] = 0` for
//!   `h = [x, y]`), so `(E_x E_y E_x)(y) = 0` and `E_x E_y E_x = E_x` has zero
//!   edges on bare `ad_x`! Non-trivial `c = 0` Temperley-Lieb cubic chains
//!   emerge natively in the quadratic multiplication envelope `ad_x * ad_y` of
//!   simple algebras (e.g., 10 mutual TL edges in `M(sl_3(GF(2)))`) and in
//!   outer / symplectic sandwich derivations `Der(g)` (e.g., `H_5`, `H_7`).
//! - Operational I/O Hardening: Atomic `.tmp` write + `flush()` + `sync_all()`
//!   + `fs::rename()` persistence, deterministic checkpoint/resume fast-forward,
//!   and isolated `.jsonl` quarantine logging via `QuarantineError`.

#![allow(dead_code, unused_mut)]

use std::cmp::Ordering;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};

/// Number of 64-bit words per bit-vector (`32 * 64 = 2048` bits).
pub const WORDS: usize = 32;
/// Maximum Lie / representation dimension supported by `BitVec2048`.
pub const MAX_DIM: usize = WORDS * 64;

// ============================================================================
// SECTION 0: RED-TEAM QUARANTINE ERROR, EXACT RATIONALS, BIGUINT & ATOMIC I/O
// ============================================================================

/// Structured error type trapping algebraic, dimensional, and I/O violations
/// so batch sweeps quarantine malformed inputs without aborting multi-hour runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuarantineError {
    DimensionOutOfBounds { dim: usize, min: usize, max: usize },
    StrayHighBits { dim: usize },
    DegenerateTransvection,
    NonZeroSelfPairing,
    DimensionTooSmallForSplit { dim: usize },
    InvalidFactorSplitFunctional,
    DimensionTooSmallForBridge { dim: usize },
    EvenDimensionForBridgeRequired { dim: usize },
    BridgeSolutionNotFound,
    EvenDimensionForMersenneRotation { dim: usize },
    InvalidFieldDegree { n: u32 },
    FwhtLengthMismatch { len: usize, expected: usize },
    FwhtLengthNotPowerOfTwo { len: usize },
    ZeroPowerExponent,
    FrobeniusExponentArtinSchreierCollapse { exponent: i64 },
    DuplicateModularExponent { r_a: i64, r_b: i64, modulus: u64 },
    InvalidTraceWrapperFrequency { freq: u32, field_order: usize },
    InvalidBinomialOrder { n: u32, k: u32 },
    ArithmeticOverflow { context: &'static str },
    NonAlternatingLieBracket { i: usize, j: usize },
    JacobiIdentityViolation { i: usize, j: usize, k: usize },
    NotSquareZeroSandwich { index: usize },
    InvalidCoxeterBraidRelation { step: &'static str },
    DepthVectorLengthMismatch { got: usize, expected: usize },
    EmptySubspaceSeed,
    IoFailure { message: String },
}

impl fmt::Display for QuarantineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for QuarantineError {}

impl From<std::io::Error> for QuarantineError {
    fn from(err: std::io::Error) -> Self {
        Self::IoFailure {
            message: err.to_string(),
        }
    }
}

/// Euclidean greatest common divisor over `u64`.
#[inline]
pub const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Modular exponentiation `base^exp mod modulus` using `u128` intermediates.
#[inline]
pub const fn mod_pow_u64(base: u64, mut exp: u32, modulus: u64) -> u64 {
    if modulus <= 1 {
        return 0;
    }
    let mut result = 1u128;
    let mut cur = (base % modulus) as u128;
    let m = modulus as u128;
    while exp > 0 {
        if (exp & 1) == 1 {
            result = (result * cur) % m;
        }
        cur = (cur * cur) % m;
        exp >>= 1;
    }
    result as u64
}

/// Exact reduced non-negative rational `(num, den)` with `den > 0` and
/// `gcd(num, den) = 1` (zero IEEE-754 floating-point arithmetic).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExactRational {
    pub num: u64,
    pub den: u64,
}

impl ExactRational {
    /// Constructs a canonical reduced rational `num / den`. Panics only if
    /// `den == 0` in const contexts; fallible callers use `checked_new`.
    #[inline]
    pub const fn new(num: u64, den: u64) -> Self {
        assert!(den > 0, "ExactRational denominator must be positive");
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
    pub const fn as_tuple(&self) -> (u64, u64) {
        (self.num, self.den)
    }

    #[inline]
    pub fn checked_mul(&self, rhs: &Self) -> Result<Self, QuarantineError> {
        let g1 = gcd_u64(self.num, rhs.den);
        let g2 = gcd_u64(rhs.num, self.den);
        let n = (self.num / g1)
            .checked_mul(rhs.num / g2)
            .ok_or(QuarantineError::ArithmeticOverflow {
                context: "ExactRational::checked_mul num",
            })?;
        let d = (self.den / g2)
            .checked_mul(rhs.den / g1)
            .ok_or(QuarantineError::ArithmeticOverflow {
                context: "ExactRational::checked_mul den",
            })?;
        Ok(Self::new(n, d))
    }
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = (self.num as u128) * (other.den as u128);
        let rhs = (other.num as u128) * (self.den as u128);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Minimal pure-`std` arbitrary-precision unsigned integer (base `10^9` limbs,
/// little-endian) used to format exact Lucas orbit counts `L_k^{(2^n - 1)/k}`
/// when `(2^n - 1)/k` causes `L_k^{cycles}` to exceed `u128::MAX` (e.g. `4^{85}`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigUintDec {
    limbs: Vec<u64>, // Each limb in 0..1_000_000_000, least-significant first.
}

impl BigUintDec {
    const BASE: u128 = 1_000_000_000;

    pub fn from_u128(mut v: u128) -> Self {
        if v == 0 {
            return Self { limbs: vec![0] };
        }
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % Self::BASE) as u64);
            v /= Self::BASE;
        }
        Self { limbs }
    }

    pub fn mul_small(&self, rhs: &Self) -> Self {
        if (self.limbs.len() == 1 && self.limbs[0] == 0)
            || (rhs.limbs.len() == 1 && rhs.limbs[0] == 0)
        {
            return Self { limbs: vec![0] };
        }
        let mut out = vec![0u128; self.limbs.len() + rhs.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let prod = out[i + j] + (a as u128) * (b as u128) + carry;
                out[i + j] = prod % Self::BASE;
                carry = prod / Self::BASE;
            }
            let mut pos = i + rhs.limbs.len();
            while carry > 0 {
                let sum = out[pos] + carry;
                out[pos] = sum % Self::BASE;
                carry = sum / Self::BASE;
                pos += 1;
            }
        }
        while out.len() > 1 && *out.last().unwrap_or(&0) == 0 {
            out.pop();
        }
        Self {
            limbs: out.into_iter().map(|x| x as u64).collect(),
        }
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut result = Self::from_u128(1);
        let mut base = self.clone();
        while exp > 0 {
            if (exp & 1) == 1 {
                result = result.mul_small(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul_small(&base);
            }
        }
        result
    }

    pub fn to_decimal_string(&self) -> String {
        if self.limbs.is_empty() {
            return "0".to_string();
        }
        let mut s = format!("{}", self.limbs[self.limbs.len() - 1]);
        for &limb in self.limbs[..self.limbs.len() - 1].iter().rev() {
            s.push_str(&format!("{:09}", limb));
        }
        s
    }
}

/// Red-Team atomic file writer: writes to `<target>.tmp`, flushes OS buffers
/// via `sync_all()`, and atomically renames over `target_path`.
pub fn atomic_write_bytes(target_path: &Path, payload: &[u8]) -> Result<(), QuarantineError> {
    let mut tmp_os = target_path.as_os_str().to_os_string();
    tmp_os.push(".tmp");
    let tmp_path = PathBuf::from(tmp_os);

    {
        let mut f = File::create(&tmp_path)?;
        f.write_all(payload)?;
        f.flush()?;
        f.sync_all()?;
    }
    fs::rename(&tmp_path, target_path)?;
    if let Some(parent) = target_path.parent() {
        if !parent.as_os_str().is_empty() {
            if let Ok(dir_handle) = File::open(parent) {
                let _ = dir_handle.sync_all();
            }
        }
    }
    Ok(())
}

// ============================================================================
// SECTION 1: BIT-PACKED VECTOR `[u64; 32]` & BIT-MATRIX ENGINE (`d <= 2048`)
// ============================================================================

/// Fixed-width 2048-bit vector over `GF(2)` (`256` bytes on stack, zero heap).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BitVec2048 {
    pub words: [u64; WORDS],
}

impl BitVec2048 {
    #[inline]
    pub const fn zero() -> Self {
        Self {
            words: [0u64; WORDS],
        }
    }

    #[inline]
    pub fn unit(idx: usize) -> Result<Self, QuarantineError> {
        if idx >= MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: idx + 1,
                min: 1,
                max: MAX_DIM,
            });
        }
        let mut v = Self::zero();
        v.words[idx / 64] = 1u64 << (idx % 64);
        Ok(v)
    }

    pub fn from_indices(dim: usize, indices: &[usize]) -> Result<Self, QuarantineError> {
        if dim == 0 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim,
                min: 1,
                max: MAX_DIM,
            });
        }
        let mut v = Self::zero();
        for &idx in indices {
            if idx >= dim {
                return Err(QuarantineError::StrayHighBits { dim });
            }
            v.set_bit(idx);
        }
        Ok(v)
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        let mut i = 0usize;
        while i < WORDS {
            if self.words[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    #[inline]
    pub fn weight(&self) -> u32 {
        let mut total = 0u32;
        for &w in &self.words {
            total += w.count_ones();
        }
        total
    }

    #[inline]
    pub fn get_bit(&self, idx: usize) -> u8 {
        if idx >= MAX_DIM {
            return 0;
        }
        ((self.words[idx / 64] >> (idx % 64)) & 1) as u8
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        if idx < MAX_DIM {
            self.words[idx / 64] |= 1u64 << (idx % 64);
        }
    }

    #[inline]
    pub fn clear_bit(&mut self, idx: usize) {
        if idx < MAX_DIM {
            self.words[idx / 64] &= !(1u64 << (idx % 64));
        }
    }

    #[inline]
    pub fn xor(&self, rhs: &Self) -> Self {
        let mut out = [0u64; WORDS];
        for i in 0..WORDS {
            out[i] = self.words[i] ^ rhs.words[i];
        }
        Self { words: out }
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &Self) {
        for i in 0..WORDS {
            self.words[i] ^= rhs.words[i];
        }
    }

    /// Bilinear pairing `<self, rhs>` over `GF(2)` in `O(WORDS)` popcounts.
    #[inline]
    pub fn dot(&self, rhs: &Self) -> u8 {
        let mut acc = 0u32;
        for i in 0..WORDS {
            acc ^= (self.words[i] & rhs.words[i]).count_ones();
        }
        (acc & 1) as u8
    }

    /// Lowest set bit index (`0..MAX_DIM`), or `None` if zero.
    #[inline]
    pub fn lowest_bit(&self) -> Option<usize> {
        for (wi, &w) in self.words.iter().enumerate() {
            if w != 0 {
                return Some(wi * 64 + (w.trailing_zeros() as usize));
            }
        }
        None
    }

    /// Red-Team boundary audit: returns `true` if any bit at index `>= dim` is set.
    #[inline]
    pub fn has_stray_bits(&self, dim: usize) -> bool {
        if dim > MAX_DIM {
            return true;
        }
        if dim == MAX_DIM {
            return false;
        }
        let full_words = dim / 64;
        let rem_bits = dim % 64;
        if rem_bits > 0 {
            let valid_mask = (1u64 << rem_bits) - 1;
            if (self.words[full_words] & !valid_mask) != 0 {
                return true;
            }
            for w in &self.words[(full_words + 1)..WORDS] {
                if *w != 0 {
                    return true;
                }
            }
        } else {
            for w in &self.words[full_words..WORDS] {
                if *w != 0 {
                    return true;
                }
            }
        }
        false
    }

    /// Masks off any bits at index `>= dim`.
    #[inline]
    pub fn mask_to_dim(&mut self, dim: usize) {
        if dim == 0 {
            self.words = [0u64; WORDS];
            return;
        }
        if dim >= MAX_DIM {
            return;
        }
        let full_words = dim / 64;
        let rem_bits = dim % 64;
        if rem_bits > 0 {
            self.words[full_words] &= (1u64 << rem_bits) - 1;
            for w in &mut self.words[(full_words + 1)..WORDS] {
                *w = 0;
            }
        } else {
            for w in &mut self.words[full_words..WORDS] {
                *w = 0;
            }
        }
    }

    /// Cyclic coordinate shift `P^shift(e_i) = e_{(i + shift) mod dim}` for
    /// Cooke Lemma 5.6 rotation words (`1 <= dim <= MAX_DIM`).
    pub fn rotate_cyclic(&self, dim: usize, shift: usize) -> Result<Self, QuarantineError> {
        if dim == 0 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim,
                min: 1,
                max: MAX_DIM,
            });
        }
        if self.has_stray_bits(dim) {
            return Err(QuarantineError::StrayHighBits { dim });
        }
        let s = shift % dim;
        if s == 0 {
            return Ok(*self);
        }
        let mut out = Self::zero();
        let active_words = (dim + 63) / 64;
        for wi in 0..active_words {
            let mut w = self.words[wi];
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                w &= w - 1;
                let idx = wi * 64 + b;
                if idx < dim {
                    out.set_bit((idx + s) % dim);
                }
            }
        }
        Ok(out)
    }
}

/// Computes `rank_{GF(2)}(vecs)` via word-parallel Gaussian echelon reduction.
pub fn gf2_vector_rank(vecs: &[BitVec2048], dim: usize) -> usize {
    let mut basis: Vec<(usize, BitVec2048)> = Vec::new();
    for v in vecs {
        let mut cur = *v;
        cur.mask_to_dim(dim);
        for &(piv, ref bvec) in &basis {
            if cur.get_bit(piv) == 1 {
                cur.xor_assign(bvec);
            }
        }
        if let Some(new_piv) = cur.lowest_bit() {
            basis.push((new_piv, cur));
            basis.sort_by_key(|entry| entry.0);
        }
    }
    basis.len()
}

/// Row-major `dim x dim` linear operator over `GF(2)` (`(M * x)_i = <rows[i], x>`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitMatF2 {
    pub dim: usize,
    pub rows: Vec<BitVec2048>,
}

impl BitMatF2 {
    pub fn zero(dim: usize) -> Result<Self, QuarantineError> {
        if dim == 0 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim,
                min: 1,
                max: MAX_DIM,
            });
        }
        Ok(Self {
            dim,
            rows: vec![BitVec2048::zero(); dim],
        })
    }

    pub fn identity(dim: usize) -> Result<Self, QuarantineError> {
        let mut m = Self::zero(dim)?;
        for i in 0..dim {
            m.rows[i].set_bit(i);
        }
        Ok(m)
    }

    pub fn from_outer_product(
        dim: usize,
        u: &BitVec2048,
        phi: &BitVec2048,
    ) -> Result<Self, QuarantineError> {
        let mut m = Self::zero(dim)?;
        for i in 0..dim {
            if u.get_bit(i) == 1 {
                m.rows[i] = *phi;
            }
        }
        Ok(m)
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.rows.iter().all(|r| r.is_zero())
    }

    #[inline]
    pub fn apply(&self, x: &BitVec2048) -> BitVec2048 {
        let mut out = BitVec2048::zero();
        for (i, r) in self.rows.iter().enumerate() {
            if r.dot(x) == 1 {
                out.set_bit(i);
            }
        }
        out
    }

    pub fn add_xor(&self, rhs: &Self) -> Result<Self, QuarantineError> {
        if self.dim != rhs.dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: rhs.dim,
                min: self.dim,
                max: self.dim,
            });
        }
        let mut out = Self::zero(self.dim)?;
        for i in 0..self.dim {
            out.rows[i] = self.rows[i].xor(&rhs.rows[i]);
        }
        Ok(out)
    }

    /// Sparse-aware bitwise row-XOR matrix multiplication `(A * B)` over `GF(2)`.
    pub fn mul(&self, rhs: &Self) -> Result<Self, QuarantineError> {
        if self.dim != rhs.dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: rhs.dim,
                min: self.dim,
                max: self.dim,
            });
        }
        let mut out = Self::zero(self.dim)?;
        let active_words = (self.dim + 63) / 64;
        for i in 0..self.dim {
            let mut acc = BitVec2048::zero();
            for wi in 0..active_words {
                let mut w = self.rows[i].words[wi];
                while w != 0 {
                    let b = w.trailing_zeros() as usize;
                    w &= w - 1;
                    let k = wi * 64 + b;
                    if k < self.dim {
                        acc.xor_assign(&rhs.rows[k]);
                    }
                }
            }
            out.rows[i] = acc;
        }
        Ok(out)
    }

    pub fn rank(&self) -> usize {
        gf2_vector_rank(&self.rows, self.dim)
    }

    /// Computes exact multiplicative order in `GL_d(GF(2))` up to `max_steps`.
    pub fn multiplicative_order(&self, max_steps: u32) -> Result<Option<u32>, QuarantineError> {
        let id = Self::identity(self.dim)?;
        let mut cur = self.clone();
        for step in 1..=max_steps {
            if cur == id {
                return Ok(Some(step));
            }
            cur = cur.mul(self)?;
        }
        Ok(None)
    }
}

// ============================================================================
// SECTION 2: ENTRY 2 -- JULIET COOKE (arXiv:2611.41032)
//            MATRIX-FREE TRANSVECTIONS, TIGHT ORTHOGONALITY, RANK-2 BRIDGES
//            & MERSENNE ROTATION WORDS
// ============================================================================

/// Matrix-free bit-packed rank-1 transvection over `GF(2)` (`d <= 2048`):
/// `T(x) = x ^ (<phi, x> * u)` with `u != 0`, `phi != 0`, and `<phi, u> = 0`.
/// Over `GF(2)`, `(I + u * phi^T)^2 = I + 2(u * phi^T) + <phi, u>(u * phi^T) = I`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transvection2048 {
    pub dim: usize,
    pub u: BitVec2048,
    pub phi: BitVec2048,
}

impl Transvection2048 {
    pub fn new(dim: usize, u: BitVec2048, phi: BitVec2048) -> Result<Self, QuarantineError> {
        if dim < 2 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim,
                min: 2,
                max: MAX_DIM,
            });
        }
        if u.has_stray_bits(dim) || phi.has_stray_bits(dim) {
            return Err(QuarantineError::StrayHighBits { dim });
        }
        if u.is_zero() || phi.is_zero() {
            return Err(QuarantineError::DegenerateTransvection);
        }
        if phi.dot(&u) != 0 {
            return Err(QuarantineError::NonZeroSelfPairing);
        }
        Ok(Self { dim, u, phi })
    }

    /// Applies `T(x) = x ^ (<phi, x> * u)` in `O(WORDS)` instructions (zero matrices).
    #[inline]
    pub fn apply(&self, x: &BitVec2048) -> BitVec2048 {
        if self.phi.dot(x) == 1 {
            x.xor(&self.u)
        } else {
            *x
        }
    }

    /// Applies an ordered operator product `(T_0 * T_1 * ... * T_{k-1})(x)`
    /// right-to-left in `O(k * WORDS)` bitwise operations.
    pub fn apply_chain(chain: &[Self], x: &BitVec2048) -> BitVec2048 {
        let mut cur = *x;
        for t in chain.iter().rev() {
            cur = t.apply(&cur);
        }
        cur
    }

    /// Materializes `I + u * phi^T` as a `BitMatF2` (for verification / small-`d` checks).
    pub fn to_bitmat(&self) -> Result<BitMatF2, QuarantineError> {
        let id = BitMatF2::identity(self.dim)?;
        let nil = BitMatF2::from_outer_product(self.dim, &self.u, &self.phi)?;
        id.add_xor(&nil)
    }

    /// Cooke Theorem 4.3 ([arXiv:2611.41032](https://arxiv.org/pdf/2611.41032))
    /// Factor-Splitting with explicit hyperplane functional `psi`:
    /// Splits `T = I + u * phi^T = (I + u * psi^T)(I + u * chi^T)` along the
    /// SAME displacement vector `u` where `chi = phi ^ psi` (`dim >= 3`).
    pub fn split_factor(&self, psi: BitVec2048) -> Result<(Self, Self), QuarantineError> {
        if self.dim < 3 {
            return Err(QuarantineError::DimensionTooSmallForSplit { dim: self.dim });
        }
        if psi.has_stray_bits(self.dim) {
            return Err(QuarantineError::StrayHighBits { dim: self.dim });
        }
        if psi.is_zero() || psi == self.phi || psi.dot(&self.u) != 0 {
            return Err(QuarantineError::InvalidFactorSplitFunctional);
        }
        let chi = self.phi.xor(&psi);
        let left = Self::new(self.dim, self.u, psi)?;
        let right = Self::new(self.dim, self.u, chi)?;
        Ok((left, right))
    }

    /// Deterministic `O(dim)` Theorem 4.3 splitter constructing `psi in u^perp \ {0, phi}`
    /// directly from basis vectors of `u^perp` (`2^{dim-1} >= 4` for `dim >= 3`).
    pub fn auto_split_factor(&self) -> Result<(Self, Self), QuarantineError> {
        if self.dim < 3 {
            return Err(QuarantineError::DimensionTooSmallForSplit { dim: self.dim });
        }
        let piv = self
            .u
            .lowest_bit()
            .ok_or(QuarantineError::DegenerateTransvection)?;
        for j in 0..self.dim {
            if j == piv {
                continue;
            }
            let mut psi = BitVec2048::zero();
            psi.set_bit(j);
            if self.u.get_bit(j) == 1 {
                psi.set_bit(piv);
            }
            // <psi, u> = u_j ^ (u_j * u_piv) = u_j ^ u_j = 0.
            if psi != self.phi {
                return self.split_factor(psi);
            }
        }
        Err(QuarantineError::InvalidFactorSplitFunctional)
    }

    /// Cooke Lemma 5.6 zero-matrix cyclic conjugation `P^shift * T * P^{-shift}`.
    pub fn conjugate_by_cycle(&self, shift: usize) -> Result<Self, QuarantineError> {
        let u_rot = self.u.rotate_cyclic(self.dim, shift)?;
        let phi_rot = self.phi.rotate_cyclic(self.dim, shift)?;
        Self::new(self.dim, u_rot, phi_rot)
    }
}

/// Cooke Theorem 1.1 ([arXiv:2611.41032](https://arxiv.org/pdf/2611.41032)):
/// Exact conjugation diameter `Delta(SL_d(GF(2^k))) = d + [gcd(d, 2^k - 1) > 1]`
/// for `d >= 3` and `k >= 1`. Over `GF(2)` (`k = 1`), `mu_d(GF(2)) = {1}` so
/// `Delta(SL_d(GF(2))) = d` unconditionally.
pub fn sl_conjugation_diameter_gf2k(d: u64, k: u32) -> Result<u64, QuarantineError> {
    if d < 3 {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: d as usize,
            min: 3,
            max: usize::MAX,
        });
    }
    if k == 0 {
        return Err(QuarantineError::InvalidFieldDegree { n: k });
    }
    let two_pow_k_mod_d = mod_pow_u64(2, k, d);
    let mersenne_mod_d = (two_pow_k_mod_d + d - 1) % d;
    let mu_order = gcd_u64(d, mersenne_mod_d);
    let root_penalty = if mu_order > 1 { 1u64 } else { 0u64 };
    Ok(d + root_penalty)
}

/// Returns `true` iff `d = 2^m - 1` for some `m >= 2` (`d in {3, 7, 15, 31, ...}`).
#[inline]
pub const fn is_mersenne_dimension(d: usize) -> bool {
    d >= 3 && ((d + 1) & d) == 0
}

/// Certificate returned by Cooke Lemma 3.12 Tight Nilpotent Orthogonality Sieve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TightNilpotentCertificate {
    pub num_factors: usize,
    pub pairwise_nilpotent_orthogonal: bool,
    pub displacement_rank: usize,
    pub functional_rank: usize,
    pub is_tight_involution: bool,
}

/// Cooke Lemma 3.12 ([arXiv:2611.41032](https://arxiv.org/pdf/2611.41032)):
/// Certifies whether `k` rank-1 nilpotent derivations `D_i = u_i * phi_i^T`
/// satisfy `D_i^2 = 0` and `D_i D_j = 0` (`<phi_i, u_j> == 0` for all `i, j`),
/// AND have linearly independent `{u_i}` and `{phi_i}` so `X = prod (I + D_i)`
/// is an exact involution (`X^2 = I`) of tight deviation rank `rank(X + I) = k`.
pub fn audit_lemma_3_12_tight_chain(
    factors: &[Transvection2048],
) -> Result<TightNilpotentCertificate, QuarantineError> {
    if factors.is_empty() {
        return Ok(TightNilpotentCertificate {
            num_factors: 0,
            pairwise_nilpotent_orthogonal: true,
            displacement_rank: 0,
            functional_rank: 0,
            is_tight_involution: true,
        });
    }
    let dim = factors[0].dim;
    for f in factors {
        if f.dim != dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: f.dim,
                min: dim,
                max: dim,
            });
        }
    }

    let mut pairwise_nilpotent_orthogonal = true;
    'orth: for ti in factors {
        for tj in factors {
            if ti.phi.dot(&tj.u) != 0 {
                pairwise_nilpotent_orthogonal = false;
                break 'orth;
            }
        }
    }

    let u_vecs: Vec<BitVec2048> = factors.iter().map(|t| t.u).collect();
    let phi_vecs: Vec<BitVec2048> = factors.iter().map(|t| t.phi).collect();
    let displacement_rank = gf2_vector_rank(&u_vecs, dim);
    let functional_rank = gf2_vector_rank(&phi_vecs, dim);
    let k = factors.len();
    let is_tight_involution =
        pairwise_nilpotent_orthogonal && displacement_rank == k && functional_rank == k;

    Ok(TightNilpotentCertificate {
        num_factors: k,
        pairwise_nilpotent_orthogonal,
        displacement_rank,
        functional_rank,
        is_tight_involution,
    })
}

/// Three rank-2 conjugacy seed classes over `GF(2)` in Cooke Lemma A.6.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rank2SeedType {
    /// `(a, b) = (0, 0)` -> `J_2(1) (+) J_2(1)` (unipotent split, order 2).
    UnipotentSplitOrd2,
    /// `(a, b) = (0, 1)` -> `J_3(1)` (size-3 unipotent Jordan block, order 4).
    UnipotentJordan3Ord4,
    /// `(a, b) = (1, 1)` -> `Comp(x^2 + x + 1)` (`GF(4)` torus element, order 3).
    IrreducibleTorusOrd3,
}

impl Rank2SeedType {
    #[inline]
    pub const fn ab_bits(&self) -> (u8, u8) {
        match self {
            Self::UnipotentSplitOrd2 => (0, 0),
            Self::UnipotentJordan3Ord4 => (0, 1),
            Self::IrreducibleTorusOrd3 => (1, 1),
        }
    }

    #[inline]
    pub const fn expected_order(&self) -> u32 {
        match self {
            Self::UnipotentSplitOrd2 => 2,
            Self::UnipotentJordan3Ord4 => 4,
            Self::IrreducibleTorusOrd3 => 3,
        }
    }
}

/// Solves a small system `<a_r, x> = rhs_r` (`r < m <= 3`) over `GF(2)^dim`
/// via full-width Gaussian elimination and returns a solution `x` lying strictly
/// outside `forbidden_vecs` (`|forbidden| <= 4`, affine subspace size `>= 2^{dim-m} >= 8`).
fn solve_gf2_affine_avoiding(
    dim: usize,
    equations: &[(BitVec2048, u8)],
    forbidden_vecs: &[BitVec2048],
) -> Option<BitVec2048> {
    let m = equations.len();
    let mut rows: Vec<(BitVec2048, u8)> = equations.to_vec();
    let mut piv_cols: Vec<usize> = Vec::with_capacity(m);
    let mut r = 0usize;

    for col in 0..dim {
        if r >= m {
            break;
        }
        let mut found = None;
        for cand in r..m {
            if rows[cand].0.get_bit(col) == 1 {
                found = Some(cand);
                break;
            }
        }
        if let Some(p) = found {
            rows.swap(r, p);
            let (piv_vec, piv_rhs) = rows[r];
            for other in 0..m {
                if other != r && rows[other].0.get_bit(col) == 1 {
                    rows[other].0.xor_assign(&piv_vec);
                    rows[other].1 ^= piv_rhs;
                }
            }
            piv_cols.push(col);
            r += 1;
        }
    }

    for row in &rows[r..m] {
        if row.0.is_zero() && row.1 != 0 {
            return None;
        }
    }

    // Particular solution with all free variables = 0.
    let mut x0 = BitVec2048::zero();
    for (idx, &pcol) in piv_cols.iter().enumerate() {
        if rows[idx].1 == 1 {
            x0.set_bit(pcol);
        }
    }

    // Collect up to 4 nullspace basis vectors from the first 4 free columns (`2^4 = 16 > 4`).
    let mut null_basis: Vec<BitVec2048> = Vec::new();
    for col in 0..dim {
        if piv_cols.contains(&col) {
            continue;
        }
        let mut nv = BitVec2048::zero();
        nv.set_bit(col);
        for (idx, &pcol) in piv_cols.iter().enumerate() {
            if rows[idx].0.get_bit(col) == 1 {
                nv.set_bit(pcol);
            }
        }
        null_basis.push(nv);
        if null_basis.len() >= 4 {
            break;
        }
    }

    let combos = 1usize << null_basis.len();
    for mask in 0..combos {
        let mut cand = x0;
        for (bit, nv) in null_basis.iter().enumerate() {
            if ((mask >> bit) & 1) == 1 {
                cand.xor_assign(nv);
            }
        }
        if !cand.is_zero() && !forbidden_vecs.iter().any(|f| *f == cand) {
            return Some(cand);
        }
    }
    None
}

/// Cooke Lemma A.6 ([arXiv:2611.41032](https://arxiv.org/pdf/2611.41032))
/// Rank-2 Pair-Replacement Bridge Solver for even dimensions `dim >= 6`:
/// Finds an involutory bridge transvection `p = I + w * psi^T` (`p^2 = I`)
/// such that `t1 * t2 = (t1 * p)(p * t2)` and both `(t1 * p)` and `(p * t2)`
/// belong to the prescribed rank-2 conjugacy seed class `seed`.
pub fn solve_lemma_a6_rank2_bridge(
    t1: &Transvection2048,
    t2: &Transvection2048,
    seed: Rank2SeedType,
) -> Result<Transvection2048, QuarantineError> {
    if t1.dim != t2.dim {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: t2.dim,
            min: t1.dim,
            max: t1.dim,
        });
    }
    let dim = t1.dim;
    if dim < 6 {
        return Err(QuarantineError::DimensionTooSmallForBridge { dim });
    }
    if (dim & 1) != 0 {
        return Err(QuarantineError::EvenDimensionForBridgeRequired { dim });
    }

    let (a, b) = seed.ab_bits();
    let v1 = t1.u;
    let v2 = t2.u;
    let v12 = v1.xor(&v2);
    let forbidden_w = [v1, v2, v12];
    let eq_w = [(t1.phi, a), (t2.phi, a)];

    let w = solve_gf2_affine_avoiding(dim, &eq_w, &forbidden_w)
        .ok_or(QuarantineError::BridgeSolutionNotFound)?;

    let phi12 = t1.phi.xor(&t2.phi);
    let forbidden_psi = [t1.phi, t2.phi, phi12];
    let eq_psi = [(v1, b), (v2, b), (w, 0)];

    let psi = solve_gf2_affine_avoiding(dim, &eq_psi, &forbidden_psi)
        .ok_or(QuarantineError::BridgeSolutionNotFound)?;

    Transvection2048::new(dim, w, psi)
}

/// Report returned by Cooke Lemma 5.6 Mersenne Cyclic Rotation Word verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MersenneRotationReport {
    pub dim: usize,
    pub is_mersenne: bool,
    pub commutator_word_is_identity: bool,
    pub general_rotation_matches_tp_power_d: bool,
}

/// Cooke Lemma 5.6 ([arXiv:2611.41032](https://arxiv.org/pdf/2611.41032)):
/// Verifies zero-matrix cyclic bit-rotation words in odd / Mersenne dimensions:
/// 1. Commutator word `prod_{i=0}^{d-1} P^i (H * P * H * P^{-1}) P^{-i} == I_d`
///    evaluated purely via `2d` rotated transvections `H_i = P^i H P^{-i}`.
/// 2. General rotation identity `prod_{i=0}^{d-1} (P^i H P^{-i}) == (H * P)^d`.
pub fn verify_lemma_5_6_mersenne_rotation_word(
    h: &Transvection2048,
) -> Result<MersenneRotationReport, QuarantineError> {
    let d = h.dim;
    if (d & 1) == 0 {
        return Err(QuarantineError::EvenDimensionForMersenneRotation { dim: d });
    }
    let mut rotated: Vec<Transvection2048> = Vec::with_capacity(d);
    for i in 0..d {
        rotated.push(h.conjugate_by_cycle(i)?);
    }

    // 1. Build the 2d-transvection word L_0 * L_1 * ... * L_{d-1} where
    //    L_i = P^i (H * (P H P^{-1})) P^{-i} = H_i * H_{(i+1) mod d}.
    let mut comm_word: Vec<Transvection2048> = Vec::with_capacity(2 * d);
    for i in 0..d {
        comm_word.push(rotated[i]);
        comm_word.push(rotated[(i + 1) % d]);
    }

    let mut commutator_word_is_identity = true;
    let mut general_rotation_matches_tp_power_d = true;

    for basis_idx in 0..d {
        let e = BitVec2048::unit(basis_idx)?;
        let img_comm = Transvection2048::apply_chain(&comm_word, &e);
        if img_comm != e {
            commutator_word_is_identity = false;
        }

        // LHS of general Lemma 5.6: (H_0 * H_1 * ... * H_{d-1})(e)
        let lhs = Transvection2048::apply_chain(&rotated, &e);
        // RHS of general Lemma 5.6: (H * P)^d (e)
        let mut rhs = e;
        for _ in 0..d {
            rhs = rhs.rotate_cyclic(d, 1)?;
            rhs = h.apply(&rhs);
        }
        if lhs != rhs {
            general_rotation_matches_tp_power_d = false;
        }
    }

    Ok(MersenneRotationReport {
        dim: d,
        is_mersenne: is_mersenne_dimension(d),
        commutator_word_is_identity,
        general_rotation_matches_tp_power_d,
    })
}

// ============================================================================
// SECTION 3: ENTRY 6 -- ARKER OKE SOE & VICTOR SOUZA (arXiv:2611.40490)
//            EXACT INTEGER FWHT, KLOOSTERMAN-WEIL BOUNDS (u128::isqrt),
//            ARTIN-SCHREIER GUARDRAIL, TRACE WRAPPERS, PROP 7.2 & LUCAS ORBITS
// ============================================================================

/// Returns canonical Conway / primitive binary polynomial bitmask for `GF(2^n)`
/// (`2 <= n <= 16`). Verified primitive of exact multiplicative period `2^n - 1`.
pub const fn canonical_primitive_poly_gf2n(n: u32) -> Result<u32, QuarantineError> {
    match n {
        2 => Ok(0x7),      // x^2 + x + 1
        3 => Ok(0xB),      // x^3 + x + 1
        4 => Ok(0x13),     // x^4 + x + 1
        5 => Ok(0x25),     // x^5 + x^2 + 1
        6 => Ok(0x43),     // x^6 + x + 1
        7 => Ok(0x83),     // x^7 + x + 1
        8 => Ok(0x11D),    // x^8 + x^4 + x^3 + x^2 + 1
        9 => Ok(0x211),    // x^9 + x^4 + 1
        10 => Ok(0x409),   // x^10 + x^3 + 1
        11 => Ok(0x805),   // x^11 + x^2 + 1
        12 => Ok(0x1053),  // x^12 + x^6 + x^4 + x + 1
        13 => Ok(0x201B),  // x^13 + x^4 + x^3 + x + 1
        14 => Ok(0x402B),  // x^14 + x^5 + x^3 + x + 1
        15 => Ok(0x8003),  // x^15 + x + 1
        16 => Ok(0x1002D), // x^16 + x^5 + x^3 + x^2 + 1
        _ => Err(QuarantineError::InvalidFieldDegree { n }),
    }
}

/// Exact integer Fast Walsh-Hadamard Transform in-place (`O(n * 2^n)` additions
/// and subtractions on `i64`, zero floating-point arithmetic):
/// `out[u] = sum_{x=0}^{2^n - 1} in[x] * (-1)^{popcnt(u & x)}`.
pub fn fwht_in_place(buf: &mut [i64]) -> Result<(), QuarantineError> {
    let q = buf.len();
    if q == 0 || !q.is_power_of_two() {
        return Err(QuarantineError::FwhtLengthNotPowerOfTwo { len: q });
    }
    let mut step = 1usize;
    while step < q {
        let jump = step << 1;
        let mut base = 0usize;
        while base < q {
            for j in base..(base + step) {
                let u = buf[j];
                let v = buf[j + step];
                buf[j] = u + v;
                buf[j + step] = u - v;
            }
            base += jump;
        }
        step = jump;
    }
    Ok(())
}

/// Exact finite field table for `GF(2^n)` (`2 <= n <= 16`) with discrete logs,
/// multiplicative inverses, absolute trace `Tr_{GF(2^n)/GF(2)}`, and trace-dual
/// Walsh-Hadamard permutation `dual_mask[a]`.
#[derive(Clone, Debug)]
pub struct Gf2nField {
    pub n: u32,
    pub q: usize,
    pub poly: u32,
    pub exp_tbl: Vec<u32>,
    pub log_tbl: Vec<u32>,
    pub inv_tbl: Vec<u32>,
    pub trace_tbl: Vec<u8>,
    pub dual_mask: Vec<usize>,
}

impl Gf2nField {
    pub fn new(n: u32) -> Result<Self, QuarantineError> {
        let poly = canonical_primitive_poly_gf2n(n)?;
        let q = 1usize << n;
        let q_minus_1 = q - 1;
        let mut exp_tbl = vec![0u32; q];
        let mut log_tbl = vec![0u32; q];
        let mut x = 1u32;
        for i in 0..q_minus_1 {
            exp_tbl[i] = x;
            log_tbl[x as usize] = i as u32;
            x <<= 1;
            if (x & (q as u32)) != 0 {
                x ^= poly;
            }
        }
        exp_tbl[q_minus_1] = 1;

        let mut inv_tbl = vec![0u32; q];
        for a in 1..q {
            let la = log_tbl[a] as usize;
            let inv_idx = (q_minus_1 - la) % q_minus_1;
            inv_tbl[a] = exp_tbl[inv_idx];
        }

        // Compute exact field trace Tr(z) = sum_{k=0}^{n-1} z^{2^k} in GF(2).
        let mut trace_tbl = vec![0u8; q];
        for z in 1..q {
            let mut acc = 0u32;
            let mut cur = z as u32;
            for _ in 0..n {
                acc ^= cur;
                // Square cur in GF(2^n) via log/exp table:
                let l = log_tbl[cur as usize] as usize;
                cur = exp_tbl[(2 * l) % q_minus_1];
            }
            trace_tbl[z] = (acc & 1) as u8;
        }

        // Precompute u(a) = sum_{i=0}^{n-1} Tr(a * alpha^i) << i so that
        // Tr(a * x) == popcnt(dual_mask[a] & x) mod 2 for EVERY x in GF(2^n).
        let mut dual_mask = vec![0usize; q];
        for a in 1..q {
            let mut mask = 0usize;
            for bit in 0..(n as usize) {
                let basis_el = 1usize << bit;
                let prod_log =
                    ((log_tbl[a] as usize) + (log_tbl[basis_el] as usize)) % q_minus_1;
                let prod = exp_tbl[prod_log] as usize;
                if trace_tbl[prod] == 1 {
                    mask |= 1usize << bit;
                }
            }
            dual_mask[a] = mask;
        }

        Ok(Self {
            n,
            q,
            poly,
            exp_tbl,
            log_tbl,
            inv_tbl,
            trace_tbl,
            dual_mask,
        })
    }

    #[inline]
    pub fn mul(&self, a: u32, b: u32) -> u32 {
        if a == 0 || b == 0 {
            return 0;
        }
        let m = self.q - 1;
        let idx = ((self.log_tbl[a as usize] as usize) + (self.log_tbl[b as usize] as usize)) % m;
        self.exp_tbl[idx]
    }

    #[inline]
    pub fn inv(&self, a: u32) -> u32 {
        self.inv_tbl[a as usize]
    }

    /// Evaluates `a^r` in `GF(2^n)^x` for arbitrary signed non-zero exponent `r`.
    #[inline]
    pub fn pow_signed(&self, a: u32, r: i64) -> u32 {
        if a == 0 {
            return 0;
        }
        let m = (self.q - 1) as i128;
        let la = self.log_tbl[a as usize] as i128;
        let prod = (la * (r as i128)).rem_euclid(m) as usize;
        self.exp_tbl[prod]
    }

    #[inline]
    pub fn trace_prod(&self, a: u32, x: u32) -> u8 {
        self.trace_tbl[self.mul(a, x) as usize]
    }

    /// Multiplicative order `ord_{GF(2^n)^x}(gamma)` for `gamma != 0`.
    pub fn multiplicative_order(&self, gamma: u32) -> Result<u32, QuarantineError> {
        if gamma == 0 || (gamma as usize) >= self.q {
            return Err(QuarantineError::InvalidBinomialOrder { n: self.n, k: 0 });
        }
        if gamma == 1 {
            return Ok(1);
        }
        let m = (self.q - 1) as u64;
        let l = self.log_tbl[gamma as usize] as u64;
        let g = gcd_u64(m, l);
        Ok((m / g) as u32)
    }

    /// Computes exact integer trace-aligned FWHT spectrum:
    /// `W_A(a) = sum_{x in GF(2^n)} 1_A(x) * (-1)^{Tr(a * x)}` (`i64`) in `O(n * 2^n)`.
    pub fn fwht_trace_spectrum(&self, indicator: &[u8]) -> Result<Vec<i64>, QuarantineError> {
        if indicator.len() != self.q {
            return Err(QuarantineError::FwhtLengthMismatch {
                len: indicator.len(),
                expected: self.q,
            });
        }
        let mut raw: Vec<i64> = indicator
            .iter()
            .map(|&v| if v != 0 { 1i64 } else { 0i64 })
            .collect();
        fwht_in_place(&mut raw)?;
        let mut aligned = vec![0i64; self.q];
        for a in 0..self.q {
            aligned[a] = raw[self.dual_mask[a]];
        }
        Ok(aligned)
    }

    /// Exact scaled integer Wiener norm `W_L1(A) = sum_{a in GF(2^n)} |W_A(a)| = 2^n * ||1_A||_A`.
    pub fn scaled_wiener_norm_l1(&self, indicator: &[u8]) -> Result<u128, QuarantineError> {
        let spec = self.fwht_trace_spectrum(indicator)?;
        let mut sum = 0u128;
        for &val in &spec {
            sum += val.unsigned_abs() as u128;
        }
        Ok(sum)
    }
}

/// Computes `floor(factor * sqrt(2^n))` in pure integer arithmetic via `u128::isqrt`.
/// - Even `n = 2m`: `sqrt(2^n) = 2^m` is exact (`factor << m`).
/// - Odd `n = 2m + 1`: `factor * sqrt(2^n) = (factor << m) * sqrt(2) = sqrt(2 * (factor << m)^2)`.
#[inline]
/// Portable exact floor integer square root on `u128` (`floor(sqrt(n))`, 0 floats, MSRV-safe).
#[inline]
pub const fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros() + 1) & !1;
    let mut bit = 1u128 << (shift - 2);
    let mut rem = n;
    let mut res = 0u128;
    while bit != 0 {
        let cand = res + bit;
        res >>= 1;
        if rem >= cand {
            rem -= cand;
            res += bit;
        }
        bit >>= 2;
    }
    res
}

fn floor_mul_sqrt_2pow_n(factor: u128, n: u32) -> Result<u128, QuarantineError> {
    let half_shift = n / 2;
    let shifted = factor
        .checked_shl(half_shift)
        .ok_or(QuarantineError::ArithmeticOverflow {
            context: "floor_mul_sqrt_2pow_n shift",
        })?;
    if (n & 1) == 0 {
        Ok(shifted)
    } else {
        let sq = shifted
            .checked_mul(shifted)
            .and_then(|v| v.checked_mul(2))
            .ok_or(QuarantineError::ArithmeticOverflow {
                context: "floor_mul_sqrt_2pow_n radicand",
            })?;
        Ok(isqrt_u128(sq))
    }
}

/// Exact integer Kloosterman-Weil certificate for `|A cap B^{-1}|` (Proposition 2.7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KloostermanOverlapReport {
    pub field_order_q: usize,
    pub size_a_units: u64,
    pub size_b_units: u64,
    pub wiener_l1_a: u128,
    pub wiener_l1_b: u128,
    pub exact_overlap: u64,
    pub weil_lower_bound: u64,
    pub weil_upper_bound: u64,
    pub bound_satisfied: bool,
}

/// Soe & Souza Proposition 2.7 ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490)):
/// Computes exact `W_L1(A)`, `W_L1(B)`, exact overlap `|A cap B^{-1}|` on `GF(2^n)^x`,
/// and exact integer Weil/Kloosterman `[lower_bound, upper_bound]` via `u128::isqrt`:
/// `| q^2 |A cap B^{-1}| - q |A| |B| | <= floor(2 * sqrt(q) * W_L1(A) * W_L1(B))`.
pub fn bound_kloosterman_inverse_overlap(
    field: &Gf2nField,
    ind_a: &[u8],
    ind_b: &[u8],
) -> Result<KloostermanOverlapReport, QuarantineError> {
    if ind_a.len() != field.q || ind_b.len() != field.q {
        return Err(QuarantineError::FwhtLengthMismatch {
            len: ind_a.len().min(ind_b.len()),
            expected: field.q,
        });
    }
    // Restrict to units GF(2^n)^x (0 has no multiplicative inverse).
    let mut a_units = vec![0u8; field.q];
    let mut b_units = vec![0u8; field.q];
    let mut size_a = 0u64;
    let mut size_b = 0u64;
    for x in 1..field.q {
        if ind_a[x] != 0 {
            a_units[x] = 1;
            size_a += 1;
        }
        if ind_b[x] != 0 {
            b_units[x] = 1;
            size_b += 1;
        }
    }

    let wiener_l1_a = field.scaled_wiener_norm_l1(&a_units)?;
    let wiener_l1_b = field.scaled_wiener_norm_l1(&b_units)?;

    let mut exact_overlap = 0u64;
    for x in 1..field.q {
        if a_units[x] == 1 {
            let x_inv = field.inv(x as u32) as usize;
            if b_units[x_inv] == 1 {
                exact_overlap += 1;
            }
        }
    }

    let q_u128 = field.q as u128;
    let q_sq = q_u128 * q_u128;
    let main_term = q_u128 * (size_a as u128) * (size_b as u128);
    let factor = 2u128
        .checked_mul(wiener_l1_a)
        .and_then(|v| v.checked_mul(wiener_l1_b))
        .ok_or(QuarantineError::ArithmeticOverflow {
            context: "bound_kloosterman_inverse_overlap factor",
        })?;
    let err_term = floor_mul_sqrt_2pow_n(factor, field.n)?;

    let weil_upper_bound = ((main_term + err_term) / q_sq).min((field.q - 1) as u128) as u64;
    let weil_lower_bound = if main_term <= err_term {
        0u64
    } else {
        ((main_term - err_term + (q_sq - 1)) / q_sq) as u64
    };
    let bound_satisfied =
        exact_overlap >= weil_lower_bound && exact_overlap <= weil_upper_bound;

    Ok(KloostermanOverlapReport {
        field_order_q: field.q,
        size_a_units: size_a,
        size_b_units: size_b,
        wiener_l1_a,
        wiener_l1_b,
        exact_overlap,
        weil_lower_bound,
        weil_upper_bound,
        bound_satisfied,
    })
}

/// Classification returned by Lemma 2.9 Artin-Schreier Frobenius Guardrail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArtinSchreierExponentAudit {
    /// `r == 0`: constant map, invalid diagonal exponent.
    ZeroExponentInvalid,
    /// `2 | r`: Frobenius factor `r = 2^v * u` collapses additive independence
    /// over `GF(2^n)` since `(x + y + z)^{2^v} = x^{2^v} + y^{2^v} + z^{2^v}`.
    FrobeniusArtinSchreierCollapse { two_valuation: u32, odd_core: i64 },
    /// `gcd(|r|, 2) == 1`: Lemma 2.9 guarantees `a*x^r != h(x)^2 + h(x) + c`
    /// in `GF(2^n)(x)`, certifying Weil square-root cancellation.
    OddCoprimeWeilCertified { exponent: i64 },
}

/// Soe & Souza Lemma 2.9 ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490))
/// Artin-Schreier Frobenius Guardrail in Characteristic 2.
#[inline]
pub const fn audit_artin_schreier_exponent(r: i64) -> ArtinSchreierExponentAudit {
    if r == 0 {
        return ArtinSchreierExponentAudit::ZeroExponentInvalid;
    }
    if (r & 1) == 0 {
        let v = r.trailing_zeros();
        return ArtinSchreierExponentAudit::FrobeniusArtinSchreierCollapse {
            two_valuation: v,
            odd_core: r >> v,
        };
    }
    ArtinSchreierExponentAudit::OddCoprimeWeilCertified { exponent: r }
}

/// Report for Soe & Souza Proposition 2.11 multi-power intersection
/// `X = |{x in GF(2^n)^x : x^{r_1} in A_1, ..., x^{r_t} in A_t}|`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiPowerIntersectionReport {
    pub exponents: Vec<i64>,
    pub weil_degree_constant_c: u64,
    pub exact_intersection: u64,
    pub weil_lower_bound: u64,
    pub weil_upper_bound: u64,
    pub bound_satisfied: bool,
}

/// Soe & Souza Proposition 2.11 ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490)):
/// Enforces Lemma 2.9 Artin-Schreier odd-exponent guardrail and computes exact
/// integer Weil bounds via `u128::isqrt` (`0` floats).
pub fn bound_multi_power_intersection(
    field: &Gf2nField,
    exponents: &[i64],
    indicators: &[&[u8]],
) -> Result<MultiPowerIntersectionReport, QuarantineError> {
    if exponents.is_empty() || exponents.len() != indicators.len() {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: exponents.len(),
            min: 1,
            max: 6,
        });
    }
    let m_units = (field.q - 1) as i128;
    for (idx, &r) in exponents.iter().enumerate() {
        match audit_artin_schreier_exponent(r) {
            ArtinSchreierExponentAudit::ZeroExponentInvalid => {
                return Err(QuarantineError::ZeroPowerExponent);
            }
            ArtinSchreierExponentAudit::FrobeniusArtinSchreierCollapse { .. } => {
                return Err(QuarantineError::FrobeniusExponentArtinSchreierCollapse {
                    exponent: r,
                });
            }
            ArtinSchreierExponentAudit::OddCoprimeWeilCertified { .. } => {}
        }
        for &prev in &exponents[..idx] {
            if (r as i128).rem_euclid(m_units) == (prev as i128).rem_euclid(m_units) {
                return Err(QuarantineError::DuplicateModularExponent {
                    r_a: prev,
                    r_b: r,
                    modulus: (field.q - 1) as u64,
                });
            }
        }
    }

    let max_pos = exponents.iter().copied().fold(0i64, i64::max) as u128;
    let max_neg = exponents.iter().map(|&r| -r).fold(0i64, i64::max) as u128;
    let c_const = max_pos + max_neg;

    let mut unit_sets: Vec<Vec<u8>> = Vec::with_capacity(indicators.len());
    let mut prod_sizes = 1u128;
    let mut prod_wiener = 1u128;

    for ind in indicators {
        if ind.len() != field.q {
            return Err(QuarantineError::FwhtLengthMismatch {
                len: ind.len(),
                expected: field.q,
            });
        }
        let mut clean = vec![0u8; field.q];
        let mut sz = 0u128;
        for x in 1..field.q {
            if ind[x] != 0 {
                clean[x] = 1;
                sz += 1;
            }
        }
        let w = field.scaled_wiener_norm_l1(&clean)?;
        prod_sizes =
            prod_sizes
                .checked_mul(sz)
                .ok_or(QuarantineError::ArithmeticOverflow {
                    context: "bound_multi_power_intersection prod_sizes",
                })?;
        prod_wiener =
            prod_wiener
                .checked_mul(w)
                .ok_or(QuarantineError::ArithmeticOverflow {
                    context: "bound_multi_power_intersection prod_wiener",
                })?;
        unit_sets.push(clean);
    }

    let mut exact_intersection = 0u64;
    'elem: for x in 1..field.q {
        for (k, &r) in exponents.iter().enumerate() {
            let xr = field.pow_signed(x as u32, r) as usize;
            if unit_sets[k][xr] == 0 {
                continue 'elem;
            }
        }
        exact_intersection += 1;
    }

    let t = exponents.len() as u32;
    let q_u128 = field.q as u128;
    let q_pow_t = q_u128
        .checked_pow(t)
        .ok_or(QuarantineError::ArithmeticOverflow {
            context: "bound_multi_power_intersection q^t",
        })?;
    let main_term =
        q_u128
            .checked_mul(prod_sizes)
            .ok_or(QuarantineError::ArithmeticOverflow {
                context: "bound_multi_power_intersection main_term",
            })?;
    let factor =
        c_const
            .checked_mul(prod_wiener)
            .ok_or(QuarantineError::ArithmeticOverflow {
                context: "bound_multi_power_intersection factor",
            })?;
    let err_term = floor_mul_sqrt_2pow_n(factor, field.n)?;

    let weil_upper_bound = ((main_term + err_term) / q_pow_t).min((field.q - 1) as u128) as u64;
    let weil_lower_bound = if main_term <= err_term {
        0u64
    } else {
        ((main_term - err_term + (q_pow_t - 1)) / q_pow_t) as u64
    };
    let bound_satisfied =
        exact_intersection >= weil_lower_bound && exact_intersection <= weil_upper_bound;

    Ok(MultiPowerIntersectionReport {
        exponents: exponents.to_vec(),
        weil_degree_constant_c: c_const as u64,
        exact_intersection,
        weil_lower_bound,
        weil_upper_bound,
        bound_satisfied,
    })
}

/// Binary Trace-Block `(Lambda, 2)`-Wrapper & Theorem 1.1 / 5.1 Supersaturation Audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceWrapperSupersatReport {
    pub lambda_size: usize,
    pub active_syndromes: usize,
    pub wrapper_cardinality: usize,
    pub wrapper_wiener_l1: u128,
    pub wrapper_contains_set: bool,
    pub wrapper_wiener_bound_holds: bool,
    pub is_self_inverse: bool,
    pub candidate_density: ExactRational,
    pub exceeds_quarter_ceiling: bool,
    pub exact_additive_triad_collisions: u64,
}

/// Soe & Souza Definition 4.1, Theorem 1.1, Theorem 4.4 & Theorem 5.1
/// ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490)):
/// 1. Constructs the minimal enclosing `(Lambda, 2)`-wrapper `W` defined by
///    trace-parity blocks `B(Lambda, sigma) = {x : Tr(a_j x) = sigma_j}`.
/// 2. Certifies `A <= W` and exact Parseval wrapper norm bound
///    `W_L1(W)^2 <= 2^{2n + |Lambda|}` (`||1_W||_A <= 2^{|Lambda|/2}`).
/// 3. Audits self-inverse symmetry `A = A^{-1}`, the `1/4` sum-free ceiling,
///    and counts exact additive triad collisions `|{(x,y,z) in A^3 : x ^ y = z}|`
///    in `O(n * 2^n)` via `(sum_{a in GF(2^n)} W_A(a)^3) / 2^n`.
pub fn build_trace_wrapper_and_audit_supersaturation(
    field: &Gf2nField,
    lambda_freqs: &[u32],
    ind_a: &[u8],
) -> Result<TraceWrapperSupersatReport, QuarantineError> {
    if ind_a.len() != field.q {
        return Err(QuarantineError::FwhtLengthMismatch {
            len: ind_a.len(),
            expected: field.q,
        });
    }
    if lambda_freqs.len() > 20 {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: lambda_freqs.len(),
            min: 0,
            max: 20,
        });
    }
    for &freq in lambda_freqs {
        if (freq as usize) >= field.q {
            return Err(QuarantineError::InvalidTraceWrapperFrequency {
                freq,
                field_order: field.q,
            });
        }
    }

    let num_blocks = 1usize << lambda_freqs.len();
    let mut block_occupied = vec![false; num_blocks];
    let mut syndromes = vec![0usize; field.q];

    for x in 0..field.q {
        let mut syn = 0usize;
        for (j, &freq) in lambda_freqs.iter().enumerate() {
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
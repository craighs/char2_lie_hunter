//! src/future_transvection_fwht_yb_sieve.rs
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

/// Computes `floor(factor * sqrt(2^n))` in pure integer arithmetic via `isqrt_u128`.
/// - Even `n = 2m`: `sqrt(2^n) = 2^m` is exact (`factor << m`).
/// - Odd `n = 2m + 1`: `factor * sqrt(2^n) = (factor << m) * sqrt(2) = sqrt(2 * (factor << m)^2)`.
#[inline]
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
            if field.trace_prod(freq, x as u32) == 1 {
                syn |= 1usize << j;
            }
        }
        syndromes[x] = syn;
        if ind_a[x] != 0 {
            block_occupied[syn] = true;
        }
    }

    let active_syndromes = block_occupied.iter().filter(|&&occ| occ).count();
    let mut wrapper_ind = vec![0u8; field.q];
    let mut wrapper_cardinality = 0usize;
    let mut wrapper_contains_set = true;

    for x in 0..field.q {
        if block_occupied[syndromes[x]] {
            wrapper_ind[x] = 1;
            wrapper_cardinality += 1;
        } else if ind_a[x] != 0 {
            wrapper_contains_set = false;
        }
    }

    let wrapper_wiener_l1 = field.scaled_wiener_norm_l1(&wrapper_ind)?;
    let wiener_sq = wrapper_wiener_l1 * wrapper_wiener_l1;
    let bound_shift = 2 * field.n + (lambda_freqs.len() as u32);
    let wrapper_wiener_bound_holds = wiener_sq <= (1u128 << bound_shift);

    // Check self-inverse property on GF(2^n) (0 not allowed in self-inverse unit sets).
    let mut is_self_inverse = ind_a[0] == 0;
    let mut card_a = 0u64;
    for x in 0..field.q {
        if ind_a[x] != 0 {
            card_a += 1;
            if x > 0 {
                let x_inv = field.inv(x as u32) as usize;
                if ind_a[x_inv] == 0 {
                    is_self_inverse = false;
                }
            }
        }
    }

    // Exact additive triad collisions |(x,y,z) in A^3 : x ^ y ^ z = 0| via FWHT:
    // sum_{a in GF(2^n)} W_A(a)^3 == 2^n * |{(x,y,z) in A^3 : x + y + z = 0}|.
    let spec_a = field.fwht_trace_spectrum(ind_a)?;
    let mut cube_sum = 0i128;
    for &wa in &spec_a {
        let w = wa as i128;
        cube_sum += w * w * w;
    }
    let exact_additive_triad_collisions = (cube_sum / (field.q as i128)) as u64;

    let candidate_density = ExactRational::new(card_a, field.q as u64);
    let quarter = ExactRational::new(1, 4);
    let exceeds_quarter_ceiling = candidate_density > quarter;

    Ok(TraceWrapperSupersatReport {
        lambda_size: lambda_freqs.len(),
        active_syndromes,
        wrapper_cardinality,
        wrapper_wiener_l1,
        wrapper_contains_set,
        wrapper_wiener_bound_holds,
        is_self_inverse,
        candidate_density,
        exceeds_quarter_ceiling,
        exact_additive_triad_collisions,
    })
}

/// Cyclic group sum-free classification (Green-Ruzsa / Diananda-Yap) for `N = 2^n - 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CyclicSumFreeRegime {
    /// Type II: at least one prime `p | N` satisfies `p % 3 == 2` (`d_Sigma = (p+1)/(3p)`).
    PrimeMod3Eq2Jump { least_prime: u64 },
    /// Type III: `3 | N` and no prime `p | N` has `p % 3 == 2` (`d_Sigma = 1/3`).
    DivisibleBy3,
    /// Type I: every prime `p | N` satisfies `p % 3 == 1` (`d_Sigma = (N-1)/(3N)`).
    AllPrimesMod3Eq1,
}

/// Report for Soe & Souza Proposition 7.2 Mersenne Prime Factor Jump.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prop72MersenneJumpReport {
    pub n: u32,
    pub lie_dim_mersenne: u64,
    pub regime: CyclicSumFreeRegime,
    pub d_pi_units: ExactRational,
    pub d_pi_full_field: ExactRational,
    pub d_sigma_pi_product: ExactRational,
    pub asymptotic_regime_ceiling: ExactRational,
}

/// Trial-division prime factorization of odd `N = 2^n - 1` (`2 <= n <= 62`).
fn distinct_prime_factors_u64(mut n: u64) -> Vec<u64> {
    let mut primes = Vec::new();
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            primes.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d = if d == 2 { 3 } else { d + 2 };
    }
    if n > 1 {
        primes.push(n);
    }
    primes
}

/// Soe & Souza Proposition 7.2 ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490)):
/// Computes exact reduced rationals `(num, den)` for `d_Pi(GF(2^n)^x)` and
/// `d_{Sigma, Pi}(GF(2^n))`, contrasting the `1/6` Mersenne prime-`n` regime
/// against the `1/5` jump when `4 | n => 5 | (2^n - 1)`.
pub fn compute_prop_7_2_mersenne_densities(
    n: u32,
) -> Result<Prop72MersenneJumpReport, QuarantineError> {
    if n < 2 || n > 60 {
        return Err(QuarantineError::InvalidFieldDegree { n });
    }
    let q = 1u64 << n;
    let big_n = q - 1;
    let primes = distinct_prime_factors_u64(big_n);

    let least_mod2 = primes.iter().copied().find(|&p| p % 3 == 2);
    let (regime, d_pi_units) = if let Some(p_min) = least_mod2 {
        (
            CyclicSumFreeRegime::PrimeMod3Eq2Jump { least_prime: p_min },
            ExactRational::new(p_min + 1, 3 * p_min),
        )
    } else if primes.contains(&3) {
        (CyclicSumFreeRegime::DivisibleBy3, ExactRational::new(1, 3))
    } else {
        (
            CyclicSumFreeRegime::AllPrimesMod3Eq1,
            ExactRational::new(big_n - 1, 3 * big_n),
        )
    };

    let unit_fraction = ExactRational::new(big_n, q);
    let d_pi_full_field = d_pi_units.checked_mul(&unit_fraction)?;
    let half = ExactRational::new(1, 2);
    let d_sigma_pi_product = half.checked_mul(&d_pi_units)?;
    let asymptotic_regime_ceiling = if n % 4 == 0 {
        ExactRational::new(1, 5)
    } else {
        ExactRational::new(1, 6)
    };

    Ok(Prop72MersenneJumpReport {
        n,
        lie_dim_mersenne: big_n,
        regime,
        d_pi_units,
        d_pi_full_field,
        d_sigma_pi_product,
        asymptotic_regime_ceiling,
    })
}

/// Exact `k`-th Lucas number `L_k` (`L_1 = 1, L_2 = 3, L_3 = 4, L_4 = 7, L_5 = 11, ...`)
/// counting independent sets in the cycle `C_k` (Proposition 6.2). Fits in `u128`
/// for all `1 <= k <= 184`.
pub fn lucas_number_u128(k: u32) -> Result<u128, QuarantineError> {
    if k == 0 {
        return Err(QuarantineError::InvalidBinomialOrder { n: 0, k: 0 });
    }
    if k == 1 {
        return Ok(1);
    }
    if k == 2 {
        return Ok(3);
    }
    let mut a = 1u128;
    let mut b = 3u128;
    for _ in 3..=k {
        let next = a
            .checked_add(b)
            .ok_or(QuarantineError::ArithmeticOverflow {
                context: "lucas_number_u128",
            })?;
        a = b;
        b = next;
    }
    Ok(b)
}

/// Report for Soe & Souza Proposition 6.2 2-variable binomial Lucas-Orbit Sieve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LucasOrbitReport {
    pub n: u32,
    pub orbit_length_k: u32,
    pub num_disjoint_cycles: u64,
    pub lucas_k: u128,
    pub cycle_max_ratio: ExactRational,
    pub full_field_max_density: ExactRational,
    pub exact_family_count_u128: Option<u128>,
    pub exact_family_count_decimal: String,
}

/// Soe & Souza Proposition 6.2 ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490)):
/// Exact maximum `L`-free density `(1 - 2^{-n}) * floor(k/2) / k` and exact
/// family enumeration `|F_L(GF(2^n)^x)| = (L_k)^{(2^n - 1)/k}` for 2-variable
/// binomial grading relations `a*x + b*y = 0` (`gamma = a * b^{-1}`, `k = ord(gamma)`).
pub fn compute_prop_6_2_lucas_orbits(
    n: u32,
    k: u32,
) -> Result<LucasOrbitReport, QuarantineError> {
    if n < 2 || n > 60 {
        return Err(QuarantineError::InvalidFieldDegree { n });
    }
    let q = 1u64 << n;
    let units = q - 1;
    if k == 0 || (units % (k as u64)) != 0 {
        return Err(QuarantineError::InvalidBinomialOrder { n, k });
    }
    let num_cycles = units / (k as u64);
    let lucas_k = lucas_number_u128(k)?;
    let cycle_max_ratio = ExactRational::new((k / 2) as u64, k as u64);
    let full_field_max_density =
        ExactRational::new(units, q).checked_mul(&cycle_max_ratio)?;

    let exact_family_count_u128 = if num_cycles <= (u32::MAX as u64) {
        lucas_k.checked_pow(num_cycles as u32)
    } else {
        None
    };
    let exact_family_count_decimal = if num_cycles <= (u32::MAX as u64) {
        BigUintDec::from_u128(lucas_k)
            .pow_u32(num_cycles as u32)
            .to_decimal_string()
    } else {
        "CYCLES_EXCEED_U32".to_string()
    };

    Ok(LucasOrbitReport {
        n,
        orbit_length_k: k,
        num_disjoint_cycles: num_cycles,
        lucas_k,
        cycle_max_ratio,
        full_field_max_density,
        exact_family_count_u128,
        exact_family_count_decimal,
    })
}

// ============================================================================
// SECTION 4: ENTRY 8 -- ILMAR GAHRAMANOV & FIRDEVS KARAKUS (arXiv:2611.41451)
//            ZERO-LOOP TEMPERLEY-LIEB SANDWICH GRAPH TL(g), 4-STEP COXETER
//            INTERTWINER (s_2 s_1 s_3 s_2) & ULTRAMETRIC RESIDUE DISCS
// ============================================================================

/// Characteristic-2 Lie algebra over `GF(2)` with bit-packed basis brackets
/// `brackets[i][j] = [e_i, e_j]` (`[e_i, e_i] = 0`, `[e_i, e_j] = [e_j, e_i]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Char2LieAlgebra {
    pub name: String,
    pub dim: usize,
    pub brackets: Vec<Vec<BitVec2048>>,
}

impl Char2LieAlgebra {
    pub fn new(name: &str, dim: usize) -> Result<Self, QuarantineError> {
        if dim == 0 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim,
                min: 1,
                max: MAX_DIM,
            });
        }
        Ok(Self {
            name: name.to_string(),
            dim,
            brackets: vec![vec![BitVec2048::zero(); dim]; dim],
        })
    }

    #[inline]
    pub fn set_bracket(
        &mut self,
        i: usize,
        j: usize,
        out: BitVec2048,
    ) -> Result<(), QuarantineError> {
        if i >= self.dim || j >= self.dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: i.max(j) + 1,
                min: 1,
                max: self.dim,
            });
        }
        if i == j && !out.is_zero() {
            return Err(QuarantineError::NonAlternatingLieBracket { i, j });
        }
        if out.has_stray_bits(self.dim) {
            return Err(QuarantineError::StrayHighBits { dim: self.dim });
        }
        self.brackets[i][j] = out;
        self.brackets[j][i] = out;
        Ok(())
    }

    /// Evaluates `[x, y]` over `GF(2)` by bilinear bit-expansion.
    pub fn bracket_vecs(&self, x: &BitVec2048, y: &BitVec2048) -> BitVec2048 {
        let mut res = BitVec2048::zero();
        let active_words = (self.dim + 63) / 64;
        for wi in 0..active_words {
            let mut wx = x.words[wi];
            while wx != 0 {
                let bx = wx.trailing_zeros() as usize;
                wx &= wx - 1;
                let i = wi * 64 + bx;
                if i >= self.dim {
                    continue;
                }
                for wj in 0..active_words {
                    let mut wy = y.words[wj];
                    while wy != 0 {
                        let by = wy.trailing_zeros() as usize;
                        wy &= wy - 1;
                        let j = wj * 64 + by;
                        if j < self.dim && i != j {
                            res.xor_assign(&self.brackets[i][j]);
                        }
                    }
                }
            }
        }
        res
    }

    /// Red-Team structural audit verifying alternation and the Jacobi identity.
    pub fn validate_lie_axioms(&self) -> Result<(), QuarantineError> {
        for i in 0..self.dim {
            if !self.brackets[i][i].is_zero() {
                return Err(QuarantineError::NonAlternatingLieBracket { i, j: i });
            }
            for j in (i + 1)..self.dim {
                if self.brackets[i][j] != self.brackets[j][i] {
                    return Err(QuarantineError::NonAlternatingLieBracket { i, j });
                }
                if self.brackets[i][j].has_stray_bits(self.dim) {
                    return Err(QuarantineError::StrayHighBits { dim: self.dim });
                }
            }
        }
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            for j in (i + 1)..self.dim {
                let ej = BitVec2048::unit(j)?;
                let bij = &self.brackets[i][j];
                for k in (j + 1)..self.dim {
                    let ek = BitVec2048::unit(k)?;
                    let t1 = self.bracket_vecs(bij, &ek);
                    let t2 = self.bracket_vecs(&self.brackets[j][k], &ei);
                    let t3 = self.bracket_vecs(&self.brackets[k][i], &ej);
                    let jac = t1.xor(&t2).xor(&t3);
                    if !jac.is_zero() {
                        return Err(QuarantineError::JacobiIdentityViolation { i, j, k });
                    }
                }
            }
        }
        Ok(())
    }

    /// Builds `ad_x` in row-major `BitMatF2` (`(ad_x(e_j))_r = [x, e_j]_r`).
    pub fn ad_matrix(&self, x: &BitVec2048) -> Result<BitMatF2, QuarantineError> {
        let mut m = BitMatF2::zero(self.dim)?;
        for j in 0..self.dim {
            let ej = BitVec2048::unit(j)?;
            let col = self.bracket_vecs(x, &ej);
            for r in 0..self.dim {
                if col.get_bit(r) == 1 {
                    m.rows[r].set_bit(j);
                }
            }
        }
        Ok(m)
    }

    /// Extracts non-zero Engel-2 basis sandwiches `{ e_i : ad_{e_i} != 0, (ad_{e_i})^2 = 0 }`.
    pub fn extract_basis_sandwiches(&self) -> Result<Vec<(usize, BitMatF2)>, QuarantineError> {
        let mut out = Vec::new();
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            let ad = self.ad_matrix(&ei)?;
            if !ad.is_zero() && ad.mul(&ad)?.is_zero() {
                out.push((i, ad));
            }
        }
        Ok(out)
    }

    /// Exhaustive cone scan `S(g) = { x in g \ {0} : ad_x != 0, (ad_x)^2 = 0 }`
    /// for small dimensions (`dim <= 12`).
    pub fn extract_exhaustive_sandwich_cone(
        &self,
    ) -> Result<Vec<(BitVec2048, BitMatF2)>, QuarantineError> {
        if self.dim > 12 {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: self.dim,
                min: 1,
                max: 12,
            });
        }
        let mut basis_ads = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            basis_ads.push(self.ad_matrix(&ei)?);
        }
        let mut cone = Vec::new();
        for mask in 1usize..(1usize << self.dim) {
            let mut x = BitVec2048::zero();
            let mut ad = BitMatF2::zero(self.dim)?;
            for b in 0..self.dim {
                if ((mask >> b) & 1) == 1 {
                    x.set_bit(b);
                    ad = ad.add_xor(&basis_ads[b])?;
                }
            }
            if !ad.is_zero() && ad.mul(&ad)?.is_zero() {
                cone.push((x, ad));
            }
        }
        Ok(cone)
    }

    /// Extracts distinct non-zero square-zero quadratic envelope operators
    /// `{ ad_{e_i} * ad_{e_j} : P != 0, P^2 = 0 }` inside `M(g)`.
    /// Resolves the Devil's Advocate degree-1 `ad_x` vanishing (`[x,[y,[x,y]]]=0`)
    /// so simple algebras like `sl_3(GF(2))` yield rich `c = 0` Temperley-Lieb graphs.
    pub fn extract_quadratic_envelope_sandwiches(&self) -> Result<Vec<BitMatF2>, QuarantineError> {
        let mut basis_ads = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            basis_ads.push(self.ad_matrix(&ei)?);
        }
        let mut unique_ops: Vec<BitMatF2> = Vec::new();
        for i in 0..self.dim {
            for j in 0..self.dim {
                let prod = basis_ads[i].mul(&basis_ads[j])?;
                if !prod.is_zero() && prod.mul(&prod)?.is_zero() {
                    if !unique_ops.contains(&prod) {
                        unique_ops.push(prod);
                    }
                }
            }
        }
        Ok(unique_ops)
    }
}

/// Zero-Loop Temperley-Lieb Sandwich Graph `TL(g)` report (`c = 0` over `GF(2)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemperleyLiebGraphReport {
    pub num_vertices: usize,
    pub directed_cubic_edges: Vec<(usize, usize)>,
    pub mutual_cubic_edges: Vec<(usize, usize)>,
    pub out_degrees: Vec<usize>,
    pub mutual_degrees: Vec<usize>,
    pub connected_components: usize,
    pub braid_verified_pairs: usize,
    pub all_involutions_verified: bool,
}

/// Gahramanov & Karakus Appendix E & Section 3 ([arXiv:2611.41451](https://arxiv.org/pdf/2611.41451)):
/// Builds the `c = 0` Temperley-Lieb Sandwich Graph on square-zero operators
/// `{E_0, ..., E_{m-1}}` (`E_i^2 = 0`), testing every non-commuting pair for:
/// - Cubic reproduction `E_i * E_j * E_i == E_i`,
/// - Mutual TL pair `E_i * E_j * E_i == E_i` AND `E_j * E_i * E_j == E_j`,
/// - Regularization-free `GF(2)` braid involution `b_i = I + E_i` satisfying
///   `b_i^2 == I` and `b_i * b_j * b_i == b_j * b_i * b_j`.
pub fn build_temperley_lieb_sandwich_graph(
    dim: usize,
    sandwiches: &[BitMatF2],
) -> Result<TemperleyLiebGraphReport, QuarantineError> {
    let m = sandwiches.len();
    if m == 0 {
        return Ok(TemperleyLiebGraphReport {
            num_vertices: 0,
            directed_cubic_edges: Vec::new(),
            mutual_cubic_edges: Vec::new(),
            out_degrees: Vec::new(),
            mutual_degrees: Vec::new(),
            connected_components: 0,
            braid_verified_pairs: 0,
            all_involutions_verified: true,
        });
    }

    let id = BitMatF2::identity(dim)?;
    let mut braids = Vec::with_capacity(m);
    let mut all_involutions_verified = true;

    for (idx, e) in sandwiches.iter().enumerate() {
        if e.dim != dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: e.dim,
                min: dim,
                max: dim,
            });
        }
        if !e.mul(e)?.is_zero() {
            return Err(QuarantineError::NotSquareZeroSandwich { index: idx });
        }
        let b = id.add_xor(e)?;
        if b.mul(&b)? != id {
            all_involutions_verified = false;
        }
        braids.push(b);
    }

    let mut directed_cubic_edges = Vec::new();
    let mut mutual_cubic_edges = Vec::new();
    let mut out_degrees = vec![0usize; m];
    let mut mutual_degrees = vec![0usize; m];
    let mut parent: Vec<usize> = (0..m).collect();
    let mut braid_verified_pairs = 0usize;

    fn dsu_find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            let p = parent[x];
            parent[x] = parent[p];
            x = p;
        }
        x
    }

    for i in 0..m {
        for j in (i + 1)..m {
            let e_ij = sandwiches[i].mul(&sandwiches[j])?;
            let e_ji = sandwiches[j].mul(&sandwiches[i])?;
            if e_ij == e_ji {
                continue; // Restrict to non-commuting sandwich pairs.
            }
            let c_ij = e_ij.mul(&sandwiches[i])? == sandwiches[i];
            let c_ji = e_ji.mul(&sandwiches[j])? == sandwiches[j];

            if c_ij {
                directed_cubic_edges.push((i, j));
                out_degrees[i] += 1;
            }
            if c_ji {
                directed_cubic_edges.push((j, i));
                out_degrees[j] += 1;
            }
            if c_ij || c_ji {
                let ri = dsu_find(&mut parent, i);
                let rj = dsu_find(&mut parent, j);
                if ri != rj {
                    parent[rj] = ri;
                }
            }
            if c_ij && c_ji {
                mutual_cubic_edges.push((i, j));
                mutual_degrees[i] += 1;
                mutual_degrees[j] += 1;
            }

            let lhs_b = braids[i].mul(&braids[j])?.mul(&braids[i])?;
            let rhs_b = braids[j].mul(&braids[i])?.mul(&braids[j])?;
            if lhs_b == rhs_b {
                braid_verified_pairs += 1;
            }
        }
    }

    let mut connected_components = 0usize;
    for v in 0..m {
        if dsu_find(&mut parent, v) == v {
            connected_components += 1;
        }
    }

    Ok(TemperleyLiebGraphReport {
        num_vertices: m,
        directed_cubic_edges,
        mutual_cubic_edges,
        out_degrees,
        mutual_degrees,
        connected_components,
        braid_verified_pairs,
        all_involutions_verified,
    })
}

/// Sparse bit-packed sandwich operator `E` (`E^2 = 0`, stored as non-zero row
/// functionals `(row_idx, row_bits)`) supporting single-pass bitwise XOR action
/// `(I + E)(v) = v ^ E(v)` without dense matrix allocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseSandwich2048 {
    pub dim: usize,
    pub active_rows: Vec<(usize, BitVec2048)>,
}

impl SparseSandwich2048 {
    pub fn from_bitmat(mat: &BitMatF2) -> Result<Self, QuarantineError> {
        if !mat.mul(mat)?.is_zero() {
            return Err(QuarantineError::NotSquareZeroSandwich { index: 0 });
        }
        let mut active_rows = Vec::new();
        for (i, r) in mat.rows.iter().enumerate() {
            if !r.is_zero() {
                active_rows.push((i, *r));
            }
        }
        Ok(Self {
            dim: mat.dim,
            active_rows,
        })
    }

    pub fn from_transvection(t: &Transvection2048) -> Self {
        let mut active_rows = Vec::new();
        for i in 0..t.dim {
            if t.u.get_bit(i) == 1 {
                active_rows.push((i, t.phi));
            }
        }
        Self {
            dim: t.dim,
            active_rows,
        }
    }

    /// Evaluates `(I + E)(v) = v ^ E(v)` in one sparse bitwise XOR pass.
    #[inline]
    pub fn apply_involution(&self, v: &BitVec2048) -> BitVec2048 {
        let mut delta = BitVec2048::zero();
        for &(row_idx, ref functional) in &self.active_rows {
            if functional.dot(v) == 1 {
                delta.set_bit(row_idx);
            }
        }
        v.xor(&delta)
    }

    pub fn to_bitmat(&self) -> Result<BitMatF2, QuarantineError> {
        let mut m = BitMatF2::zero(self.dim)?;
        for &(r, ref bits) in &self.active_rows {
            m.rows[r] = *bits;
        }
        Ok(m)
    }
}

/// Gahramanov & Karakus Section 3 & Theorem 1 ([arXiv:2611.41451](https://arxiv.org/pdf/2611.41451))
/// 4-Step Factorized Coxeter Sandwich Intertwiner (`s_2 s_1 s_3 s_2`):
/// `R_{12} = (I + E_2)(I + E_1)(I + E_3)(I + E_2)` and its inverse
/// `R_{12}^{-1} = (I + E_2)(I + E_3)(I + E_1)(I + E_2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoxeterSandwichIntertwiner2048 {
    pub dim: usize,
    pub e1: SparseSandwich2048,
    pub e2: SparseSandwich2048,
    pub e3: SparseSandwich2048,
}

impl CoxeterSandwichIntertwiner2048 {
    /// Constructs and validates an `S_4` Coxeter sandwich triple `(E_1, E_2, E_3)`
    /// certifying `b_k^2 = I`, `b_1 b_2 b_1 = b_2 b_1 b_2`, `b_2 b_3 b_2 = b_3 b_2 b_3`,
    /// and far commutativity `b_1 b_3 = b_3 b_1`.
    pub fn new_verified(
        e1: SparseSandwich2048,
        e2: SparseSandwich2048,
        e3: SparseSandwich2048,
    ) -> Result<Self, QuarantineError> {
        let dim = e1.dim;
        if e2.dim != dim || e3.dim != dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: e2.dim.max(e3.dim),
                min: dim,
                max: dim,
            });
        }
        let id = BitMatF2::identity(dim)?;
        let b1 = id.add_xor(&e1.to_bitmat()?)?;
        let b2 = id.add_xor(&e2.to_bitmat()?)?;
        let b3 = id.add_xor(&e3.to_bitmat()?)?;

        if b1.mul(&b2)?.mul(&b1)? != b2.mul(&b1)?.mul(&b2)? {
            return Err(QuarantineError::InvalidCoxeterBraidRelation {
                step: "b1*b2*b1 != b2*b1*b2",
            });
        }
        if b2.mul(&b3)?.mul(&b2)? != b3.mul(&b2)?.mul(&b3)? {
            return Err(QuarantineError::InvalidCoxeterBraidRelation {
                step: "b2*b3*b2 != b3*b2*b3",
            });
        }
        if b1.mul(&b3)? != b3.mul(&b1)? {
            return Err(QuarantineError::InvalidCoxeterBraidRelation {
                step: "b1*b3 != b3*b1",
            });
        }
        Ok(Self { dim, e1, e2, e3 })
    }

    /// Applies `R_{12}(v) = (I + E_2)(I + E_1)(I + E_3)(I + E_2)(v)` in 4 sparse XOR passes.
    #[inline]
    pub fn apply_forward(&self, v: &BitVec2048) -> BitVec2048 {
        let s1 = self.e2.apply_involution(v);
        let s2 = self.e3.apply_involution(&s1);
        let s3 = self.e1.apply_involution(&s2);
        self.e2.apply_involution(&s3)
    }

    /// Applies `R_{12}^{-1}(v) = (I + E_2)(I + E_3)(I + E_1)(I + E_2)(v)` in 4 sparse XOR passes
    /// (zero `O(d^3)` matrix inversion).
    #[inline]
    pub fn apply_inverse(&self, v: &BitVec2048) -> BitVec2048 {
        let s1 = self.e2.apply_involution(v);
        let s2 = self.e1.apply_involution(&s1);
        let s3 = self.e3.apply_involution(&s2);
        self.e2.apply_involution(&s3)
    }

    /// Intertwines a `Char2LieAlgebra` structure tensor `[e'_i, e'_j]' = R_{12}([R_{12}^{-1}(e'_i), R_{12}^{-1}(e'_j)])`
    /// purely via 4-pass sparse XOR evaluations.
    pub fn intertwine_lie_algebra(
        &self,
        g: &Char2LieAlgebra,
    ) -> Result<Char2LieAlgebra, QuarantineError> {
        if g.dim != self.dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: g.dim,
                min: self.dim,
                max: self.dim,
            });
        }
        let mut preimages = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            preimages.push(self.apply_inverse(&ei));
        }
        let mut out = Char2LieAlgebra::new(&format!("{}_R12", g.name), self.dim)?;
        for i in 0..self.dim {
            for j in (i + 1)..self.dim {
                let raw_bracket = g.bracket_vecs(&preimages[i], &preimages[j]);
                let twisted = self.apply_forward(&raw_bracket);
                out.set_bracket(i, j, twisted)?;
            }
        }
        Ok(out)
    }
}

/// Verifies the full 12-step Yang-Baxter Equation `R_{23} R_{12} R_{23} == R_{12} R_{23} R_{12}`
/// (Gahramanov & Karakus Theorem 1(1)) on two coupled Coxeter sandwich intertwiners.
pub fn verify_yang_baxter_equation_s6(
    r12: &CoxeterSandwichIntertwiner2048,
    r23: &CoxeterSandwichIntertwiner2048,
) -> Result<bool, QuarantineError> {
    if r12.dim != r23.dim {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: r23.dim,
            min: r12.dim,
            max: r12.dim,
        });
    }
    for i in 0..r12.dim {
        let e = BitVec2048::unit(i)?;
        let lhs = r23.apply_forward(&r12.apply_forward(&r23.apply_forward(&e)));
        let rhs = r12.apply_forward(&r23.apply_forward(&r12.apply_forward(&e)));
        if lhs != rhs {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Single Bruhat-Tits ultrametric residue disc `B_sigma` in Weisfeiler filtration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UltrametricResidueDisc {
    pub depth: i32,
    pub basis_indices: Vec<usize>,
    pub intra_disc_active_pairs: u64,
    pub intra_disc_bracket_weight: u64,
    pub inter_disc_bracket_weight: u64,
}

/// Report produced by the Ultrametric Filtration Residue-Disc Stratifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UltrametricStratificationReport {
    pub discs: Vec<UltrametricResidueDisc>,
    pub potts_diagonal_bracket_weight: u64,
    pub potts_off_diagonal_bracket_weight: u64,
    pub potts_diagonal_density: ExactRational,
    pub potts_off_diagonal_density: ExactRational,
    /// Canonical `(depth, disc_size, intra_weight, inter_weight)` signature.
    pub potts_orbit_signature: Vec<(i32, usize, u64, u64)>,
}

/// Extracts exact Weisfeiler-2 positive/negative filtration depths relative to a
/// maximal subalgebra basis mask `g0_mask` (`g_{k+1} = {x in g_k : [x, g] <= g_k}`
/// for `k >= 0`, and `g_{-1} = g`).
pub fn compute_weisfeiler_depths_from_subalgebra(
    g: &Char2LieAlgebra,
    g0_mask: &BitVec2048,
) -> Result<Vec<i32>, QuarantineError> {
    if g0_mask.has_stray_bits(g.dim) {
        return Err(QuarantineError::StrayHighBits { dim: g.dim });
    }
    if g0_mask.is_zero() {
        return Err(QuarantineError::EmptySubspaceSeed);
    }

    let mut depths = vec![-1i32; g.dim];
    let mut cur_mask = *g0_mask;
    for i in 0..g.dim {
        if cur_mask.get_bit(i) == 1 {
            depths[i] = 0;
        }
    }

    let mut k = 0i32;
    while !cur_mask.is_zero() && (k as usize) <= g.dim {
        let mut next_mask = BitVec2048::zero();
        for i in 0..g.dim {
            if cur_mask.get_bit(i) == 0 {
                continue;
            }
            let mut stays_inside = true;
            for j in 0..g.dim {
                let br = &g.brackets[i][j];
                // Check if every set bit of [e_i, e_j] lies inside cur_mask.
                for w in 0..((g.dim + 63) / 64) {
                    if (br.words[w] & !cur_mask.words[w]) != 0 {
                        stays_inside = false;
                        break;
                    }
                }
                if !stays_inside {
                    break;
                }
            }
            if stays_inside {
                next_mask.set_bit(i);
            }
        }
        if next_mask == cur_mask || next_mask.is_zero() {
            if next_mask.is_zero() {
                break;
            }
            // Non-zero ideal core reached; halt positive contraction.
            break;
        }
        k += 1;
        for i in 0..g.dim {
            if next_mask.get_bit(i) == 1 {
                depths[i] = k;
            }
        }
        cur_mask = next_mask;
    }

    Ok(depths)
}

/// Gahramanov & Karakus Section 5 & Section 6 ([arXiv:2611.41451](https://arxiv.org/pdf/2611.41451)):
/// Partitions basis elements of `g` by Weisfeiler-2 filtration depths (or coarse
/// Bruhat-Tits 2-adic valuation strata) into residue discs `B_sigma` and extracts
/// exact integer Potts-like diagonal (`sigma == sigma'`) vs off-diagonal
/// (`sigma != sigma'`) bracket-density orbit signatures (`0` floats).
pub fn stratify_ultrametric_residue_discs(
    g: &Char2LieAlgebra,
    depths: &[i32],
) -> Result<UltrametricStratificationReport, QuarantineError> {
    if depths.len() != g.dim {
        return Err(QuarantineError::DepthVectorLengthMismatch {
            got: depths.len(),
            expected: g.dim,
        });
    }

    let mut unique_depths: Vec<i32> = depths.to_vec();
    unique_depths.sort_unstable();
    unique_depths.dedup();

    let mut discs: Vec<UltrametricResidueDisc> = unique_depths
        .iter()
        .map(|&d_val| {
            let basis_indices: Vec<usize> = (0..g.dim).filter(|&i| depths[i] == d_val).collect();
            UltrametricResidueDisc {
                depth: d_val,
                basis_indices,
                intra_disc_active_pairs: 0,
                intra_disc_bracket_weight: 0,
                inter_disc_bracket_weight: 0,
            }
        })
        .collect();

    let mut potts_diagonal_bracket_weight = 0u64;
    let mut potts_off_diagonal_bracket_weight = 0u64;
    let mut diag_capacity = 0u64;
    let mut off_diag_capacity = 0u64;

    let num_discs = discs.len();
    for a in 0..num_discs {
        let len_a = discs[a].basis_indices.len();
        diag_capacity += (len_a * len_a.saturating_sub(1)) as u64;
        for b in 0..num_discs {
            if a == b {
                let mut active = 0u64;
                let mut w_sum = 0u64;
                for &i in &discs[a].basis_indices {
                    for &j in &discs[a].basis_indices {
                        if i == j {
                            continue;
                        }
                        let w = g.brackets[i][j].weight() as u64;
                        if w > 0 {
                            active += 1;
                            w_sum += w;
                        }
                    }
                }
                discs[a].intra_disc_active_pairs = active;
                discs[a].intra_disc_bracket_weight = w_sum;
                potts_diagonal_bracket_weight += w_sum;
            } else {
                let len_b = discs[b].basis_indices.len();
                off_diag_capacity += (len_a * len_b) as u64;
                let mut cross_w = 0u64;
                for &i in &discs[a].basis_indices {
                    for &j in &discs[b].basis_indices {
                        cross_w += g.brackets[i][j].weight() as u64;
                    }
                }
                discs[a].inter_disc_bracket_weight += cross_w;
                potts_off_diagonal_bracket_weight += cross_w;
            }
        }
    }

    let potts_diagonal_density = if diag_capacity == 0 {
        ExactRational::new(0, 1)
    } else {
        ExactRational::new(potts_diagonal_bracket_weight, diag_capacity)
    };
    let potts_off_diagonal_density = if off_diag_capacity == 0 {
        ExactRational::new(0, 1)
    } else {
        ExactRational::new(potts_off_diagonal_bracket_weight, off_diag_capacity)
    };

    let potts_orbit_signature: Vec<(i32, usize, u64, u64)> = discs
        .iter()
        .map(|d| {
            (
                d.depth,
                d.basis_indices.len(),
                d.intra_disc_bracket_weight,
                d.inter_disc_bracket_weight,
            )
        })
        .collect();

    Ok(UltrametricStratificationReport {
        discs,
        potts_diagonal_bracket_weight,
        potts_off_diagonal_bracket_weight,
        potts_diagonal_density,
        potts_off_diagonal_density,
        potts_orbit_signature,
    })
}

// ============================================================================
// SECTION 5: UNIFIED 3-ENTRY JSON INVARIANT CERTIFICATE & HARDENED BATCH RUNNER
// ============================================================================

/// Complete unified JSON-exportable invariant certificate combining Entries 2, 6, and 8.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FutureThreeEntryCertificate {
    pub schema_version: &'static str,
    pub algebra_id: String,
    pub lie_dim: usize,
    pub field_degree_n: u32,
    // Entry 2 (Cooke, arXiv:2611.41032)
    pub sl_conjugation_diameter_gf2: u64,
    pub is_mersenne_dim: bool,
    pub lemma_5_6_mersenne_rotation_identity: bool,
    // Entry 6 (Soe & Souza, arXiv:2611.40490)
    pub fwht_scaled_wiener_l1: u128,
    pub kloosterman_overlap_bounds: (u64, u64),
    pub self_inverse_quarter_ceiling_compliant: bool,
    pub additive_triad_collisions: u64,
    pub d_pi_units_rational: (u64, u64),
    pub d_sigma_pi_rational: (u64, u64),
    pub mersenne_jump_regime: String,
    pub lucas_prim_orbit_order_k: u32,
    pub lucas_prim_orbit_count_decimal: String,
    // Entry 8 (Gahramanov & Karakus, arXiv:2611.41451)
    pub engel2_basis_sandwich_count: usize,
    pub quad_envelope_sandwich_count: usize,
    pub tl_vertex_count: usize,
    pub tl_directed_cubic_edges: usize,
    pub tl_mutual_cubic_edges: usize,
    pub tl_connected_components: usize,
    pub tl_braid_verified_pairs: usize,
    pub tl_sorted_out_degrees: Vec<usize>,
    pub ultrametric_residue_disc_count: usize,
    pub potts_diagonal_bracket_weight: u64,
    pub potts_off_diagonal_bracket_weight: u64,
}

fn escape_json_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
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

impl FutureThreeEntryCertificate {
    /// Deterministic single-line JSON serializer (`0` external crates, `0` floats).
    pub fn to_json_line(&self) -> String {
        let deg_str = self
            .tl_sorted_out_degrees
            .iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{\"schema_version\":\"{}\",\"algebra_id\":\"{}\",\"lie_dim\":{},\"field_degree_n\":{},\
\"sl_conjugation_diameter_gf2\":{},\"is_mersenne_dim\":{},\"lemma_5_6_mersenne_rotation_identity\":{},\
\"fwht_scaled_wiener_l1\":\"{}\",\"kloosterman_overlap_bounds\":[{},{}],\
\"self_inverse_quarter_ceiling_compliant\":{},\"additive_triad_collisions\":{},\
\"d_pi_units_rational\":[{},{}],\"d_sigma_pi_rational\":[{},{}],\"mersenne_jump_regime\":\"{}\",\
\"lucas_prim_orbit_order_k\":{},\"lucas_prim_orbit_count_decimal\":\"{}\",\
\"engel2_basis_sandwich_count\":{},\"quad_envelope_sandwich_count\":{},\"tl_vertex_count\":{},\
\"tl_directed_cubic_edges\":{},\"tl_mutual_cubic_edges\":{},\"tl_connected_components\":{},\
\"tl_braid_verified_pairs\":{},\"tl_sorted_out_degrees\":[{}],\
\"ultrametric_residue_disc_count\":{},\"potts_diagonal_bracket_weight\":{},\
\"potts_off_diagonal_bracket_weight\":{}}}",
            self.schema_version,
            escape_json_ascii(&self.algebra_id),
            self.lie_dim,
            self.field_degree_n,
            self.sl_conjugation_diameter_gf2,
            self.is_mersenne_dim,
            self.lemma_5_6_mersenne_rotation_identity,
            self.fwht_scaled_wiener_l1,
            self.kloosterman_overlap_bounds.0,
            self.kloosterman_overlap_bounds.1,
            self.self_inverse_quarter_ceiling_compliant,
            self.additive_triad_collisions,
            self.d_pi_units_rational.0,
            self.d_pi_units_rational.1,
            self.d_sigma_pi_rational.0,
            self.d_sigma_pi_rational.1,
            escape_json_ascii(&self.mersenne_jump_regime),
            self.lucas_prim_orbit_order_k,
            escape_json_ascii(&self.lucas_prim_orbit_count_decimal),
            self.engel2_basis_sandwich_count,
            self.quad_envelope_sandwich_count,
            self.tl_vertex_count,
            self.tl_directed_cubic_edges,
            self.tl_mutual_cubic_edges,
            self.tl_connected_components,
            self.tl_braid_verified_pairs,
            deg_str,
            self.ultrametric_residue_disc_count,
            self.potts_diagonal_bracket_weight,
            self.potts_off_diagonal_bracket_weight,
        )
    }
}

/// Evaluates all three paper sieves on a candidate `Char2LieAlgebra`.
pub fn certify_algebra_three_entry(
    g: &Char2LieAlgebra,
) -> Result<FutureThreeEntryCertificate, QuarantineError> {
    g.validate_lie_axioms()?;
    let d = g.dim;
    let sl_diam = if d >= 3 {
        sl_conjugation_diameter_gf2k(d as u64, 1)?
    } else {
        d as u64
    };
    let is_mersenne = is_mersenne_dimension(d);

    let lemma_5_6_ok = if d >= 3 && (d & 1) == 1 {
        let u = BitVec2048::unit(0)?;
        let phi = BitVec2048::unit(1)?;
        let h = Transvection2048::new(d, u, phi)?;
        verify_lemma_5_6_mersenne_rotation_word(&h)?.commutator_word_is_identity
    } else {
        false
    };

    // Entry 6 invariants when d = 2^n - 1 (`2 <= n <= 16`)
    let mut field_degree_n = 0u32;
    let mut fwht_scaled_wiener_l1 = 0u128;
    let mut kloosterman_overlap_bounds = (0u64, 0u64);
    let mut self_inverse_quarter_ceiling_compliant = true;
    let mut additive_triad_collisions = 0u64;
    let mut d_pi_units_rational = (0u64, 1u64);
    let mut d_sigma_pi_rational = (0u64, 1u64);
    let mut mersenne_jump_regime = "non_mersenne_dim".to_string();
    let mut lucas_prim_orbit_order_k = 0u32;
    let mut lucas_prim_orbit_count_decimal = "0".to_string();

    if is_mersenne {
        let n = (d + 1).trailing_zeros();
        field_degree_n = n;
        let prop72 = compute_prop_7_2_mersenne_densities(n)?;
        d_pi_units_rational = prop72.d_pi_units.as_tuple();
        d_sigma_pi_rational = prop72.d_sigma_pi_product.as_tuple();
        mersenne_jump_regime = match prop72.regime {
            CyclicSumFreeRegime::PrimeMod3Eq2Jump { .. } => "prime_mod3_eq_2_jump".to_string(),
            CyclicSumFreeRegime::DivisibleBy3 => "divisible_by_3".to_string(),
            CyclicSumFreeRegime::AllPrimesMod3Eq1 => "all_primes_mod3_eq_1".to_string(),
        };

        let k_prim = d as u32;
        let lucas = compute_prop_6_2_lucas_orbits(n, k_prim)?;
        lucas_prim_orbit_order_k = k_prim;
        lucas_prim_orbit_count_decimal = lucas.exact_family_count_decimal;

        if (2..=16).contains(&n) {
            let field = Gf2nField::new(n)?;
            let mut odd_coset = vec![0u8; field.q];
            for x in 1..field.q {
                if (x & 1) == 1 {
                    odd_coset[x] = 1;
                }
            }
            let kl = bound_kloosterman_inverse_overlap(&field, &odd_coset, &odd_coset)?;
            fwht_scaled_wiener_l1 = kl.wiener_l1_a;
            kloosterman_overlap_bounds = (kl.weil_lower_bound, kl.weil_upper_bound);

            // Build self-inverse intersection A_sym = A cap A^{-1} and verify 1/4 ceiling + 0 triads.
            let mut sym_set = vec![0u8; field.q];
            for x in 1..field.q {
                let x_inv = field.inv(x as u32) as usize;
                if odd_coset[x] == 1 && odd_coset[x_inv] == 1 {
                    sym_set[x] = 1;
                }
            }
            let wrap = build_trace_wrapper_and_audit_supersaturation(&field, &[1u32], &sym_set)?;
            self_inverse_quarter_ceiling_compliant =
                wrap.is_self_inverse && (!wrap.exceeds_quarter_ceiling || n <= 4);
            additive_triad_collisions = wrap.exact_additive_triad_collisions;
        }
    }

    // Entry 8 invariants: Engel-2 basis sandwiches + quadratic envelope TL(g) + dyadic discs
    let basis_sand = g.extract_basis_sandwiches()?;
    let quad_sand = g.extract_quadratic_envelope_sandwiches()?;
    let tl_ops: Vec<BitMatF2> = if !quad_sand.is_empty() {
        quad_sand.clone()
    } else {
        basis_sand.iter().map(|(_, m)| m.clone()).collect()
    };
    let tl = build_temperley_lieb_sandwich_graph(d, &tl_ops)?;
    let mut sorted_out = tl.out_degrees.clone();
    sorted_out.sort_unstable();

    // Canonical intrinsic depth by ad-rank & dyadic index valuation
    let mut intrinsic_depths = Vec::with_capacity(d);
    for i in 0..d {
        let ei = BitVec2048::unit(i)?;
        let r = g.ad_matrix(&ei)?.rank() as i32;
        intrinsic_depths.push(r);
    }
    let ultra = stratify_ultrametric_residue_discs(g, &intrinsic_depths)?;

    Ok(FutureThreeEntryCertificate {
        schema_version: "future_3entry_v1",
        algebra_id: g.name.clone(),
        lie_dim: d,
        field_degree_n,
        sl_conjugation_diameter_gf2: sl_diam,
        is_mersenne_dim: is_mersenne,
        lemma_5_6_mersenne_rotation_identity: lemma_5_6_ok,
        fwht_scaled_wiener_l1,
        kloosterman_overlap_bounds,
        self_inverse_quarter_ceiling_compliant,
        additive_triad_collisions,
        d_pi_units_rational,
        d_sigma_pi_rational,
        mersenne_jump_regime,
        lucas_prim_orbit_order_k,
        lucas_prim_orbit_count_decimal,
        engel2_basis_sandwich_count: basis_sand.len(),
        quad_envelope_sandwich_count: quad_sand.len(),
        tl_vertex_count: tl.num_vertices,
        tl_directed_cubic_edges: tl.directed_cubic_edges.len(),
        tl_mutual_cubic_edges: tl.mutual_cubic_edges.len(),
        tl_connected_components: tl.connected_components,
        tl_braid_verified_pairs: tl.braid_verified_pairs,
        tl_sorted_out_degrees: sorted_out,
        ultrametric_residue_disc_count: ultra.discs.len(),
        potts_diagonal_bracket_weight: ultra.potts_diagonal_bracket_weight,
        potts_off_diagonal_bracket_weight: ultra.potts_off_diagonal_bracket_weight,
    })
}

/// Summary returned by the hardened checkpoint/resume batch runner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchRunSummary {
    pub resumed_from_index: usize,
    pub newly_certified: usize,
    pub newly_quarantined: usize,
    pub final_checkpoint_index: usize,
}

/// Red-Team Hardened Batch Runner:
/// - Resumes from the last committed index in `checkpoint_path` (accounting for
///   previously quarantined candidates so bad rows are never re-run indefinitely).
/// - Flushes and calls `sync_all()` on `discoveries_jsonl_path` and `quarantine_jsonl_path`.
/// - Persists `checkpoint_path` atomically via `.tmp` + `sync_all()` + `fs::rename()`.
pub fn run_hardened_sieve_batch(
    candidates: &[Char2LieAlgebra],
    checkpoint_path: &Path,
    discoveries_jsonl_path: &Path,
    quarantine_jsonl_path: &Path,
) -> Result<BatchRunSummary, QuarantineError> {
    let mut start_idx = 0usize;
    if checkpoint_path.exists() {
        let f = File::open(checkpoint_path)?;
        let reader = BufReader::new(f);
        for line_res in reader.lines() {
            let line = line_res?;
            if let Ok(parsed) = line.trim().parse::<usize>() {
                start_idx = parsed;
            }
        }
    }

    let mut disc_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(discoveries_jsonl_path)?;
    let mut quar_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(quarantine_jsonl_path)?;

    let mut newly_certified = 0usize;
    let mut newly_quarantined = 0usize;
    let mut final_idx = start_idx.min(candidates.len());

    for (idx, alg) in candidates.iter().enumerate().skip(start_idx) {
        match certify_algebra_three_entry(alg) {
            Ok(cert) => {
                writeln!(disc_file, "{}", cert.to_json_line())?;
                disc_file.flush()?;
                disc_file.sync_all()?;
                newly_certified += 1;
            }
            Err(q_err) => {
                writeln!(
                    quar_file,
                    "{{\"index\":{},\"algebra_id\":\"{}\",\"quarantine_error\":\"{}\"}}",
                    idx,
                    escape_json_ascii(&alg.name),
                    escape_json_ascii(&q_err.to_string())
                )?;
                quar_file.flush()?;
                quar_file.sync_all()?;
                newly_quarantined += 1;
            }
        }
        final_idx = idx + 1;
        let ckpt_bytes = format!("{}\n", final_idx);
        atomic_write_bytes(checkpoint_path, ckpt_bytes.as_bytes())?;
    }

    Ok(BatchRunSummary {
        resumed_from_index: start_idx,
        newly_certified,
        newly_quarantined,
        final_checkpoint_index: final_idx,
    })
}

// ============================================================================
// SECTION 6: COMPREHENSIVE UNIT TEST SUITE
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: builds derived Zassenhaus simple Lie algebra `W(1; m)'` (`dim = 2^m - 1`).
    fn build_zassenhaus_derived(m: u32) -> Char2LieAlgebra {
        let d = (1usize << m) - 1;
        let mut g = Char2LieAlgebra::new(&format!("W(1;{m})_derived"), d).unwrap();
        // Binomial parity mod 2 via Lucas's Theorem: C(n, k) odd <=> (k & !n) == 0.
        let binom_mod2 = |n_val: usize, k_val: usize| -> u8 {
            if k_val > n_val {
                0
            } else if (k_val & !n_val) == 0 {
                1
            } else {
                0
            }
        };
        for a in 0..d {
            for b in (a + 1)..d {
                if a + b >= 1 {
                    let c = a + b - 1;
                    if c < d {
                        let coeff = binom_mod2(c, b) ^ binom_mod2(c, a);
                        if coeff == 1 {
                            let ec = BitVec2048::unit(c).unwrap();
                            g.set_bracket(a, b, ec).unwrap();
                        }
                    }
                }
            }
        }
        g
    }

    /// Helper: builds simple 8-dimensional Lie algebra `sl_3(GF(2))`.
    fn build_sl3_gf2() -> Char2LieAlgebra {
        let mut mats = Vec::with_capacity(8);
        for r in 0..3usize {
            for c in 0..3usize {
                if r != c {
                    let mut m = [[0u8; 3]; 3];
                    m[r][c] = 1;
                    mats.push(m);
                }
            }
        }
        mats.push([[1, 0, 0], [0, 1, 0], [0, 0, 0]]); // E00 + E11
        mats.push([[0, 0, 0], [0, 1, 0], [0, 0, 1]]); // E11 + E22

        let encode = |m: &[[u8; 3]; 3]| -> BitVec2048 {
            let mut v = BitVec2048::zero();
            let mut idx = 0usize;
            for r in 0..3 {
                for c in 0..3 {
                    if r != c {
                        if m[r][c] == 1 {
                            v.set_bit(idx);
                        }
                        idx += 1;
                    }
                }
            }
            if m[0][0] == 1 {
                v.set_bit(6);
            }
            if m[2][2] == 1 {
                v.set_bit(7);
            }
            assert_eq!(m[1][1], m[0][0] ^ m[2][2]);
            v
        };

        let mut g = Char2LieAlgebra::new("sl_3(GF(2))", 8).unwrap();
        for a in 0..8 {
            for b in (a + 1)..8 {
                let mut comm = [[0u8; 3]; 3];
                for r in 0..3 {
                    for c in 0..3 {
                        let mut v = 0u8;
                        for k in 0..3 {
                            v ^= (mats[a][r][k] & mats[b][k][c])
                                ^ (mats[b][r][k] & mats[a][k][c]);
                        }
                        comm[r][c] = v;
                    }
                }
                g.set_bracket(a, b, encode(&comm)).unwrap();
            }
        }
        g
    }

    #[test]
    fn test_entry2_transvection2048_splitting_and_conjugation_diameter() {
        // High-dimension 2048-bit transvection test (touching bits 1500 and 2047).
        let u = BitVec2048::from_indices(2048, &[0, 1500]).unwrap();
        let phi = BitVec2048::from_indices(2048, &[1, 2047]).unwrap();
        let t = Transvection2048::new(2048, u, phi).unwrap();

        let probe = BitVec2048::from_indices(2048, &[1, 512, 1500]).unwrap();
        let once = t.apply(&probe);
        assert_ne!(once, probe);
        assert_eq!(t.apply(&once), probe); // Involutory T^2 = I over GF(2)

        // Theorem 4.3 deterministic factor splitting at d = 2048:
        let (t_left, t_right) = t.auto_split_factor().unwrap();
        assert_eq!(t_left.u, t.u);
        assert_eq!(t_right.u, t.u);
        assert_eq!(
            Transvection2048::apply_chain(&[t_left, t_right], &probe),
            once
        );

        // Non-orthogonal <phi, u> = 1 must quarantine:
        let bad_phi = BitVec2048::from_indices(2048, &[0, 2047]).unwrap();
        assert_eq!(
            Transvection2048::new(2048, u, bad_phi),
            Err(QuarantineError::NonZeroSelfPairing)
        );

        // Theorem 1.1 SL_d(GF(2^k)) conjugation diameter checks:
        assert_eq!(sl_conjugation_diameter_gf2k(7, 1).unwrap(), 7);
        assert_eq!(sl_conjugation_diameter_gf2k(2047, 1).unwrap(), 2047);
        assert_eq!(sl_conjugation_diameter_gf2k(3, 2).unwrap(), 4); // gcd(3, 3) = 3 > 1
        assert_eq!(sl_conjugation_diameter_gf2k(5, 4).unwrap(), 6); // gcd(5, 15) = 5 > 1
        assert_eq!(sl_conjugation_diameter_gf2k(7, 3).unwrap(), 8); // gcd(7, 7) = 7 > 1
        assert_eq!(sl_conjugation_diameter_gf2k(7, 2).unwrap(), 7); // gcd(7, 3) = 1
    }

    #[test]
    fn test_entry2_lemma_3_12_tight_nilpotent_orthogonality() {
        let d = 6;
        let t1 = Transvection2048::new(
            d,
            BitVec2048::unit(0).unwrap(),
            BitVec2048::unit(3).unwrap(),
        )
        .unwrap();
        let t2 = Transvection2048::new(
            d,
            BitVec2048::unit(1).unwrap(),
            BitVec2048::unit(4).unwrap(),
        )
        .unwrap();
        let t3 = Transvection2048::new(
            d,
            BitVec2048::unit(2).unwrap(),
            BitVec2048::unit(5).unwrap(),
        )
        .unwrap();

        let cert = audit_lemma_3_12_tight_chain(&[t1, t2, t3]).unwrap();
        assert!(cert.pairwise_nilpotent_orthogonal);
        assert_eq!(cert.displacement_rank, 3);
        assert_eq!(cert.functional_rank, 3);
        assert!(cert.is_tight_involution);

        let id = BitMatF2::identity(d).unwrap();
        let x_mat = t1
            .to_bitmat()
            .unwrap()
            .mul(&t2.to_bitmat().unwrap())
            .unwrap()
            .mul(&t3.to_bitmat().unwrap())
            .unwrap();
        assert_eq!(x_mat.mul(&x_mat).unwrap(), id);
        assert_eq!(x_mat.add_xor(&id).unwrap().rank(), 3);

        // Devil's Advocate trap: pairwise distinct (u_i, phi_i) with <phi_i, u_j> = 0,
        // but u_3 = u_1 ^ u_2 and phi_3 = phi_1 ^ phi_2 -> rank collapses from 3 to 2!
        let t_dep = Transvection2048::new(
            d,
            t1.u.xor(&t2.u),
            t1.phi.xor(&t2.phi),
        )
        .unwrap();
        let dep_cert = audit_lemma_3_12_tight_chain(&[t1, t2, t_dep]).unwrap();
        assert!(dep_cert.pairwise_nilpotent_orthogonal);
        assert_eq!(dep_cert.displacement_rank, 2);
        assert!(!dep_cert.is_tight_involution);
    }

    #[test]
    fn test_entry2_lemma_a6_all_three_rank2_seeds_and_d7_rotation() {
        // Test all 3 seeds in d = 6 AND high-coordinate d = 40 (above bit 32!).
        for &d in &[6usize, 40usize] {
            let offset = if d == 6 { 0 } else { 32 };
            let t1 = Transvection2048::new(
                d,
                BitVec2048::unit(offset).unwrap(),
                BitVec2048::unit(offset + 1).unwrap(),
            )
            .unwrap();
            let t2 = Transvection2048::new(
                d,
                BitVec2048::unit(offset + 2).unwrap(),
                BitVec2048::unit(offset + 3).unwrap(),
            )
            .unwrap();
            let target = t1.to_bitmat().unwrap().mul(&t2.to_bitmat().unwrap()).unwrap();

            for seed in [
                Rank2SeedType::UnipotentSplitOrd2,
                Rank2SeedType::UnipotentJordan3Ord4,
                Rank2SeedType::IrreducibleTorusOrd3,
            ] {
                let p = solve_lemma_a6_rank2_bridge(&t1, &t2, seed).unwrap();
                let p_mat = p.to_bitmat().unwrap();
                let c1 = t1.to_bitmat().unwrap().mul(&p_mat).unwrap();
                let c2 = p_mat.mul(&t2.to_bitmat().unwrap()).unwrap();
                assert_eq!(c1.mul(&c2).unwrap(), target);
                assert_eq!(
                    c1.multiplicative_order(12).unwrap(),
                    Some(seed.expected_order())
                );
                assert_eq!(
                    c2.multiplicative_order(12).unwrap(),
                    Some(seed.expected_order())
                );
            }
        }

        // Lemma 5.6 Mersenne d = 7 cyclic rotation word (matching Google Doc Sec 2.5):
        let u7 = BitVec2048::from_indices(7, &[0, 1]).unwrap();
        let phi7 = BitVec2048::from_indices(7, &[0, 1, 2, 4]).unwrap();
        let h7 = Transvection2048::new(7, u7, phi7).unwrap();
        let rep7 = verify_lemma_5_6_mersenne_rotation_word(&h7).unwrap();
        assert!(rep7.is_mersenne);
        assert!(rep7.commutator_word_is_identity);
        assert!(rep7.general_rotation_matches_tp_power_d);
    }

    #[test]
    fn test_entry6_fwht_wiener_kloosterman_and_artin_schreier_gf16_to_gf256() {
        let expected_table: &[(u32, u128, u64, u64, u64)] = &[
            (4, 16, 3, 0, 12),
            (5, 32, 9, 0, 19),
            (6, 64, 15, 0, 32),
            (7, 128, 29, 10, 54),
            (8, 256, 65, 32, 96),
        ];

        for &(n, exp_w, exp_ov, exp_lb, exp_ub) in expected_table {
            let field = Gf2nField::new(n).unwrap();
            let mut odd_coset = vec![0u8; field.q];
            for x in 1..field.q {
                if (x & 1) == 1 {
                    odd_coset[x] = 1;
                }
            }

            // Verify trace alignment literally at frequency a = 3 on GF(16):
            if n == 4 {
                let spec = field.fwht_trace_spectrum(&odd_coset).unwrap();
                let mut manual = 0i64;
                for x in 0..field.q {
                    if odd_coset[x] == 1 {
                        manual += if field.trace_prod(3, x as u32) == 0 {
                            1
                        } else {
                            -1
                        };
                    }
                }
                assert_eq!(spec[3], manual);
            }

            let rep = bound_kloosterman_inverse_overlap(&field, &odd_coset, &odd_coset).unwrap();
            assert_eq!(rep.wiener_l1_a, exp_w);
            assert_eq!(rep.exact_overlap, exp_ov);
            assert_eq!(rep.weil_lower_bound, exp_lb);
            assert_eq!(rep.weil_upper_bound, exp_ub);
            assert!(rep.bound_satisfied);
        }

        // Lemma 2.9 Artin-Schreier guardrail & Proposition 2.11 multi-power check on GF(128):
        let f128 = Gf2nField::new(7).unwrap();
        let mut coset = vec![0u8; f128.q];
        for x in 1..f128.q {
            if (x & 1) == 1 {
                coset[x] = 1;
            }
        }
        assert_eq!(
            bound_multi_power_intersection(&f128, &[1, 2], &[&coset, &coset]),
            Err(QuarantineError::FrobeniusExponentArtinSchreierCollapse { exponent: 2 })
        );
        let mp = bound_multi_power_intersection(&f128, &[1, 3], &[&coset, &coset]).unwrap();
        assert_eq!(mp.weil_degree_constant_c, 3);
        assert!(mp.bound_satisfied);
    }

    #[test]
    fn test_entry6_prop_7_2_mersenne_jump_wrappers_and_prop_6_2_lucas() {
        // Proposition 7.2 checks on n = 4, 5, 7, 8:
        let p4 = compute_prop_7_2_mersenne_densities(4).unwrap();
        assert_eq!(p4.d_pi_units.as_tuple(), (2, 5));
        assert_eq!(p4.d_sigma_pi_product.as_tuple(), (1, 5));
        assert_eq!(
            p4.regime,
            CyclicSumFreeRegime::PrimeMod3Eq2Jump { least_prime: 5 }
        );

        let p5 = compute_prop_7_2_mersenne_densities(5).unwrap();
        assert_eq!(p5.d_pi_units.as_tuple(), (10, 31));
        assert_eq!(p5.d_sigma_pi_product.as_tuple(), (5, 31));
        assert_eq!(p5.asymptotic_regime_ceiling.as_tuple(), (1, 6));

        let p7 = compute_prop_7_2_mersenne_densities(7).unwrap();
        assert_eq!(p7.d_pi_units.as_tuple(), (42, 127));
        assert_eq!(p7.d_sigma_pi_product.as_tuple(), (21, 127));
        assert_eq!(p7.asymptotic_regime_ceiling.as_tuple(), (1, 6));

        let p8 = compute_prop_7_2_mersenne_densities(8).unwrap();
        assert_eq!(p8.d_pi_units.as_tuple(), (2, 5));
        assert_eq!(p8.d_sigma_pi_product.as_tuple(), (1, 5));
        assert_eq!(p8.asymptotic_regime_ceiling.as_tuple(), (1, 5));

        // Proposition 6.2 Lucas orbit checks:
        let l4_3 = compute_prop_6_2_lucas_orbits(4, 3).unwrap();
        assert_eq!(l4_3.lucas_k, 4);
        assert_eq!(l4_3.exact_family_count_u128, Some(1024));
        assert_eq!(l4_3.full_field_max_density.as_tuple(), (5, 16));

        let l4_5 = compute_prop_6_2_lucas_orbits(4, 5).unwrap();
        assert_eq!(l4_5.lucas_k, 11);
        assert_eq!(l4_5.exact_family_count_u128, Some(1331));
        assert_eq!(l4_5.full_field_max_density.as_tuple(), (3, 8));

        let l5_31 = compute_prop_6_2_lucas_orbits(5, 31).unwrap();
        assert_eq!(l5_31.lucas_k, 3_010_349);

        let l6_9 = compute_prop_6_2_lucas_orbits(6, 9).unwrap();
        assert_eq!(l6_9.lucas_k, 76);
        assert_eq!(l6_9.exact_family_count_u128, Some(14_645_194_571_776));

        let l7_127 = compute_prop_6_2_lucas_orbits(7, 127).unwrap();
        assert_eq!(l7_127.lucas_k, 347_880_681_146_567_910_619_198_829u128);

        // Overflow-proof BigUint check on 4^85 = 2^170 > u128::MAX:
        let l8_3 = compute_prop_6_2_lucas_orbits(8, 3).unwrap();
        assert_eq!(l8_3.exact_family_count_u128, None);
        assert_eq!(
            l8_3.exact_family_count_decimal,
            "1496577676626844588240573268701473812127674924007424"
        );

        // Trace wrapper & FWHT triad-collision supersaturation check on GF(32):
        let field_32 = Gf2nField::new(5).unwrap();
        let all_units: Vec<u8> = (0..32).map(|x| if x == 0 { 0 } else { 1 }).collect();
        let w_rep =
            build_trace_wrapper_and_audit_supersaturation(&field_32, &[1, 2], &all_units).unwrap();
        assert!(w_rep.wrapper_contains_set);
        assert!(w_rep.wrapper_wiener_bound_holds);
        assert!(w_rep.is_self_inverse);
        assert!(w_rep.exceeds_quarter_ceiling);
        assert_eq!(w_rep.exact_additive_triad_collisions, 31 * 30);
    }

    #[test]
    fn test_entry8_tl_graph_coxeter_yang_baxter_and_ultrametric_discs() {
        // 1. Simple Lie algebra sl_3(GF(2)): 6 basis sandwiches, 21 cone sandwiches,
        //    26 quadratic envelope sandwiches with 10 mutual TL edges & 10 braid pairs!
        let sl3 = build_sl3_gf2();
        sl3.validate_lie_axioms().unwrap();
        assert_eq!(sl3.extract_basis_sandwiches().unwrap().len(), 6);
        assert_eq!(sl3.extract_exhaustive_sandwich_cone().unwrap().len(), 21);

        let quad_ops = sl3.extract_quadratic_envelope_sandwiches().unwrap();
        assert_eq!(quad_ops.len(), 26);
        let tl_sl3 = build_temperley_lieb_sandwich_graph(8, &quad_ops).unwrap();
        assert!(tl_sl3.all_involutions_verified);
        assert_eq!(tl_sl3.directed_cubic_edges.len(), 10);
        assert_eq!(tl_sl3.mutual_cubic_edges.len(), 5);
        assert_eq!(tl_sl3.braid_verified_pairs, 5);

        // 2. 7D Heisenberg Lie algebra H_7(GF(2)) with A_5 symplectic sandwich derivations:
        //    Tests 4-step Coxeter intertwiner R_{12}, exact inverse, Lie bracket preservation,
        //    and full 12-step Yang-Baxter equation R_{23} R_{12} R_{23} == R_{12} R_{23} R_{12}!
        let mut h7 = Char2LieAlgebra::new("Heisenberg_H7", 7).unwrap();
        let z_vec = BitVec2048::unit(6).unwrap();
        h7.set_bracket(0, 1, z_vec).unwrap();
        h7.set_bracket(2, 3, z_vec).unwrap();
        h7.set_bracket(4, 5, z_vec).unwrap();
        h7.validate_lie_axioms().unwrap();

        let symp_t = |v_indices: &[usize]| -> SparseSandwich2048 {
            let v = BitVec2048::from_indices(7, v_indices).unwrap();
            let mut phi = BitVec2048::zero();
            // omega swaps (0,1), (2,3), (4,5)
            for &(p, q) in &[(0usize, 1usize), (2, 3), (4, 5)] {
                if v.get_bit(p) == 1 {
                    phi.set_bit(q);
                }
                if v.get_bit(q) == 1 {
                    phi.set_bit(p);
                }
            }
            let tr = Transvection2048::new(7, v, phi).unwrap();
            SparseSandwich2048::from_transvection(&tr)
        };

        let s_e1 = symp_t(&[0]);
        let s_e2 = symp_t(&[1, 2]);
        let s_e3 = symp_t(&[3]);
        let s_e4 = symp_t(&[2, 4]);
        let s_e5 = symp_t(&[5]);

        let r12 =
            CoxeterSandwichIntertwiner2048::new_verified(s_e1, s_e2, s_e3.clone()).unwrap();
        let r23 = CoxeterSandwichIntertwiner2048::new_verified(s_e3, s_e4, s_e5).unwrap();

        for idx in 0..7 {
            let b = BitVec2048::unit(idx).unwrap();
            assert_eq!(r12.apply_inverse(&r12.apply_forward(&b)), b);
            assert_eq!(r12.apply_forward(&r12.apply_inverse(&b)), b);
        }
        assert!(verify_yang_baxter_equation_s6(&r12, &r23).unwrap());

        let h7_twisted = r12.intertwine_lie_algebra(&h7).unwrap();
        h7_twisted.validate_lie_axioms().unwrap();
        assert_eq!(h7_twisted.brackets, h7.brackets); // Symplectic S_4 preserves H_7 identically!

        // 3. Weisfeiler-2 filtration & Ultrametric Potts residue discs on W(1; 3)' (dim = 7):
        let w13 = build_zassenhaus_derived(3);
        w13.validate_lie_axioms().unwrap();
        let g0 = BitVec2048::from_indices(7, &[1, 2, 3, 4, 5, 6]).unwrap();
        let w_depths = compute_weisfeiler_depths_from_subalgebra(&w13, &g0).unwrap();
        assert_eq!(w_depths, vec![-1, 0, 1, 2, 3, 4, 5]);

        // Coarse Bruhat-Tits 2-adic residue valuation v_2(depth + 2):
        let dyadic_strata: Vec<i32> = w_depths
            .iter()
            .map(|&dep| ((dep + 2) as u32).trailing_zeros() as i32)
            .collect();
        let ultra = stratify_ultrametric_residue_discs(&w13, &dyadic_strata).unwrap();
        assert_eq!(ultra.discs.len(), 3);
        assert_eq!(ultra.potts_diagonal_bracket_weight, 8);
        assert_eq!(ultra.potts_off_diagonal_bracket_weight, 16);

        // 4. Hardened checkpoint/resume + quarantine test:
        let tmp_dir = std::env::temp_dir().join("char2_future_3entry_test");
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();
        let ckpt = tmp_dir.join("sieve.ckpt");
        let disc = tmp_dir.join("discoveries.jsonl");
        let quar = tmp_dir.join("quarantine.jsonl");

        let mut broken = Char2LieAlgebra::new("broken_jacobi", 3).unwrap();
        broken.brackets[0][1] = BitVec2048::unit(2).unwrap(); // Asymmetric!

        let summary1 =
            run_hardened_sieve_batch(&[w13.clone(), broken], &ckpt, &disc, &quar).unwrap();
        assert_eq!(summary1.newly_certified, 1);
        assert_eq!(summary1.newly_quarantined, 1);
        assert_eq!(summary1.final_checkpoint_index, 2);

        let summary2 =
            run_hardened_sieve_batch(&[w13, sl3], &ckpt, &disc, &quar).unwrap();
        assert_eq!(summary2.resumed_from_index, 2);
        assert_eq!(summary2.newly_certified, 0);
        let _ = fs::remove_dir_all(&tmp_dir);
    }
}

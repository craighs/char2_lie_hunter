//! future_annulment_metabelian_sieve.rs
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
                }
                Ordering::Greater => {
                    out.push(other.terms[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        while i < self.terms.len() {
            out.push(self.terms[i].clone());
            i += 1;
        }
        while j < other.terms.len() {
            out.push(other.terms[j].clone());
            j += 1;
        }
        Self { terms: out }
    }

    pub fn truncate_degree(&self, max_deg: usize) -> Self {
        let terms = self
            .terms
            .iter()
            .filter(|m| m.degree() <= max_deg)
            .cloned()
            .collect();
        Self { terms }
    }

    /// Non-recursive `O(d log d)` Hall/Lyndon-Shirshov reduction in `L / [[L, L], [L, L]]`.
    pub fn reduce_left_normed(seq: &[u8]) -> Self {
        match seq.len() {
            0 => Self::zero(),
            1 => Self::generator(seq[0]),
            _ => {
                let (mut a, mut b) = (seq[0], seq[1]);
                if a == b {
                    return Self::zero();
                }
                if a < b {
                    std::mem::swap(&mut a, &mut b);
                }
                let mut tail = seq[2..].to_vec();
                tail.sort_unstable();
                if tail.is_empty() || b <= tail[0] {
                    let mut out_seq = Vec::with_capacity(seq.len());
                    out_seq.push(a);
                    out_seq.push(b);
                    out_seq.extend_from_slice(&tail);
                    return Self {
                        terms: vec![MetabelianMonomial { seq: out_seq }],
                    };
                }
                let c = tail[0];
                let rest = &tail[1..];

                let mut tail1 = Vec::with_capacity(rest.len() + 1);
                tail1.push(b);
                tail1.extend_from_slice(rest);
                tail1.sort_unstable();
                let mut seq1 = Vec::with_capacity(seq.len());
                seq1.push(a);
                seq1.push(c);
                seq1.extend_from_slice(&tail1);

                let mut tail2 = Vec::with_capacity(rest.len() + 1);
                tail2.push(a);
                tail2.extend_from_slice(rest);
                tail2.sort_unstable();
                let mut seq2 = Vec::with_capacity(seq.len());
                seq2.push(b);
                seq2.push(c);
                seq2.extend_from_slice(&tail2);

                Self::from_monomials(vec![
                    MetabelianMonomial { seq: seq1 },
                    MetabelianMonomial { seq: seq2 },
                ])
            }
        }
    }

    /// Exact Lie bracket `[self, other]` in `L / [[L, L], [L, L]]` over `GF(2)`.
    pub fn bracket(&self, other: &Self) -> Self {
        let mut acc = Self::zero();
        for m1 in &self.terms {
            for m2 in &other.terms {
                let d1 = m1.degree();
                let d2 = m2.degree();
                if d1 >= 2 && d2 >= 2 {
                    continue;
                }
                let term = if d1 == 1 && d2 == 1 {
                    Self::reduce_left_normed(&[m1.seq[0], m2.seq[0]])
                } else if d1 >= 2 && d2 == 1 {
                    let mut seq = Vec::with_capacity(d1 + 1);
                    seq.extend_from_slice(&m1.seq);
                    seq.push(m2.seq[0]);
                    Self::reduce_left_normed(&seq)
                } else {
                    let mut seq = Vec::with_capacity(d2 + 1);
                    seq.extend_from_slice(&m2.seq);
                    seq.push(m1.seq[0]);
                    Self::reduce_left_normed(&seq)
                };
                acc = acc.add(&term);
            }
        }
        acc
    }

    /// Applies an endomorphism `x_i -> images[i - 1]` (`1 <= i <= n`) with optional degree cap.
    pub fn apply_endomorphism(
        &self,
        images: &[MetabelianLiePoly],
        max_deg: Option<usize>,
    ) -> Result<Self, QuarantineError> {
        let n = images.len();
        let mut acc = Self::zero();
        for mon in &self.terms {
            if mon.seq.is_empty() {
                continue;
            }
            for &g in &mon.seq {
                if g == 0 || (g as usize) > n {
                    return Err(QuarantineError::MetabelianGeneratorOutOfBounds {
                        gen_idx: g,
                        rank_n: n,
                    });
                }
            }
            let mut cur = images[(mon.seq[0] - 1) as usize].clone();
            if let Some(cap) = max_deg {
                cur = cur.truncate_degree(cap);
            }
            for &g in &mon.seq[1..] {
                cur = cur.bracket(&images[(g - 1) as usize]);
                if let Some(cap) = max_deg {
                    cur = cur.truncate_degree(cap);
                }
                if cur.is_zero() {
                    break;
                }
            }
            acc = acc.add(&cur);
        }
        Ok(acc)
    }

    /// Enumerates all canonical Hall/Lyndon-Shirshov basis monomials of degree `deg >= 1`.
    pub fn enumerate_basis_degree(n: usize, deg: usize) -> Vec<MetabelianMonomial> {
        let mut out = Vec::new();
        if n == 0 || deg == 0 {
            return out;
        }
        if deg == 1 {
            for i in 1..=(n as u8) {
                out.push(MetabelianMonomial { seq: vec![i] });
            }
            return out;
        }
        fn rec_tail(
            n: u8,
            min_val: u8,
            rem: usize,
            prefix: &mut Vec<u8>,
            out: &mut Vec<MetabelianMonomial>,
        ) {
            if rem == 0 {
                out.push(MetabelianMonomial {
                    seq: prefix.clone(),
                });
                return;
            }
            for v in min_val..=n {
                prefix.push(v);
                rec_tail(n, v, rem - 1, prefix, out);
                prefix.pop();
            }
        }
        let n8 = n as u8;
        for i1 in 2..=n8 {
            for i2 in 1..i1 {
                let mut prefix = Vec::with_capacity(deg);
                prefix.push(i1);
                prefix.push(i2);
                rec_tail(n8, i2, deg - 2, &mut prefix, &mut out);
            }
        }
        out.sort();
        out
    }
}

/// The 4 canonical generating moves of `Aut(L / L'')` over `GF(2)` for `n >= 4` from
/// Umirbaev Theorem 3 (https://arxiv.org/pdf/2611.38290, `char(GF(2)) = 2 != 3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UmirbaevMove {
    Transvection12,
    CyclicShift,
    TameQuadraticEpsilon,
    WildCheinTau,
}

impl UmirbaevMove {
    pub fn generator_images(&self, n: usize) -> Result<Vec<MetabelianLiePoly>, QuarantineError> {
        if n < 3 {
            return Err(QuarantineError::WildProbeRequiresAtLeastThreeGenerators { found: n });
        }
        let mut imgs: Vec<MetabelianLiePoly> = (1..=(n as u8))
            .map(MetabelianLiePoly::generator)
            .collect();
        match self {
            UmirbaevMove::Transvection12 => {
                let x2 = imgs[1].clone();
                { let __tmp_val = imgs[0].add(&x2); imgs[0] = __tmp_val; }
            }
            UmirbaevMove::CyclicShift => {
                let mut shifted = Vec::with_capacity(n);
                for i in 1..n {
                    shifted.push(MetabelianLiePoly::generator((i + 1) as u8));
                }
                shifted.push(MetabelianLiePoly::generator(1));
                imgs = shifted;
            }
            UmirbaevMove::TameQuadraticEpsilon => {
                let x23 = imgs[1].bracket(&imgs[2]);
                { let __tmp_val = imgs[0].add(&x23); imgs[0] = __tmp_val; }
            }
            UmirbaevMove::WildCheinTau => {
                let x23 = imgs[1].bracket(&imgs[2]);
                let x23_1 = x23.bracket(&imgs[0]);
                { let __tmp_val = imgs[0].add(&x23_1); imgs[0] = __tmp_val; }
            }
        }
        Ok(imgs)
    }
}

/// Result of bounded BFS canonicalization of a presented metabelian quotient `L / (L'' + R)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetabelianOrbitCanonicalCert {
    pub rank_n: usize,
    pub max_degree: usize,
    pub allow_wild_tau: bool,
    pub explored_states: usize,
    pub canonical_relator_basis: Vec<MetabelianLiePoly>,
    pub canonicalizing_word: Vec<UmirbaevMove>,
}

/// Converts metabelian polynomials up to `max_deg` into a unique RREF basis.
pub fn rref_metabelian_relators(
    n: usize,
    max_deg: usize,
    relators: &[MetabelianLiePoly],
) -> Vec<MetabelianLiePoly> {
    let mut hall_basis = Vec::new();
    for deg in 1..=max_deg {
        hall_basis.extend(MetabelianLiePoly::enumerate_basis_degree(n, deg));
    }
    let total_dim = hall_basis.len();
    if total_dim == 0 || total_dim > MAX_DIM_512 {
        let mut basis: Vec<MetabelianLiePoly> = Vec::new();
        for r in relators {
            let mut v = r.truncate_degree(max_deg);
            for b in &basis {
                if let Some(lead) = b.terms.first() {
                    if v.terms.binary_search(lead).is_ok() {
                        v = v.add(b);
                    }
                }
            }
            if let Some(new_lead) = v.terms.first().cloned() {
                for b in &mut basis {
                    if b.terms.binary_search(&new_lead).is_ok() {
                        *b = b.add(&v);
                    }
                }
                basis.push(v);
                basis.sort_by(|a, b| a.terms.first().cmp(&b.terms.first()));
            }
        }
        return basis;
    }

    let mut index_map = BTreeMap::new();
    for (idx, m) in hall_basis.iter().enumerate() {
        index_map.insert(m.clone(), idx);
    }
    let mut sub = Subspace512::empty(total_dim);
    for rel in relators {
        let mut bv = BitVec512::zero();
        for m in &rel.terms {
            if m.degree() <= max_deg {
                if let Some(&idx) = index_map.get(m) {
                    bv.set_bit(idx);
                }
            }
        }
        sub.insert(bv);
    }
    let mut out = Vec::with_capacity(sub.dim());
    for row in &sub.rows {
        let mut terms = Vec::new();
        for idx in 0..total_dim {
            if row.get_bit(idx) == 1 {
                terms.push(hall_basis[idx].clone());
            }
        }
        out.push(MetabelianLiePoly { terms });
    }
    out
}

/// Bounded BFS canonicalizer over Umirbaev's Theorem 3 move set (`n >= 4`).
pub fn canonicalize_metabelian_orbit_bfs(
    n: usize,
    max_deg: usize,
    relators: &[MetabelianLiePoly],
    allow_wild_tau: bool,
    max_depth: usize,
    max_states: usize,
) -> Result<MetabelianOrbitCanonicalCert, QuarantineError> {
    if n < 4 {
        return Err(QuarantineError::MetabelianRankTooSmallForTheorem3 { rank_n: n });
    }
    let moves: &[UmirbaevMove] = if allow_wild_tau {
        &[
            UmirbaevMove::Transvection12,
            UmirbaevMove::CyclicShift,
            UmirbaevMove::TameQuadraticEpsilon,
            UmirbaevMove::WildCheinTau,
        ]
    } else {
        &[
            UmirbaevMove::Transvection12,
            UmirbaevMove::CyclicShift,
            UmirbaevMove::TameQuadraticEpsilon,
        ]
    };
    let move_imgs: Vec<(UmirbaevMove, Vec<MetabelianLiePoly>)> = moves
        .iter()
        .map(|mv| Ok((*mv, mv.generator_images(n)?)))
        .collect::<Result<Vec<_>, QuarantineError>>()?;

    let start_basis = rref_metabelian_relators(n, max_deg, relators);
    let mut visited: BTreeMap<Vec<MetabelianLiePoly>, Vec<UmirbaevMove>> = BTreeMap::new();
    let mut queue: VecDeque<(Vec<MetabelianLiePoly>, Vec<UmirbaevMove>)> = VecDeque::new();

    visited.insert(start_basis.clone(), Vec::new());
    queue.push_back((start_basis.clone(), Vec::new()));

    let mut best_state = start_basis;
    let mut best_word = Vec::new();

    while let Some((cur_state, cur_word)) = queue.pop_front() {
        if cur_state < best_state {
            best_state = cur_state.clone();
            best_word = cur_word.clone();
        }
        if cur_word.len() >= max_depth || visited.len() >= max_states {
            continue;
        }
        for (mv, imgs) in &move_imgs {
            let mut mapped = Vec::with_capacity(cur_state.len());
            for rel in &cur_state {
                mapped.push(rel.apply_endomorphism(imgs, Some(max_deg))?);
            }
            let next_rref = rref_metabelian_relators(n, max_deg, &mapped);
            if !visited.contains_key(&next_rref) {
                let mut next_word = cur_word.clone();
                next_word.push(*mv);
                visited.insert(next_rref.clone(), next_word.clone());
                queue.push_back((next_rref, next_word));
                if visited.len() >= max_states {
                    break;
                }
            }
        }
    }

    Ok(MetabelianOrbitCanonicalCert {
        rank_n: n,
        max_degree: max_deg,
        allow_wild_tau,
        explored_states: visited.len(),
        canonical_relator_basis: best_state,
        canonicalizing_word: best_word,
    })
}

/// Extracts the truncated degree-`<= max_deg` metabelian quotient relator basis of `alg`.
pub fn extract_metabelian_relators_from_lie(
    alg: &BitLie512,
    generators: &[BitVec512],
    max_deg: usize,
) -> Result<Vec<MetabelianLiePoly>, QuarantineError> {
    alg.validate_bounds()?;
    let n = generators.len();
    let d1 = alg.derived_subspace();
    let d2 = alg.product_subspace(&d1, &d1);

    let mut hall_basis = Vec::new();
    for deg in 1..=max_deg {
        hall_basis.extend(MetabelianLiePoly::enumerate_basis_degree(n, deg));
    }
    let total_hall = hall_basis.len();
    if total_hall == 0 || total_hall > MAX_DIM_512 {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: total_hall,
            max_supported: MAX_DIM_512,
        });
    }

    let mut eval_images = Vec::with_capacity(total_hall);
    for mon in &hall_basis {
        let mut cur = generators[(mon.seq[0] - 1) as usize];
        for &g in &mon.seq[1..] {
            cur = alg.bracket_vecs(&cur, &generators[(g - 1) as usize]);
        }
        eval_images.push(d2.reduce_mod(cur));
    }

    let mut eqs = Vec::new();
    for col in 0..alg.d {
        let mut eq = BitVec512::zero();
        let mut nz = false;
        for (h_idx, img) in eval_images.iter().enumerate() {
            if img.get_bit(col) == 1 {
                eq.set_bit(h_idx);
                nz = true;
            }
        }
        if nz {
            eqs.push(eq);
        }
    }

    let null_vecs = Subspace512::nullspace_of_equations(total_hall, &eqs);
    let mut rels = Vec::with_capacity(null_vecs.len());
    for nv in null_vecs {
        let mut terms = Vec::new();
        for h_idx in 0..total_hall {
            if nv.get_bit(h_idx) == 1 {
                terms.push(hall_basis[h_idx].clone());
            }
        }
        rels.push(MetabelianLiePoly { terms });
    }
    Ok(rref_metabelian_relators(n, max_deg, &rels))
}

// =========================================================================================
// SECTION 5: UMIRBAEV PROPOSITION 1 & COROLLARY 2B FOX-JACOBIAN OBSTRUCTION + WILD PROBE
// =========================================================================================

/// Noncommutative word `y_{i_1} ... y_{i_k}` in `A = GF(2)<y_1, ..., y_n>` (`vec![]` = `1`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AssocWord {
    pub letters: Vec<u8>,
}

impl AssocWord {
    #[inline]
    pub fn degree(&self) -> usize {
        self.letters.len()
    }
}

impl PartialOrd for AssocWord {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AssocWord {
    fn cmp(&self, other: &Self) -> Ordering {
        self.letters
            .len()
            .cmp(&other.letters.len())
            .then_with(|| self.letters.cmp(&other.letters))
    }
}

/// Exact polynomial in the free associative algebra `A = GF(2)<y_1, ..., y_n>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssocPolyF2 {
    pub words: Vec<AssocWord>,
}

impl AssocPolyF2 {
    #[inline]
    pub const fn zero() -> Self {
        Self { words: Vec::new() }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            words: vec![AssocWord {
                letters: Vec::new(),
            }],
        }
    }

    #[inline]
    pub fn generator(i: u8) -> Self {
        Self {
            words: vec![AssocWord { letters: vec![i] }],
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.words.is_empty()
    }

    pub fn from_words(mut ws: Vec<AssocWord>) -> Self {
        ws.sort();
        let mut out = Vec::with_capacity(ws.len());
        for w in ws {
            if out.last() == Some(&w) {
                out.pop();
            } else {
                out.push(w);
            }
        }
        Self { words: out }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut combined = Vec::with_capacity(self.words.len() + other.words.len());
        combined.extend_from_slice(&self.words);
        combined.extend_from_slice(&other.words);
        Self::from_words(combined)
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut prod = Vec::with_capacity(self.words.len() * other.words.len());
        for w1 in &self.words {
            for w2 in &other.words {
                let mut letters = Vec::with_capacity(w1.letters.len() + w2.letters.len());
                letters.extend_from_slice(&w1.letters);
                letters.extend_from_slice(&w2.letters);
                prod.push(AssocWord { letters });
            }
        }
        Self::from_words(prod)
    }

    /// Associative commutator `[self, other] = self * other + other * self` over `GF(2)`.
    #[inline]
    pub fn comm(&self, other: &Self) -> Self {
        self.mul(other).add(&other.mul(self))
    }

    /// Projects `self` to `B = A / C = GF(2)[z_1, ..., z_n]` by sorting letters of each word.
    pub fn abelianize(&self) -> Self {
        let mut sorted_ws = Vec::with_capacity(self.words.len());
        for w in &self.words {
            let mut letters = w.letters.clone();
            letters.sort_unstable();
            sorted_ws.push(AssocWord { letters });
        }
        Self::from_words(sorted_ws)
    }

    /// Exact membership test `self in C` (the commutator ideal of `A = GF(2)<y_1, ..., y_n>`).
    #[inline]
    pub fn is_in_commutator_ideal(&self) -> bool {
        self.abelianize().is_zero()
    }

    /// Extracts the homogeneous component of degree `deg`.
    pub fn homogeneous_part(&self, deg: usize) -> Self {
        let ws = self
            .words
            .iter()
            .filter(|w| w.degree() == deg)
            .cloned()
            .collect();
        Self { words: ws }
    }

    /// Embeds a `MetabelianLiePoly` element into `A = GF(2)<y_1, ..., y_n>` via `[u, v] = uv + vu`.
    pub fn from_metabelian_lie(poly: &MetabelianLiePoly) -> Self {
        let mut acc = Self::zero();
        for mon in &poly.terms {
            if mon.seq.is_empty() {
                continue;
            }
            let mut cur = Self::generator(mon.seq[0]);
            for &v in &mon.seq[1..] {
                cur = cur.comm(&Self::generator(v));
            }
            acc = acc.add(&cur);
        }
        acc
    }

    /// Unique Fox right-derivative decomposition in `I_A = A y_1 (+) ... (+) A y_n`.
    pub fn fox_right_derivatives(
        &self,
        n: usize,
        component_idx: usize,
    ) -> Result<Vec<AssocPolyF2>, QuarantineError> {
        let mut buckets: Vec<Vec<AssocWord>> = vec![Vec::new(); n];
        for w in &self.words {
            let last = match w.letters.last() {
                Some(&v) => v,
                None => {
                    return Err(QuarantineError::FoxConstantTermNonZero {
                        component: component_idx,
                    })
                }
            };
            if last == 0 || (last as usize) > n {
                return Err(QuarantineError::MetabelianGeneratorOutOfBounds {
                    gen_idx: last,
                    rank_n: n,
                });
            }
            let prefix = w.letters[..w.letters.len() - 1].to_vec();
            buckets[(last - 1) as usize].push(AssocWord { letters: prefix });
        }
        Ok(buckets.into_iter().map(AssocPolyF2::from_words).collect())
    }
}

/// Certificate from Umirbaev Proposition 1, Corollary 1, & Corollary 2b Fox-Jacobian Obstruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoxJacobianWildnessCert {
    pub rank_n: usize,
    pub koszul_row_shears_applied: usize,
    pub reduced_matrix_in_commutator_ideal: bool,
    pub trace_deg2_projection: AssocPolyF2,
    pub active_deg2_commutator_pairs: Vec<(u8, u8)>,
    pub is_wild_certified: bool,
}

/// Applies Umirbaev Proposition 1, Corollary 1, and Corollary 2b Koszul left-elementary row
/// reduction to an IA-endomorphism `phi = (f_1, ..., f_n)` of `A = GF(2)<y_1, ..., y_n>`.
pub fn certify_fox_jacobian_wildness(
    n: usize,
    components: &[AssocPolyF2],
) -> Result<FoxJacobianWildnessCert, QuarantineError> {
    if components.len() != n {
        return Err(QuarantineError::FoxEndomorphismLengthMismatch {
            expected_n: n,
            found: components.len(),
        });
    }
    if n < 3 {
        return Err(QuarantineError::WildProbeRequiresAtLeastThreeGenerators { found: n });
    }

    let mut deltas: Vec<AssocPolyF2> = Vec::with_capacity(n);
    for (i, fi) in components.iter().enumerate() {
        let yi = AssocPolyF2::generator((i + 1) as u8);
        let diff = fi.add(&yi);
        if !diff.is_in_commutator_ideal() {
            return Err(QuarantineError::FoxNotIAEndomorphismModCommutator { component: i + 1 });
        }
        deltas.push(diff);
    }

    let mut mat: Vec<Vec<AssocPolyF2>> = Vec::with_capacity(n);
    for (i, diff) in deltas.iter().enumerate() {
        mat.push(diff.fox_right_derivatives(n, i + 1)?);
    }

    let mut koszul_shears = 0usize;
    for row_i in 0..n {
        let mut guard = 0usize;
        while guard < 256 {
            guard += 1;
            let mut found_step: Option<(usize, usize, AssocPolyF2, AssocPolyF2)> = None;
            for col_k in (0..n).rev() {
                if col_k == row_i {
                    continue;
                }
                let ab_k = mat[row_i][col_k].abelianize();
                let mon_m = match ab_k.words.first() {
                    Some(w) => w.clone(),
                    None => continue,
                };
                let zk = (col_k + 1) as u8;
                for col_j in 0..n {
                    if col_j == col_k || col_j == row_i {
                        continue;
                    }
                    let zj = (col_j + 1) as u8;
                    if let Some(pos) = mon_m.letters.iter().position(|&x| x == zj) {
                        let mut u_letters = mon_m.letters.clone();
                        u_letters.remove(pos);
                        let mut partner = u_letters.clone();
                        partner.push(zk);
                        partner.sort_unstable();
                        let ab_j = mat[row_i][col_j].abelianize();
                        if ab_j
                            .words
                            .binary_search(&AssocWord { letters: partner })
                            .is_ok()
                        {
                            let u_poly = AssocPolyF2 {
                                words: vec![AssocWord { letters: u_letters }],
                            };
                            let mult_for_k = u_poly.mul(&AssocPolyF2::generator(zj));
                            let mult_for_j = u_poly.mul(&AssocPolyF2::generator(zk));
                            found_step = Some((col_j, col_k, mult_for_j, mult_for_k));
                            break;
                        }
                    }
                }
                if found_step.is_some() {
                    break;
                }
            }

            if let Some((col_j, col_k, mult_for_j, mult_for_k)) = found_step {
                let row_j_snapshot = mat[col_j].clone();
                let row_k_snapshot = mat[col_k].clone();
                mat[row_i][col_j] = mat[row_i][col_j].add(&mult_for_j);
                mat[row_i][col_k] = mat[row_i][col_k].add(&mult_for_k);
                for r in 0..n {
                    if !row_j_snapshot[r].is_zero() {
                        let term = mult_for_j.mul(&row_j_snapshot[r]);
                        mat[row_i][r] = mat[row_i][r].add(&term);
                    }
                    if !row_k_snapshot[r].is_zero() {
                        let term = mult_for_k.mul(&row_k_snapshot[r]);
                        mat[row_i][r] = mat[row_i][r].add(&term);
                    }
                }
                koszul_shears += 1;
            } else {
                break;
            }
        }
    }

    for i in 0..n {
        for j in 0..n {
            if !mat[i][j].is_in_commutator_ideal() {
                return Err(QuarantineError::FoxKoszulReductionResidualOutsideCommutator {
                    row: i + 1,
                    col: j + 1,
                });
            }
        }
    }

    let mut trace = AssocPolyF2::zero();
    for i in 0..n {
        trace = trace.add(&mat[i][i]);
    }
    let trace_deg2 = trace.homogeneous_part(2);

    let mut active_pairs = Vec::new();
    for i in 2..=(n as u8) {
        for j in 1..i {
            let lead_word = AssocWord {
                letters: vec![i, j],
            };
            if trace_deg2.words.binary_search(&lead_word).is_ok() {
                active_pairs.push((j, i));
            }
        }
    }
    let is_wild_certified = !trace_deg2.is_zero();

    Ok(FoxJacobianWildnessCert {
        rank_n: n,
        koszul_row_shears_applied: koszul_shears,
        reduced_matrix_in_commutator_ideal: true,
        trace_deg2_projection: trace_deg2,
        active_deg2_commutator_pairs: active_pairs,
        is_wild_certified,
    })
}

/// Result of probing a finite-dimensional char-2 Lie algebra presentation for wild Chein invariance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WildCheinPresentationProbe {
    pub num_generators: usize,
    pub generated_subalgebra_dim: usize,
    pub total_triples_tested: usize,
    pub nontrivial_cubic_triples: usize,
    pub valid_automorphism_triples: usize,
    pub involutory_automorphism_triples: usize,
    pub all_chein_triples_preserve_relations: bool,
}

/// Exact `A (+) A` graph-closure probe testing whether Umirbaev's wild cubic Chein involution
/// `tau_{i1; i2, i3}: g_{i1} -> g_{i1} + [[g_{i2}, g_{i3}], g_{i1}]` extends to a well-defined
/// involutory Lie automorphism on the finite-dimensional `GF(2)` Lie algebra generated by `gens`.
pub fn probe_wild_chein_invariance(
    alg: &BitLie512,
    gens: &[BitVec512],
) -> Result<WildCheinPresentationProbe, QuarantineError> {
    alg.validate_jacobi_lie()?;
    if 2 * alg.d > MAX_DIM_512 {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: 2 * alg.d,
            max_supported: MAX_DIM_512,
        });
    }
    let m = gens.len();
    if m < 3 {
        return Err(QuarantineError::WildProbeRequiresAtLeastThreeGenerators { found: m });
    }

    let mut a_gen = Subspace512::from_spanning(alg.d, gens);
    loop {
        let prev = a_gen.dim();
        let prod = alg.product_subspace(&a_gen, &a_gen);
        a_gen = a_gen.sum(&prod);
        if a_gen.dim() == prev {
            break;
        }
    }
    let gen_dim = a_gen.dim();

    let pack_pair = |u: &BitVec512, v: &BitVec512| -> BitVec512 {
        let mut out = *u;
        for bit in 0..alg.d {
            if v.get_bit(bit) == 1 {
                out.set_bit(alg.d + bit);
            }
        }
        out
    };
    let unpack_pair = |uv: &BitVec512| -> (BitVec512, BitVec512) {
        let mut u = BitVec512::zero();
        let mut v = BitVec512::zero();
        for bit in 0..alg.d {
            if uv.get_bit(bit) == 1 {
                u.set_bit(bit);
            }
            if uv.get_bit(alg.d + bit) == 1 {
                v.set_bit(bit);
            }
        }
        (u, v)
    };

    let mut total_triples = 0usize;
    let mut nontrivial_cubic = 0usize;
    let mut valid_autos = 0usize;
    let mut involutory_autos = 0usize;

    for i1 in 0..m {
        for i2 in 0..m {
            if i2 == i1 {
                continue;
            }
            for i3 in (i2 + 1)..m {
                if i3 == i1 {
                    continue;
                }
                total_triples += 1;
                let g23 = alg.bracket_vecs(&gens[i2], &gens[i3]);
                let delta = alg.bracket_vecs(&g23, &gens[i1]);
                if !delta.is_zero() {
                    nontrivial_cubic += 1;
                }
                let mut imgs = gens.to_vec();
                { let __tmp_val = imgs[i1].xor(&delta); imgs[i1] = __tmp_val; }

                let mut gamma = Subspace512::empty(2 * alg.d);
                for k in 0..m {
                    gamma.insert(pack_pair(&gens[k], &imgs[k]));
                }
                loop {
                    let prev = gamma.dim();
                    let snapshot = gamma.rows.clone();
                    for a in 0..snapshot.len() {
                        let (ua, va) = unpack_pair(&snapshot[a]);
                        for b in (a + 1)..snapshot.len() {
                            let (ub, vb) = unpack_pair(&snapshot[b]);
                            let br_u = alg.bracket_vecs(&ua, &ub);
                            let br_v = alg.bracket_vecs(&va, &vb);
                            gamma.insert(pack_pair(&br_u, &br_v));
                        }
                    }
                    if gamma.dim() == prev || gamma.dim() > gen_dim {
                        break;
                    }
                }

                if gamma.dim() == gen_dim {
                    let mut img_sub = Subspace512::empty(alg.d);
                    for row in &gamma.rows {
                        let (_u, v) = unpack_pair(row);
                        img_sub.insert(v);
                    }
                    if img_sub.dim() == gen_dim {
                        valid_autos += 1;
                        let mut inv_ok = true;
                        for g in gens {
                            let rem1 = gamma.reduce_mod(pack_pair(g, &BitVec512::zero()));
                            let (zero1, tau_g) = unpack_pair(&rem1);
                            let rem2 = gamma.reduce_mod(pack_pair(&tau_g, &BitVec512::zero()));
                            let (zero2, tau2_g) = unpack_pair(&rem2);
                            if !zero1.is_zero() || !zero2.is_zero() || tau2_g != *g {
                                inv_ok = false;
                                break;
                            }
                        }
                        if inv_ok {
                            involutory_autos += 1;
                        }
                    }
                }
            }
        }
    }

    Ok(WildCheinPresentationProbe {
        num_generators: m,
        generated_subalgebra_dim: gen_dim,
        total_triples_tested: total_triples,
        nontrivial_cubic_triples: nontrivial_cubic,
        valid_automorphism_triples: valid_autos,
        involutory_automorphism_triples: involutory_autos,
        all_chein_triples_preserve_relations: involutory_autos == total_triples,
    })
}

// =========================================================================================
// SECTION 6: UNIFIED JSON EXPORT RECORD & HARDENED ATOMIC CHECKPOINT/RESUME BATCH RUNNER
// =========================================================================================

/// Unified per-candidate invariant export bundle ready for `char2_lie_db_v2_suite` JSONL ingestion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnnulmentMetabelianExportRecord {
    pub candidate_id: String,
    pub pr_cert: PetschickReunbrouckCertificate,
    pub wild_probe: Option<WildCheinPresentationProbe>,
}

fn escape_json_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7E => out.push(b as char),
            _ => {
                out.push_str(&format!("\\u{:04x}", b));
            }
        }
    }
    out
}

fn opt_rational_json(r: Option<RationalU64>) -> String {
    match r {
        Some(v) => format!("[{},{}]", v.num, v.den),
        None => "null".to_string(),
    }
}

fn opt_u64_json(v: Option<u64>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn opt_usize_json(v: Option<usize>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn slice_usize_json(xs: &[usize]) -> String {
    let mut s = String::from("[");
    for (idx, x) in xs.iter().enumerate() {
        if idx > 0 {
            s.push(',');
        }
        s.push_str(&x.to_string());
    }
    s.push(']');
    s
}

impl AnnulmentMetabelianExportRecord {
    /// Serializes the invariant record as a deterministic single-line 7-bit ASCII JSON object.
    pub fn to_json_line(&self) -> String {
        let c = &self.pr_cert;
        let probe_json = match &self.wild_probe {
            Some(wp) => format!(
                "{{\"num_generators\":{},\"generated_dim\":{},\"total_triples\":{},\
\"nontrivial_cubic_triples\":{},\"involutory_triples\":{},\"all_preserve_relations\":{}}}",
                wp.num_generators,
                wp.generated_subalgebra_dim,
                wp.total_triples_tested,
                wp.nontrivial_cubic_triples,
                wp.involutory_automorphism_triples,
                wp.all_chein_triples_preserve_relations
            ),
            None => "null".to_string(),
        };
        format!(
            "{{\"candidate_id\":\"{}\",\"dim\":{},\"is_abelian\":{},\
\"is_alternating\":{},\"is_jacobi_lie\":{},\"is_initially_gaunt\":{},\
\"is_soluble\":{},\"is_nilpotent\":{},\"nilpotency_class\":{},\
\"ucs_factor_ranks\":{},\"annihilator_weight\":{},\"derived_weight_w_i\":{},\
\"split_center_rank_z\":{},\"twice_derived_excision_level\":{},\
\"derived_excision_level_rat\":{},\"qpc_dim\":{},\
\"terminal_gaunt_matches_qpc\":{},\"cocentral_drop_signature\":{},\
\"num_excisions\":{},\"free_class2_generators_m\":{},\
\"omega_thm_a_rat\":{},\"omega_thm_b_subalg_rat\":{},\"omega_thm_c_rat\":{},\
\"omega_thm_d_rat\":{},\"omega_thm_3_7_rat\":{},\"omega_prop_3_4_rat\":{},\
\"omega_best_lower_bound_rat\":{},\"lazard_chi_2\":{},\
\"lazard_shift_2en\":{},\"glauberman_char2_eligible\":{},\
\"wild_chein_probe\":{}}}",
            escape_json_ascii(&self.candidate_id),
            c.dim,
            c.is_abelian,
            c.is_alternating,
            c.is_jacobi_lie,
            c.is_initially_gaunt,
            c.is_soluble,
            c.is_nilpotent,
            opt_usize_json(c.nilpotency_class),
            slice_usize_json(&c.ucs_factor_ranks),
            opt_u64_json(c.annihilator_weight),
            opt_u64_json(c.derived_weight_w_i),
            c.split_center_rank_z,
            opt_u64_json(c.twice_derived_excision_level),
            opt_rational_json(c.derived_excision_level),
            c.qpc_dim,
            c.terminal_gaunt_matches_qpc,
            slice_usize_json(&c.cocentral_drop_signature),
            c.excision_steps.len(),
            opt_usize_json(c.free_class2_generators_m),
            opt_rational_json(c.omega_thm_a),
            opt_rational_json(c.omega_thm_b_subalg),
            opt_rational_json(c.omega_thm_c_soluble_lie),
            opt_rational_json(c.omega_thm_d_free_class2),
            opt_rational_json(c.omega_thm_3_7),
            opt_rational_json(c.omega_prop_3_4_telescoped),
            opt_rational_json(c.omega_best_lower_bound),
            c.lazard_chi_2,
            c.lazard_shift_2en_unramified,
            c.glauberman_char2_eligible,
            probe_json
        )
    }
}

/// Candidate item fed into the Red-Team hardened batch runner.
#[derive(Clone, Debug)]
pub struct BatchCandidate {
    pub candidate_id: String,
    pub algebra: BitLie512,
    pub require_strict_alternating: bool,
    pub optional_chein_probe_gens: Option<Vec<BitVec512>>,
}

/// Persistent state stored atomically in `checkpoint_path`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchCheckpointState {
    pub next_index: usize,
    pub certified_count: usize,
    pub quarantined_count: usize,
}

/// POSIX-atomic `.tmp` write + `sync_all()` + `fs::rename()` persistence helper.
pub fn atomic_write_bytes(target_path: &Path, payload: &[u8]) -> Result<(), QuarantineError> {
    let mut tmp_os = target_path.as_os_str().to_os_string();
    tmp_os.push(".tmp");
    let tmp_path = PathBuf::from(tmp_os);

    {
        let mut tmp_file = OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(true)
            .open(&tmp_path)
            .map_err(|e| QuarantineError::IoFailure {
                context: "open_tmp_file".to_string(),
                message: e.to_string(),
            })?;
        tmp_file
            .write_all(payload)
            .map_err(|e| QuarantineError::IoFailure {
                context: "write_tmp_file".to_string(),
                message: e.to_string(),
            })?;
        tmp_file.flush().map_err(|e| QuarantineError::IoFailure {
            context: "flush_tmp_file".to_string(),
            message: e.to_string(),
        })?;
        tmp_file
            .sync_all()
            .map_err(|e| QuarantineError::IoFailure {
                context: "sync_tmp_file".to_string(),
                message: e.to_string(),
            })?;
    }

    fs::rename(&tmp_path, target_path).map_err(|e| QuarantineError::IoFailure {
        context: "atomic_rename_tmp_to_target".to_string(),
        message: e.to_string(),
    })?;

    if let Some(parent) = target_path.parent() {
        if !parent.as_os_str().is_empty() {
            if let Ok(dir_handle) = File::open(parent) {
                let _ = dir_handle.sync_all();
            }
        }
    }
    Ok(())
}

fn read_checkpoint_state(checkpoint_path: &Path) -> Result<BatchCheckpointState, QuarantineError> {
    if !checkpoint_path.exists() {
        return Ok(BatchCheckpointState {
            next_index: 0,
            certified_count: 0,
            quarantined_count: 0,
        });
    }
    let f = File::open(checkpoint_path).map_err(|e| QuarantineError::IoFailure {
        context: "open_checkpoint".to_string(),
        message: e.to_string(),
    })?;
    let reader = BufReader::new(f);
    let mut state = BatchCheckpointState {
        next_index: 0,
        certified_count: 0,
        quarantined_count: 0,
    };
    for line_res in reader.lines() {
        let line = line_res.map_err(|e| QuarantineError::IoFailure {
            context: "read_checkpoint_line".to_string(),
            message: e.to_string(),
        })?;
        for token in line.split_whitespace() {
            if let Some(v) = token.strip_prefix("NEXT=") {
                if let Ok(n) = v.parse::<usize>() {
                    state.next_index = n;
                }
            } else if let Some(v) = token.strip_prefix("CERTIFIED=") {
                if let Ok(n) = v.parse::<usize>() {
                    state.certified_count = n;
                }
            } else if let Some(v) = token.strip_prefix("QUARANTINED=") {
                if let Ok(n) = v.parse::<usize>() {
                    state.quarantined_count = n;
                }
            }
        }
    }
    Ok(state)
}

/// Red-Team hardened batch runner with exact iterator fast-forward across certified and
/// quarantined records, OS `sync_all()` flushes, and `.tmp` + `rename()` atomic checkpoints.
pub fn run_annulment_metabelian_batch(
    candidates: &[BatchCandidate],
    checkpoint_path: &Path,
    discoveries_jsonl_path: &Path,
    quarantine_jsonl_path: &Path,
) -> Result<BatchCheckpointState, QuarantineError> {
    let mut state = read_checkpoint_state(checkpoint_path)?;
    if state.next_index >= candidates.len() {
        return Ok(state);
    }

    let mut disc_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(discoveries_jsonl_path)
        .map_err(|e| QuarantineError::IoFailure {
            context: "open_discoveries_jsonl".to_string(),
            message: e.to_string(),
        })?;

    let mut quar_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(quarantine_jsonl_path)
        .map_err(|e| QuarantineError::IoFailure {
            context: "open_quarantine_jsonl".to_string(),
            message: e.to_string(),
        })?;

    for (idx, item) in candidates.iter().enumerate().skip(state.next_index) {
        let eval_res: Result<AnnulmentMetabelianExportRecord, QuarantineError> = (|| {
            if item.require_strict_alternating {
                item.algebra.validate_alternating()?;
            }
            let pr_cert = item.algebra.analyze_petschick_reunbrouck()?;
            let wild_probe = match &item.optional_chein_probe_gens {
                Some(gens) => Some(probe_wild_chein_invariance(&item.algebra, gens)?),
                None => None,
            };
            Ok(AnnulmentMetabelianExportRecord {
                candidate_id: item.candidate_id.clone(),
                pr_cert,
                wild_probe,
            })
        })();

        match eval_res {
            Ok(rec) => {
                let mut line = rec.to_json_line();
                line.push('\n');
                disc_file
                    .write_all(line.as_bytes())
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "write_discovery_line".to_string(),
                        message: e.to_string(),
                    })?;
                disc_file.flush().map_err(|e| QuarantineError::IoFailure {
                    context: "flush_discovery_line".to_string(),
                    message: e.to_string(),
                })?;
                disc_file
                    .sync_all()
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "sync_discovery_line".to_string(),
                        message: e.to_string(),
                    })?;
                state.certified_count += 1;
            }
            Err(q_err) => {
                let trap_line = format!(
                    "{{\"index\":{},\"candidate_id\":\"{}\",\"quarantine_error\":\"{}\"}}\n",
                    idx,
                    escape_json_ascii(&item.candidate_id),
                    escape_json_ascii(&q_err.to_string())
                );
                quar_file
                    .write_all(trap_line.as_bytes())
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "write_quarantine_line".to_string(),
                        message: e.to_string(),
                    })?;
                quar_file.flush().map_err(|e| QuarantineError::IoFailure {
                    context: "flush_quarantine_line".to_string(),
                    message: e.to_string(),
                })?;
                quar_file
                    .sync_all()
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "sync_quarantine_line".to_string(),
                        message: e.to_string(),
                    })?;
                state.quarantined_count += 1;
            }
        }

        state.next_index = idx + 1;
        let ckpt_payload = format!(
            "NEXT={} CERTIFIED={} QUARANTINED={}\n",
            state.next_index, state.certified_count, state.quarantined_count
        );
        atomic_write_bytes(checkpoint_path, ckpt_payload.as_bytes())?;
    }

    Ok(state)
}

// =========================================================================================
// SECTION 7: CANONICAL TEST ALGEBRA CONSTRUCTORS & COMPREHENSIVE UNIT TEST SUITE
// =========================================================================================

/// Constructs Petschick-Reunbrouck Example 3.9 (`d = 6` class-3 alternating algebra:
/// `[a_1, a_2] = [a_3, a_4] = x`, `[a_1, x] = y`, basis `0:a_1, 1:a_2, 2:a_3, 3:a_4, 4:x, 5:y`).
pub fn build_example_3_9_algebra() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(6, &[(0, 1, 4), (2, 3, 4), (0, 4, 5)])
}

/// Constructs the 3D Heisenberg Lie algebra `h(GF(2))` (`[x, y] = z`, basis `0:x, 1:y, 2:z`).
pub fn build_heisenberg_gf2() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(3, &[(0, 1, 2)])
}

/// Constructs the free class-2 nilpotent Lie algebra `F_{2, m}` over `GF(2)` (`d = m + binom(m, 2)`).
pub fn build_free_class2_lie(m: usize) -> Result<BitLie512, QuarantineError> {
    let binom_m2 = (m * m.saturating_sub(1)) / 2;
    let d = m + binom_m2;
    let mut triples = Vec::with_capacity(binom_m2);
    let mut z_idx = m;
    for i in 0..m {
        for j in (i + 1)..m {
            triples.push((i, j, z_idx));
            z_idx += 1;
        }
    }
    BitLie512::from_alternating_triples(d, &triples)
}

/// Constructs the 3D centerless solvable Lie algebra `Jordan_Borel3_F2` over `GF(2)`:
/// basis `0:h, 1:e_1, 2:e_2` with `[h, e_1] = e_1`, `[h, e_2] = e_1 + e_2`, `[e_1, e_2] = 0`.
pub fn build_jordan_borel3_f2() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(3, &[(0, 1, 1), (0, 2, 1), (0, 2, 2)])
}

/// Constructs the 3D simple Zassenhaus/Kaplansky Lie algebra `W(1; 2)'` over `GF(2)`:
/// divided-power basis `0:u_0, 1:u_1, 2:u_2` with `[u_0, u_1] = u_0`, `[u_0, u_2] = u_1`,
/// `[u_1, u_2] = u_2`.
pub fn build_simple_w1_2_derived() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(3, &[(0, 1, 0), (0, 2, 1), (1, 2, 2)])
}

/// Direct sum `A (+) B` of two `BitLie512` algebras (`d_A + d_B <= 512`).
pub fn direct_sum_algebras(a: &BitLie512, b: &BitLie512) -> Result<BitLie512, QuarantineError> {
    let total_d = a.d + b.d;
    let mut out = BitLie512::new_abelian(total_d)?;
    for i in 0..a.d {
        for j in 0..a.d {
            out.comm[i * total_d + j] = a.comm[i * a.d + j];
        }
    }
    for i in 0..b.d {
        for j in 0..b.d {
            let src = b.comm[i * b.d + j];
            let mut shifted = BitVec512::zero();
            for bit in 0..b.d {
                if src.get_bit(bit) == 1 {
                    shifted.set_bit(a.d + bit);
                }
            }
            out.comm[(a.d + i) * total_d + (a.d + j)] = shifted;
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_petschick_reunbrouck_example_3_9_and_gl6_basis_invariance() {
        let ex = build_example_3_9_algebra().expect("valid Example 3.9");
        let cert = ex.analyze_petschick_reunbrouck().expect("PR analysis");

        assert!(cert.is_alternating);
        assert!(!cert.is_jacobi_lie);
        assert!(cert.is_nilpotent);
        assert_eq!(cert.nilpotency_class, Some(3));
        assert_eq!(cert.ucs_factor_ranks, vec![1, 1, 4]);
        assert_eq!(cert.annihilator_weight, Some(9));
        assert_eq!(cert.derived_weight_w_i, Some(1));
        assert_eq!(cert.split_center_rank_z, 0);
        assert_eq!(cert.twice_derived_excision_level, Some(8));
        assert_eq!(
            cert.derived_excision_level,
            Some(RationalU64::from_nonzero_den(4, 1))
        );

        assert_eq!(
            cert.omega_thm_a,
            Some(RationalU64::from_nonzero_den(1, 10))
        );
        assert_eq!(
            cert.omega_thm_3_7,
            Some(RationalU64::from_nonzero_den(1, 2))
        );
        assert_eq!(
            cert.omega_prop_3_4_telescoped,
            Some(RationalU64::from_nonzero_den(2, 3))
        );
        assert_eq!(cert.omega_thm_c_soluble_lie, None);
        assert_eq!(
            cert.omega_best_lower_bound,
            Some(RationalU64::from_nonzero_den(2, 3))
        );
        assert_eq!(cert.qpc_dim, 0);
        assert!(cert.terminal_gaunt_matches_qpc);
        assert_eq!(cert.cocentral_drop_signature, vec![5, 2, 0]);

        let mut basis = (0..6).map(BitVec512::basis).collect::<Vec<_>>();
        { let __tmp_val = basis[0].xor(&basis[4]).xor(&basis[5]); basis[0] = __tmp_val; }
        { let __tmp_val = basis[1].xor(&basis[3]).xor(&basis[4]); basis[1] = __tmp_val; }
        { let __tmp_val = basis[2].xor(&basis[0]); basis[2] = __tmp_val; }
        { let __tmp_val = basis[4].xor(&basis[5]); basis[4] = __tmp_val; }
        let scrambled = ex.change_basis(&basis).expect("invertible GL(6, GF(2))");
        let sc_cert = scrambled
            .analyze_petschick_reunbrouck()
            .expect("scrambled PR analysis");

        assert_eq!(sc_cert.ucs_factor_ranks, cert.ucs_factor_ranks);
        assert_eq!(sc_cert.annihilator_weight, cert.annihilator_weight);
        assert_eq!(sc_cert.derived_excision_level, cert.derived_excision_level);
        assert_eq!(sc_cert.omega_best_lower_bound, cert.omega_best_lower_bound);
        assert_eq!(
            sc_cert.cocentral_drop_signature,
            cert.cocentral_drop_signature
        );
        assert_eq!(sc_cert.qpc_dim, 0);
    }

    #[test]
    fn test_heisenberg_free_class2_glauberman_and_conductor_sieves() {
        let heis = build_heisenberg_gf2().expect("valid Heisenberg");
        let h_cert = heis.analyze_petschick_reunbrouck().expect("Heisenberg PR");
        assert!(h_cert.is_jacobi_lie);
        assert_eq!(h_cert.nilpotency_class, Some(2));
        assert_eq!(h_cert.ucs_factor_ranks, vec![1, 2]);
        assert_eq!(h_cert.annihilator_weight, Some(2));
        assert_eq!(
            h_cert.omega_thm_a,
            Some(RationalU64::from_nonzero_den(1, 3))
        );
        assert_eq!(h_cert.omega_thm_b_subalg, None);
        assert_eq!(h_cert.omega_thm_c_soluble_lie, Some(RationalU64::one()));
        assert_eq!(h_cert.omega_thm_3_7, Some(RationalU64::one()));
        assert_eq!(h_cert.omega_best_lower_bound, Some(RationalU64::one()));
        assert_eq!(h_cert.cocentral_drop_signature, vec![2, 0]);
        assert_eq!(h_cert.lazard_chi_2, 2);
        assert_eq!(h_cert.lazard_shift_2en_unramified, 6);
        assert!(h_cert.glauberman_char2_eligible);

        let sub_x = Subspace512::from_spanning(3, &[BitVec512::basis(0)]);
        let g_cert = heis
            .glauberman_truncated_exp_orbit_log2(&sub_x)
            .expect("c=2 Glauberman valid");
        assert_eq!(g_cert.normalizer_dim, 2);
        assert_eq!(g_cert.orbit_index_log2, 1);
        assert!(g_cert.coset_involutions_verified);

        let filiform_c3 =
            BitLie512::from_alternating_triples(4, &[(0, 1, 2), (0, 2, 3)]).expect("filiform");
        assert!(filiform_c3.is_jacobi_lie());
        let sub_e1 = Subspace512::from_spanning(4, &[BitVec512::basis(1)]);
        assert_eq!(
            filiform_c3.glauberman_truncated_exp_orbit_log2(&sub_e1),
            Err(QuarantineError::GlaubermanClassExceedsChar2Boundary { class_c: Some(3) })
        );
        let ideal_i = Subspace512::from_spanning(
            4,
            &[BitVec512::basis(1), BitVec512::basis(2), BitVec512::basis(3)],
        );
        let sub_t = Subspace512::from_spanning(4, &[BitVec512::basis(3)]);
        let shear = filiform_c3
            .conductor_shear_orbit_log2(&ideal_i, &sub_t, 1)
            .expect("division-free conductor shear");
        assert_eq!(shear.general_orbit_log2, 1);
        assert_eq!(shear.alternating_rank1_orbit_log2, Some(2));
        assert_eq!(shear.effective_orbit_log2, 2);

        let f23 = build_free_class2_lie(3).expect("F_{2,3}");
        let f23_cert = f23.analyze_petschick_reunbrouck().expect("F_{2,3} PR");
        assert_eq!(f23_cert.free_class2_generators_m, Some(3));
        assert_eq!(
            f23_cert.omega_thm_b_subalg,
            Some(RationalU64::from_nonzero_den(3, 2))
        );
        assert_eq!(
            f23_cert.omega_thm_d_free_class2,
            Some(RationalU64::from_nonzero_den(2, 1))
        );
        assert_eq!(
            f23_cert.omega_best_lower_bound,
            Some(RationalU64::from_nonzero_den(2, 1))
        );
    }

    #[test]
    fn test_jordan_borel3_vs_simple_w1_2_qpc_extraction() {
        let borel = build_jordan_borel3_f2().expect("Jordan_Borel3_F2");
        let b_cert = borel.analyze_petschick_reunbrouck().expect("Borel PR");
        assert!(b_cert.is_jacobi_lie);
        assert!(!b_cert.is_nilpotent);
        assert!(b_cert.is_soluble);
        assert_eq!(borel.center_subspace().dim(), 0);
        assert_eq!(b_cert.qpc_dim, 0);
        assert_eq!(b_cert.cocentral_drop_signature, vec![3, 0]);
        assert_eq!(b_cert.omega_thm_c_soluble_lie, Some(RationalU64::one()));

        let w12 = build_simple_w1_2_derived().expect("W(1;2)'");
        let w_cert = w12.analyze_petschick_reunbrouck().expect("W(1;2)' PR");
        assert!(w_cert.is_jacobi_lie);
        assert!(w_cert.is_initially_gaunt);
        assert!(!w_cert.is_soluble);
        assert_eq!(w_cert.qpc_dim, 3);
        assert_eq!(w_cert.cocentral_drop_signature, vec![3]);

        let combo = direct_sum_algebras(&borel, &w12).expect("combo");
        let mut mix_basis = (0..6).map(BitVec512::basis).collect::<Vec<_>>();
        { let __tmp_val = mix_basis[0].xor(&mix_basis[3]).xor(&mix_basis[5]); mix_basis[0] = __tmp_val; }
        { let __tmp_val = mix_basis[3].xor(&mix_basis[1]); mix_basis[3] = __tmp_val; }
        { let __tmp_val = mix_basis[2].xor(&mix_basis[4]); mix_basis[2] = __tmp_val; }
        let mixed = combo.change_basis(&mix_basis).expect("GL(6, GF(2)) mix");
        let m_cert = mixed.analyze_petschick_reunbrouck().expect("mixed PR");
        assert_eq!(m_cert.qpc_dim, 3);
        assert!(m_cert.terminal_gaunt_matches_qpc);
        assert_eq!(m_cert.cocentral_drop_signature, vec![6, 3]);
    }

    #[test]
    fn test_umirbaev_metabelian_involutions_and_orbit_bfs() {
        assert_eq!(MetabelianLiePoly::enumerate_basis_degree(4, 2).len(), 6);
        assert_eq!(MetabelianLiePoly::enumerate_basis_degree(4, 3).len(), 20);
        assert_eq!(MetabelianLiePoly::enumerate_basis_degree(4, 4).len(), 45);

        let n = 4usize;
        let eps = UmirbaevMove::TameQuadraticEpsilon
            .generator_images(n)
            .expect("epsilon");
        let tau = UmirbaevMove::WildCheinTau
            .generator_images(n)
            .expect("tau");
        let t12 = UmirbaevMove::Transvection12
            .generator_images(n)
            .expect("t12");
        let cyc = UmirbaevMove::CyclicShift
            .generator_images(n)
            .expect("cyc");

        for i in 1..=4u8 {
            let xi = MetabelianLiePoly::generator(i);
            assert_eq!(
                t12[(i - 1) as usize]
                    .apply_endomorphism(&t12, None)
                    .expect("t12^2"),
                xi
            );
            assert_eq!(
                eps[(i - 1) as usize]
                    .apply_endomorphism(&eps, None)
                    .expect("eps^2"),
                xi
            );
            assert_eq!(
                tau[(i - 1) as usize]
                    .apply_endomorphism(&tau, None)
                    .expect("tau^2"),
                xi
            );
            let mut c_iter = xi.clone();
            for _ in 0..4 {
                c_iter = c_iter.apply_endomorphism(&cyc, None).expect("cyc^k");
            }
            assert_eq!(c_iter, xi);
        }

        let r0 = vec![MetabelianLiePoly::generator(1).add(
            &MetabelianLiePoly::generator(3).bracket(&MetabelianLiePoly::generator(4)),
        )];
        let r_twisted = vec![r0[0].apply_endomorphism(&tau, Some(3)).expect("twist")];
        let can_orig =
            canonicalize_metabelian_orbit_bfs(4, 3, &r0, true, 3, 256).expect("BFS orig");
        let can_tw =
            canonicalize_metabelian_orbit_bfs(4, 3, &r_twisted, true, 3, 256).expect("BFS tw");
        assert_eq!(
            can_orig.canonical_relator_basis,
            can_tw.canonical_relator_basis
        );
    }

    #[test]
    fn test_umirbaev_fox_jacobian_wildness_and_chein_probe() {
        let n = 4usize;
        let y1 = AssocPolyF2::generator(1);
        let y2 = AssocPolyF2::generator(2);
        let y3 = AssocPolyF2::generator(3);
        let y4 = AssocPolyF2::generator(4);
        let c23 = y2.comm(&y3);

        let sigma = vec![
            y1.add(&c23.mul(&y1)),
            y2.clone(),
            y3.clone(),
            y4.clone(),
        ];
        let cert_sigma = certify_fox_jacobian_wildness(n, &sigma).expect("sigma Fox");
        assert_eq!(cert_sigma.koszul_row_shears_applied, 0);
        assert!(cert_sigma.reduced_matrix_in_commutator_ideal);
        assert_eq!(cert_sigma.active_deg2_commutator_pairs, vec![(2, 3)]);
        assert!(cert_sigma.is_wild_certified);

        let tau = vec![
            y1.add(&c23.comm(&y1)),
            y2.clone(),
            y3.clone(),
            y4.clone(),
        ];
        let cert_tau = certify_fox_jacobian_wildness(n, &tau).expect("tau Fox");
        assert_eq!(cert_tau.koszul_row_shears_applied, 1);
        assert!(cert_tau.reduced_matrix_in_commutator_ideal);
        assert_eq!(cert_tau.active_deg2_commutator_pairs, vec![(2, 3)]);
        assert!(cert_tau.is_wild_certified);

        let eps = vec![y1.add(&c23), y2.clone(), y3.clone(), y4.clone()];
        let cert_eps = certify_fox_jacobian_wildness(n, &eps).expect("epsilon Fox");
        assert_eq!(cert_eps.koszul_row_shears_applied, 1);
        assert!(cert_eps.trace_deg2_projection.is_zero());
        assert!(!cert_eps.is_wild_certified);

        // 14D free class-3 metabelian Lie algebra `M_{3, 3}`:
        let mut m33_basis = Vec::new();
        for deg in 1..=3 {
            m33_basis.extend(MetabelianLiePoly::enumerate_basis_degree(3, deg));
        }
        assert_eq!(m33_basis.len(), 14);
        let mut idx_map = BTreeMap::new();
        for (i, mon) in m33_basis.iter().enumerate() {
            idx_map.insert(mon.clone(), i);
        }
        let mut m33 = BitLie512::new_abelian(14).expect("14D");
        for i in 0..14 {
            for j in (i + 1)..14 {
                let pi = MetabelianLiePoly {
                    terms: vec![m33_basis[i].clone()],
                };
                let pj = MetabelianLiePoly {
                    terms: vec![m33_basis[j].clone()],
                };
                let br = pi.bracket(&pj).truncate_degree(3);
                let mut bv = BitVec512::zero();
                for t in &br.terms {
                    bv.set_bit(idx_map[t]);
                }
                m33.comm[i * 14 + j] = bv;
                m33.comm[j * 14 + i] = bv;
            }
        }
        let gens_m33 = vec![
            BitVec512::basis(0),
            BitVec512::basis(1),
            BitVec512::basis(2),
        ];
        let probe_ok = probe_wild_chein_invariance(&m33, &gens_m33).expect("M_{3,3} probe");
        assert_eq!(probe_ok.generated_subalgebra_dim, 14);
        assert_eq!(probe_ok.nontrivial_cubic_triples, 3);
        assert!(probe_ok.all_chein_triples_preserve_relations);

        // Jacobi-closed 8D class-4 metabelian quotient `Q_8` (`0:g1, 1:g2, 2:g3, 3:u=[g2,g3],
        // 4:v=[g1,g3], 5:w=[u,g1]=[v,g2], 6:w2=[u,g2], 7:z=[w,g2]=[w2,g1]`, with `[g1,g2]=0`):
        // Wild Chein `tau: g1 -> g1 + w` sends `[g1, g2] = 0` to `[g1 + w, g2] = z != 0`!
        let q8 = BitLie512::from_alternating_triples(
            8,
            &[
                (1, 2, 3),
                (0, 2, 4),
                (3, 0, 5),
                (4, 1, 5),
                (3, 1, 6),
                (5, 1, 7),
                (6, 0, 7),
            ],
        )
        .expect("Q_8");
        assert!(q8.is_jacobi_lie());
        let probe_q8 = probe_wild_chein_invariance(&q8, &gens_m33).expect("Q_8 probe");
        assert!(!probe_q8.all_chein_triples_preserve_relations);
    }

    #[test]
    fn test_atomic_persistence_and_checkpoint_resume_quarantine() {
        let dir = std::env::temp_dir().join("char2_future_annulment_sieve_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");

        let ckpt = dir.join("batch.ckpt");
        let disc = dir.join("discoveries.jsonl");
        let quar = dir.join("quarantine.jsonl");

        let mut bad = build_heisenberg_gf2().expect("heis");
        bad.comm[0] = BitVec512::basis(0);

        let batch_part1 = vec![
            BatchCandidate {
                candidate_id: "heisenberg_gf2".to_string(),
                algebra: build_heisenberg_gf2().expect("heis"),
                require_strict_alternating: true,
                optional_chein_probe_gens: None,
            },
            BatchCandidate {
                candidate_id: "corrupt_self_loop".to_string(),
                algebra: bad,
                require_strict_alternating: true,
                optional_chein_probe_gens: None,
            },
        ];
        let s1 = run_annulment_metabelian_batch(&batch_part1, &ckpt, &disc, &quar).expect("part1");
        assert_eq!(
            s1,
            BatchCheckpointState {
                next_index: 2,
                certified_count: 1,
                quarantined_count: 1
            }
        );

        let mut batch_part2 = batch_part1;
        batch_part2.push(BatchCandidate {
            candidate_id: "w1_2_derived".to_string(),
            algebra: build_simple_w1_2_derived().expect("W(1;2)'"),
            require_strict_alternating: true,
            optional_chein_probe_gens: None,
        });
        let s2 = run_annulment_metabelian_batch(&batch_part2, &ckpt, &disc, &quar).expect("part2");
        assert_eq!(
            s2,
            BatchCheckpointState {
                next_index: 3,
                certified_count: 2,
                quarantined_count: 1
            }
        );
        let _ = fs::remove_dir_all(&dir);

        // Verify BitVec2048 bridge, Lemma 4.1 p=2 constant, Lie-to-metabelian relator extraction,
        // and MetabelianLiePoly -> AssocPolyF2 embedding:
        let bv = BitVec512::basis(511);
        let wide = bv.to_bitvec2048();
        assert_eq!(BitVec512::from_bitvec2048(&wide), Ok(bv));
        assert_eq!(BitLie512::lemma_4_1_lazard_constant_p2(1, 6, 2), 13); // 2*1*6 + 0 + 1 = 13

        let heis = build_heisenberg_gf2().expect("heis");
        let h_gens = vec![
            BitVec512::basis(0),
            BitVec512::basis(1),
            BitVec512::basis(2),
            BitVec512::zero(),
        ];
        let h_rels = extract_metabelian_relators_from_lie(&heis, &h_gens, 2).expect("rels");
        assert!(!h_rels.is_empty());

        let tau_lie = UmirbaevMove::WildCheinTau
            .generator_images(4)
            .expect("tau4");
        let assoc_imgs: Vec<AssocPolyF2> = tau_lie
            .iter()
            .map(AssocPolyF2::from_metabelian_lie)
            .collect();
        let fox_from_lie = certify_fox_jacobian_wildness(4, &assoc_imgs).expect("fox_from_lie");
        assert!(fox_from_lie.is_wild_certified);
    }
}

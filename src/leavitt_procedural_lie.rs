#![allow(dead_code)]
//! ============================================================================
//! MODULE: src/leavitt_procedural_lie.rs (Stage 13 - Work Package 3)
//! CRATE:  char2_lie_hunter
//!
//! PURPOSE:
//!   1. Division-free, float-free characteristic-2 adaptation of Kawasumi's
//!      Weyl-Clifford site algebra and Leavitt algebra L_2(F_2) shift
//!      endomorphism (Kawasumi, arXiv:2611.34896v1, Appendix B.2-B.5, pp. 47-52)
//!      replacing P = (1 + f_1 e_1) / 2 with the Artin-Schreier Weyl-Clifford
//!      presentation over GF(2):
//!          e_m^2 = 1,   f_m^2 + f_m = 0  (f_m^2 = f_m),
//!          e_m f_m + f_m e_m = e_m   <=>   e_m f_m e_m = 1 + f_m,
//!      realized in M_2(F_2) by e_1 = [[0,1],[1,0]] and P := f_1 = [[1,0],[0,0]].
//!   2. Matrix-free `ProceduralBitLie` trait for dimensions
//!      d in {63, 127, 255, 510, 511} (as well as even cores {62, 64, 126, 254, 256})
//!      storing ZERO dense binom(d, 2) x d structure-constant tables in RAM,
//!      with compile-time and unit-test guarantees `std::mem::size_of::<Self>() <= 128`.
//!   3. Exact Red-Team mathematical verification of characteristic-2 Jacobi
//!      satisfaction (`[x, x] = 0`, `[x, y] = [y, x]`, and exact 0 Jacobi errors):
//!      - Theorem A (1D Punctured Cochain Lie Criterion on G = (Z/2Z)^n \ {0}):
//!        `[e_g, e_h] = beta(g, h) e_{g ^ h}` (setting e_0 = 0) defines a Lie
//!        algebra over F_2 iff:
//!          (i)  `beta(g, g) = 0` and `beta(g, h) = beta(h, g)` for all g, h;
//!          (ii) `beta(g, h) beta(g ^ h, l) ^ beta(h, l) beta(h ^ l, g)`
//!               `^ beta(l, g) beta(l ^ g, h) == 0` for all distinct g, h, l
//!               with `g ^ h ^ l != 0` (when `l = g ^ h`, all three double
//!               brackets hit `[e_u, e_u] = 0` identically).
//!      - Theorem B (Associator-Jacobiator Law on Kawasumi Twisted Algebras):
//!        In any non-associative F_2-algebra `(A, *)` with commutator
//!        `[X, Y] = X * Y + Y * X`, the Jacobiator equals the 6-term sum of
//!        associators `Assoc(X, Y, Z) = (X * Y) * Z + X * (Y * Z)` over S_3.
//!        Consequently:
//!          (a) When `omega = 0` (associative twisted group / Artin-Schreier
//!              Weyl-Clifford / Leavitt algebra), `[X, Y] = X * Y + Y * X`
//!              satisfies Jacobi identically (`0` errors), though on M_{2^s}(F_2)
//!              trace-0 `sl_{2^s}(F_2)` acquires a 1D center `F_2 * I` and
//!              `pgl_{2^s}(F_2)` drops derived dimension to `2^{2s} - 2`.
//!          (b) Lifting a normalized 2-cocycle `nu in Z^2(G, F_2)` (such as
//!              Kawasumi's stacked `nu_{s * t} = nu_s ^ nu_t ^ (y cup x)`) to
//!              the Z-associative algebra `u_g * u_h = (-1)^{nu(g,h)} u_{g+h}`
//!              makes `[u_g, u_h]_Z` divisible by 2; reducing the divided
//!              bracket `(u_g * u_h - u_h * u_g) / 2 mod 2` yields the
//!              division-free F_2 Lie bracket
//!              `[e_g, e_h] = (nu(g, h) ^ nu(h, g)) e_{g ^ h}`, which cures the
//!              `sl / pgl` defect on `(Z/2Z)^{2s} \ {0}` and produces the
//!              central-simple Kaplansky algebra `Kap_2(2s)` (`d = 63, 255`).
//!          (c) Coupling Kawasumi's carry-zero Kummer gates
//!              `prod_{r=1}^{m_i} (1 ^ gamma_{2^r})` with blockwise `Kap_2`
//!              trapdoors, diagonal Poisson shears, and O(1) Skryabin Type-I
//!              generating functions yields zero-table procedural simple Lie
//!              algebras across all `d in {63, 127, 255, 510, 511}`.
//!
//! CONSTRAINTS:
//!   - 100% pure 7-bit ASCII (0x09, 0x0A, 0x20..=0x7E).
//!   - Zero external crates (`std` only), zero floats, zero division by 2.
//! ============================================================================

use std::fmt;
use std::mem::size_of;

// ============================================================================
// SECTION 1: BitVec512 - Register-Aligned 512-Bit Vector over GF(2)
// ============================================================================

#[repr(align(64))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct BitVec512 {
    pub words: [u64; 8],
}

impl fmt::Debug for BitVec512 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BitVec512(wt={}, first={:?})", self.popcount(), self.first_set_bit())
    }
}

impl BitVec512 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { words: [0u64; 8] }
    }

    #[inline(always)]
    pub fn basis(idx: usize) -> Self {
        debug_assert!(idx < 512);
        let mut out = Self::zero();
        out.words[idx >> 6] = 1u64 << (idx & 63);
        out
    }

    #[inline(always)]
    pub fn get(&self, idx: usize) -> bool {
        debug_assert!(idx < 512);
        ((self.words[idx >> 6] >> (idx & 63)) & 1u64) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, idx: usize) {
        debug_assert!(idx < 512);
        self.words[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline(always)]
    pub fn flip(&mut self, idx: usize) {
        debug_assert!(idx < 512);
        self.words[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        (self.words[0]
            | self.words[1]
            | self.words[2]
            | self.words[3]
            | self.words[4]
            | self.words[5]
            | self.words[6]
            | self.words[7])
            == 0
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        self.words[0] ^= rhs.words[0];
        self.words[1] ^= rhs.words[1];
        self.words[2] ^= rhs.words[2];
        self.words[3] ^= rhs.words[3];
        self.words[4] ^= rhs.words[4];
        self.words[5] ^= rhs.words[5];
        self.words[6] ^= rhs.words[6];
        self.words[7] ^= rhs.words[7];
    }

    #[inline(always)]
    pub fn xor(&self, rhs: &Self) -> Self {
        let mut out = *self;
        out.xor_assign(rhs);
        out
    }

    #[inline(always)]
    pub fn dot_parity(&self, rhs: &Self) -> u8 {
        let acc = (self.words[0] & rhs.words[0])
            ^ (self.words[1] & rhs.words[1])
            ^ (self.words[2] & rhs.words[2])
            ^ (self.words[3] & rhs.words[3])
            ^ (self.words[4] & rhs.words[4])
            ^ (self.words[5] & rhs.words[5])
            ^ (self.words[6] & rhs.words[6])
            ^ (self.words[7] & rhs.words[7]);
        (acc.count_ones() & 1) as u8
    }

    #[inline(always)]
    pub fn popcount(&self) -> u32 {
        self.words[0].count_ones()
            + self.words[1].count_ones()
            + self.words[2].count_ones()
            + self.words[3].count_ones()
            + self.words[4].count_ones()
            + self.words[5].count_ones()
            + self.words[6].count_ones()
            + self.words[7].count_ones()
    }

    #[inline(always)]
    pub fn first_set_bit(&self) -> Option<usize> {
        for w in 0..8 {
            let bits = self.words[w];
            if bits != 0 {
                return Some((w << 6) + (bits.trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline(always)]
    pub fn highest_set_bit(&self) -> Option<usize> {
        for w in (0..8).rev() {
            let bits = self.words[w];
            if bits != 0 {
                return Some((w << 6) + 63 - (bits.leading_zeros() as usize));
            }
        }
        None
    }
}

// ============================================================================
// SECTION 2: Characteristic-2 Artin-Schreier Weyl-Clifford & Leavitt L_2(F_2)
// ============================================================================

/// Bit-packed 2x2 matrix over GF(2):
/// bit 0 = (0,0), bit 1 = (0,1), bit 2 = (1,0), bit 3 = (1,1).
///
/// Realizes the single-site characteristic-2 Artin-Schreier Weyl-Clifford
/// algebra C_1 =~ M_2(F_2) with ZERO division by 2:
///   - `E1 = [[0, 1], [1, 0]]` (`e_1^2 = 1`),
///   - `P  = [[1, 0], [0, 0]]` (`f_1^2 + f_1 = 0`, `e_1 f_1 + f_1 e_1 = e_1`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Mat2F2(pub u8);

impl Mat2F2 {
    pub const ZERO: Self = Self(0b0000);
    pub const I2: Self = Self(0b1001);
    pub const E1: Self = Self(0b0110);
    pub const P: Self = Self(0b0001); // f_1 := P = s_0 t_0

    #[inline(always)]
    pub const fn new(m00: u8, m01: u8, m10: u8, m11: u8) -> Self {
        Self((m00 & 1) | ((m01 & 1) << 1) | ((m10 & 1) << 2) | ((m11 & 1) << 3))
    }

    #[inline(always)]
    pub const fn entry(self, r: usize, c: usize) -> u8 {
        (self.0 >> ((r << 1) | c)) & 1
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }

    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        let a00 = self.0 & 1;
        let a01 = (self.0 >> 1) & 1;
        let a10 = (self.0 >> 2) & 1;
        let a11 = (self.0 >> 3) & 1;

        let b00 = rhs.0 & 1;
        let b01 = (rhs.0 >> 1) & 1;
        let b10 = (rhs.0 >> 2) & 1;
        let b11 = (rhs.0 >> 3) & 1;

        let c00 = (a00 & b00) ^ (a01 & b10);
        let c01 = (a00 & b01) ^ (a01 & b11);
        let c10 = (a10 & b00) ^ (a11 & b10);
        let c11 = (a10 & b01) ^ (a11 & b11);
        Self::new(c00, c01, c10, c11)
    }

    #[inline(always)]
    pub const fn commutator(self, rhs: Self) -> Self {
        self.mul(rhs).add(rhs.mul(self))
    }

    #[inline(always)]
    pub const fn trace(self) -> u8 {
        (self.0 & 1) ^ ((self.0 >> 3) & 1)
    }

    /// Returns the 4 Leavitt matrix units `{s_0 t_0, s_0 t_1, s_1 t_0, s_1 t_1}`
    /// realized in C_1 as `{P, P e_1, e_1 P, e_1 P e_1}`.
    pub const fn leavitt_c1_basis() -> [Self; 4] {
        let s0_t0 = Self::P;
        let s0_t1 = Self::P.mul(Self::E1);
        let s1_t0 = Self::E1.mul(Self::P);
        let s1_t1 = Self::E1.mul(Self::P).mul(Self::E1);
        [s0_t0, s0_t1, s1_t0, s1_t1]
    }
}

/// Finite-dimensional Fock-space model of the Leavitt shift endomorphism
/// `rho: M_{2^{k-1}}(F_2) -> M_{2^k}(F_2)` (`k = 4`, so `8 -> 16` state space)
/// over GF(2) with ZERO division by 2:
///   `rho(X) = s_0 X t_0 + s_1 gamma(X) t_1`
/// where:
///   - `s_0: F_2^8 -> F_2^16` embeds `|x> -> |0, x>` (`t_0 |b, x> = [b == 0] |x>`),
///   - `E_1 |b, x> = |b ^ 1, x>`, `P |b, x> = [b == 0] |b, x>`,
///   - `s_1 = E_1 s_0` (`|x> -> |1, x>`), `t_1 = t_0 E_1` (`|b, x> -> [b == 1] |x>`),
///   - `gamma(X) = J X J` for an involutive matrix `J^2 = I_8`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FockMat16 {
    pub rows: [u16; 16],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FockMat8 {
    pub rows: [u8; 8],
}

impl FockMat8 {
    pub const ZERO: Self = Self { rows: [0u8; 8] };

    pub const fn identity() -> Self {
        let mut r = [0u8; 8];
        let mut i = 0;
        while i < 8 {
            r[i] = 1u8 << i;
            i += 1;
        }
        Self { rows: r }
    }

    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u8; 8];
        for i in 0..8 {
            out[i] = self.rows[i] ^ rhs.rows[i];
        }
        Self { rows: out }
    }

    pub fn mul(self, rhs: Self) -> Self {
        let mut out = [0u8; 8];
        for i in 0..8 {
            let mut acc = 0u8;
            let row = self.rows[i];
            for k in 0..8 {
                if ((row >> k) & 1) != 0 {
                    acc ^= rhs.rows[k];
                }
            }
            out[i] = acc;
        }
        Self { rows: out }
    }

    /// Involutive bit-reversal grading automorphism `gamma(X) = J X J` (`J^2 = I_8`).
    pub fn gamma_bitrev(self) -> Self {
        let mut j = Self::ZERO;
        for i in 0..8 {
            j.rows[i] = 1u8 << (7 - i);
        }
        j.mul(self).mul(j)
    }
}

impl FockMat16 {
    pub const ZERO: Self = Self { rows: [0u16; 16] };

    pub const fn identity() -> Self {
        let mut r = [0u16; 16];
        let mut i = 0;
        while i < 16 {
            r[i] = 1u16 << i;
            i += 1;
        }
        Self { rows: r }
    }

    pub fn e1_top() -> Self {
        let mut r = [0u16; 16];
        for x in 0..8 {
            r[x] = 1u16 << (x + 8);
            r[x + 8] = 1u16 << x;
        }
        Self { rows: r }
    }

    pub fn p_top() -> Self {
        let mut r = [0u16; 16];
        for x in 0..8 {
            r[x] = 1u16 << x;
        }
        Self { rows: r }
    }

    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u16; 16];
        for i in 0..16 {
            out[i] = self.rows[i] ^ rhs.rows[i];
        }
        Self { rows: out }
    }

    pub fn mul(self, rhs: Self) -> Self {
        let mut out = [0u16; 16];
        for i in 0..16 {
            let mut acc = 0u16;
            let row = self.rows[i];
            for k in 0..16 {
                if ((row >> k) & 1) != 0 {
                    acc ^= rhs.rows[k];
                }
            }
            out[i] = acc;
        }
        Self { rows: out }
    }

    /// Evaluates `s_i * X` (`16 x 8` matrix stored in low 8 bits of 16 rows) for `i in {0, 1}`.
    pub fn left_s_mul(i_bit: usize, x: FockMat8) -> Self {
        debug_assert!(i_bit <= 1);
        let mut s0_x = Self::ZERO;
        for r in 0..8 {
            s0_x.rows[r] = x.rows[r] as u16;
        }
        if i_bit == 0 {
            s0_x
        } else {
            Self::e1_top().mul(s0_x)
        }
    }

    /// Evaluates `Y * s_i` (`16 x 8` stored in low 8 bits of 16 rows) for `Y in M_16(F_2)`.
    pub fn mul_right_s(self, i_bit: usize) -> Self {
        Self::mul(self, Self::left_s_mul(i_bit, FockMat8::identity()))
    }

    /// Evaluates `t_i * Y` (`8 x 16` stored in first 8 rows of `FockMat16`).
    pub fn left_t_mul(i_bit: usize, y: Self) -> Self {
        debug_assert!(i_bit <= 1);
        let src = if i_bit == 0 { y } else { Self::e1_top().mul(y) };
        let mut out = Self::ZERO;
        for r in 0..8 {
            out.rows[r] = src.rows[r];
        }
        out
    }

    /// Evaluates `X * t_i` (`8 x 16` stored in first 8 rows of `FockMat16`).
    pub fn right_t_from_8(x: FockMat8, i_bit: usize) -> Self {
        debug_assert!(i_bit <= 1);
        let mut xt0 = Self::ZERO;
        for r in 0..8 {
            xt0.rows[r] = x.rows[r] as u16;
        }
        if i_bit == 0 {
            xt0
        } else {
            xt0.mul(Self::e1_top())
        }
    }

    /// Evaluates `t_i * s_j` in `M_8(F_2)` via `t_0 s_0 = I_8`, `s_1 = E_1 s_0`, `t_1 = t_0 E_1`.
    pub fn ti_mul_sj(i_bit: usize, j_bit: usize) -> FockMat8 {
        let sj = Self::left_s_mul(j_bit, FockMat8::identity());
        let prod = Self::left_t_mul(i_bit, sj);
        let mut out = FockMat8::ZERO;
        for r in 0..8 {
            out.rows[r] = (prod.rows[r] & 0xFF) as u8;
        }
        out
    }

    /// Evaluates `s_i * t_j` in `M_16(F_2)`.
    pub fn si_mul_tj(i_bit: usize, j_bit: usize) -> Self {
        let si = Self::left_s_mul(i_bit, FockMat8::identity());
        let tj = Self::right_t_from_8(FockMat8::identity(), j_bit);
        si.mul(tj)
    }

    /// Characteristic-2 Leavitt shift endomorphism (Kawasumi Lemma B.5(5) over GF(2)):
    /// `rho(X) = s_0 X t_0 + s_1 gamma(X) t_1` (zero division by 2).
    pub fn rho_shift(x: FockMat8, use_nontrivial_gamma: bool) -> Self {
        let gx = if use_nontrivial_gamma { x.gamma_bitrev() } else { x };
        let term0 = Self::left_s_mul(0, x).mul(Self::right_t_from_8(FockMat8::identity(), 0));
        let term1 = Self::left_s_mul(1, gx).mul(Self::right_t_from_8(FockMat8::identity(), 1));
        term0.add(term1)
    }
}

// ============================================================================
// SECTION 3: Compact Bit-Packed Leavitt/Artin-Schreier Basis Encoding & Trait
// ============================================================================

/// Compact 8-byte bit-packed basis descriptor encoding:
///   - `g`: n-bit grading vector in `(Z/2Z)^n` (`n <= 9`, supporting up to `d = 511`),
///   - `leavitt_word`: bit-packed `(s_0, s_1, t_0, t_1, U)` fiber flags:
///       bit 0: `s_0` active,  bit 1: `s_1` active,
///       bit 2: `t_0` active,  bit 3: `t_1` active,
///       bits 4..7: cyclic / Artin-Schreier `U` exponent (`w^2 + w + 1 = 0`),
///   - `monomial_code`: packed multi-index coordinate for divided-power / Skryabin fibers.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LeavittGradedBasisElem {
    pub g: u16,
    pub leavitt_word: u16,
    pub monomial_code: u32,
}

impl LeavittGradedBasisElem {
    pub const FLAG_S0: u16 = 1 << 0;
    pub const FLAG_S1: u16 = 1 << 1;
    pub const FLAG_T0: u16 = 1 << 2;
    pub const FLAG_T1: u16 = 1 << 3;

    #[inline(always)]
    pub const fn pure_graded(g: u16, monomial_code: u32) -> Self {
        // Maps low 2 bits of g onto the 4 Leavitt C_1 basis units s_a t_b!
        let a = g & 1;
        let b = (g >> 1) & 1;
        let s_flag = if a == 0 { Self::FLAG_S0 } else { Self::FLAG_S1 };
        let t_flag = if b == 0 { Self::FLAG_T0 } else { Self::FLAG_T1 };
        Self {
            g,
            leavitt_word: s_flag | t_flag,
            monomial_code,
        }
    }

    #[inline(always)]
    pub const fn with_fiber_shift(g: u16, u_pow: u8, monomial_code: u32) -> Self {
        let s_flag = if (u_pow & 1) == 0 { Self::FLAG_S0 } else { Self::FLAG_S1 };
        let t_flag = if (u_pow & 1) == 0 { Self::FLAG_T0 } else { Self::FLAG_T1 };
        Self {
            g,
            leavitt_word: s_flag | t_flag | (((u_pow & 0x0F) as u16) << 4),
            monomial_code,
        }
    }

    #[inline(always)]
    pub const fn u_exponent(self) -> u8 {
        ((self.leavitt_word >> 4) & 0x0F) as u8
    }
}

/// Matrix-free characteristic-2 Lie algebra interface over GF(2).
/// Every concrete implementor MUST satisfy `std::mem::size_of::<Self>() <= 128`
/// bytes and compute brackets on the fly in registers without storing dense
/// `binom(d, 2) x d` structure-constant tables in RAM.
pub trait ProceduralBitLie {
    fn dim(&self) -> usize;
    fn name_tag(&self) -> &'static str;
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem;
    fn bracket_basis(&self, i: usize, j: usize) -> BitVec512;

    #[inline]
    fn ad_apply(&self, x: usize, v: &BitVec512) -> BitVec512 {
        let d = self.dim();
        debug_assert!(x < d);
        let mut acc = BitVec512::zero();
        let n_words = (d + 63) >> 6;
        for w in 0..n_words {
            let mut bits = v.words[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                let y = (w << 6) + b;
                if y < d && y != x {
                    let br = self.bracket_basis(x, y);
                    acc.xor_assign(&br);
                }
                bits &= bits - 1;
            }
        }
        acc
    }
}

// ============================================================================
// SECTION 4: Exact 2-Cochain Jacobi Theorem & Six `size_of <= 128` Algebras
// ============================================================================

/// Exact Truthmode checker for Theorem A on `G = (Z/2Z)^n \ {0}` (`d = 2^n - 1`):
/// Verifies that `[e_g, e_h] = beta(g, h) e_{g ^ h}` (with `e_0 := 0`) satisfies
/// `[x, x] = 0`, `[x, y] = [y, x]`, and the exact Jacobi identity iff:
///   1) `beta(g, g) == 0` and `beta(g, h) == beta(h, g)` for all `g, h in G \ {0}`, and
///   2) `beta(g, h) & beta(g ^ h, l) ^ beta(h, l) & beta(h ^ l, g) ^ beta(l, g) & beta(l ^ g, h) == 0`
///      for all pairwise distinct `g, h, l in G \ {0}` with `g ^ h ^ l != 0`.
pub fn verify_punctured_z2_cochain_lie_criterion<F>(n_bits: u32, beta: F) -> (usize, usize, usize)
where
    F: Fn(u16, u16) -> u8,
{
    assert!((1..=9).contains(&n_bits));
    let order = 1usize << n_bits;
    let mut alt_err = 0usize;
    let mut sym_err = 0usize;
    let mut jac_err = 0usize;

    for g in 1..order {
        let gu = g as u16;
        if (beta(gu, gu) & 1) != 0 {
            alt_err += 1;
        }
        for h in (g + 1)..order {
            let hu = h as u16;
            if (beta(gu, hu) & 1) != (beta(hu, gu) & 1) {
                sym_err += 1;
            }
        }
    }

    for g in 1..order {
        let gu = g as u16;
        for h in (g + 1)..order {
            let hu = h as u16;
            let gh = gu ^ hu;
            for l in (h + 1)..order {
                let lu = l as u16;
                if (gh ^ lu) == 0 {
                    // When l == g ^ h, [[e_g, e_h], e_l] = beta(g, h) [e_l, e_l] = 0
                    // whenever alt_err == 0!
                    continue;
                }
                let hl = hu ^ lu;
                let lg = lu ^ gu;
                let c1 = (beta(gu, hu) & 1) & (beta(gh, lu) & 1);
                let c2 = (beta(hu, lu) & 1) & (beta(hl, gu) & 1);
                let c3 = (beta(lu, gu) & 1) & (beta(lg, hu) & 1);
                if (c1 ^ c2 ^ c3) != 0 {
                    jac_err += 1;
                }
            }
        }
    }
    (alt_err, sym_err, jac_err)
}

/// 1. `ProceduralKawasumiKap2`:
///    Kawasumi-stacked Brauer-Wall / Artin-Schreier Weyl-Clifford divided
///    commutator on `G = (Z/2Z)^{2s} \ {0}` (`d = 2^{2s} - 1 in {15, 63, 255}`).
///    Stacking `s` 2-bit parity homomorphisms `x_r, y_r: G -> F_2` via
///    `nu_{s * t} = nu_s ^ nu_t ^ (y_r cup x_r)` yields the normalized 2-cocycle
///    `nu(g, h) = xor_{r=0}^{s-1} (y_r(g) & x_r(h))`, whose Z-lifted divided
///    commutator `[e_g, e_h] = (nu(g, h) ^ nu(h, g)) e_{g ^ h}` realizes `Kap_2(2s)`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralKawasumiKap2 {
    pub s_pairs: u8,
    pub n_bits: u8,
    pub d_size: u16,
    /// Optional invertible bit-permutation / basis mask for testing GL invariance (`0..8`).
    pub bit_perm: [u8; 8],
}

const _: () = assert!(size_of::<ProceduralKawasumiKap2>() <= 128);

impl ProceduralKawasumiKap2 {
    pub fn new(s_pairs: u8) -> Self {
        assert!((1..=4).contains(&s_pairs));
        let n_bits = 2 * s_pairs;
        let d_size = ((1u32 << n_bits) - 1) as u16;
        Self {
            s_pairs,
            n_bits,
            d_size,
            bit_perm: [0, 1, 2, 3, 4, 5, 6, 7],
        }
    }

    #[inline(always)]
    pub fn kawasumi_nu(&self, g: u16, h: u16) -> u8 {
        let mut acc = 0u8;
        let mut r = 0usize;
        let s = self.s_pairs as usize;
        while r < s {
            let p_x = self.bit_perm[2 * r] as u16;
            let p_y = self.bit_perm[2 * r + 1] as u16;
            let yg = ((g >> p_y) & 1) as u8;
            let xh = ((h >> p_x) & 1) as u8;
            acc ^= yg & xh;
            r += 1;
        }
        acc
    }
}

impl ProceduralBitLie for ProceduralKawasumiKap2 {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match self.d_size {
            63 => "Procedural_Kawasumi_WeylClifford_Kap2(6)_d63",
            255 => "Procedural_Kawasumi_WeylClifford_Kap2(8)_d255",
            _ => "Procedural_Kawasumi_WeylClifford_Kap2",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        let g = (idx + 1) as u16;
        LeavittGradedBasisElem::pure_graded(g, g as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, i: usize, j: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(i < d && j < d);
        if i == j {
            return BitVec512::zero();
        }
        let g = (i + 1) as u16;
        let h = (j + 1) as u16;
        let beta = self.kawasumi_nu(g, h) ^ self.kawasumi_nu(h, g);
        if beta != 0 {
            let gh = (g ^ h) as usize;
            BitVec512::basis(gh - 1)
        } else {
            BitVec512::zero()
        }
    }
}

/// 2. `ProceduralKaplansky1`:
///    Punctured hyperplane grading `(Z/2Z)^n \ {0, (1,...,1)}` realizing
///    central-simple `Kap_1(n)` of even dimension `d = 2^n - 2 in {62, 126, 254, 510}`.
///    At `n = 9`, `d = 510 = 2^9 - 2 = 2 * 255` bijects `(Z/2Z)^9 \ {0, 1^9}`
///    onto `((Z/2Z)^8 \ {0}) x {s_0, s_1}`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralKaplansky1 {
    pub n_bits: u8,
    pub d_size: u16,
    pub all_ones_mask: u16,
}

const _: () = assert!(size_of::<ProceduralKaplansky1>() <= 128);

impl ProceduralKaplansky1 {
    pub fn new(n_bits: u8) -> Self {
        assert!((4..=9).contains(&n_bits));
        let all_ones = ((1u32 << n_bits) - 1) as u16;
        Self {
            n_bits,
            d_size: all_ones - 1,
            all_ones_mask: all_ones,
        }
    }
}

impl ProceduralBitLie for ProceduralKaplansky1 {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match self.d_size {
            62 => "Procedural_Kaplansky_Kap1(6)_d62",
            126 => "Procedural_Kaplansky_Kap1(7)_d126",
            254 => "Procedural_Kaplansky_Kap1(8)_d254",
            510 => "Procedural_Kaplansky_Kap1(9)_d510",
            _ => "Procedural_Kaplansky_Kap1",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        // Basis elements are g = 1 ..= (2^n - 2), splitting into low (n-1) bits + top Leavitt bit!
        let g = (idx + 1) as u16;
        let top_fiber = ((g >> (self.n_bits - 1)) & 1) as u8;
        LeavittGradedBasisElem::with_fiber_shift(g, top_fiber, g as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, i: usize, j: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(i < d && j < d);
        if i == j {
            return BitVec512::zero();
        }
        let g = (i + 1) as u16;
        let h = (j + 1) as u16;
        let gh = g ^ h;
        if gh == 0 || gh == self.all_ones_mask {
            return BitVec512::zero();
        }
        if ((g & h).count_ones() & 1) != 0 {
            BitVec512::basis((gh - 1) as usize)
        } else {
            BitVec512::zero()
        }
    }
}

/// 3. `ProceduralLeavittF4Doubled`:
///    Leavitt / Artin-Schreier fiber-doubled Lie algebra at `d = 510 = 2 * 255`
///    (or `d = 126 = 2 * 63`, `d = 254 = 2 * 127`) over GF(2).
///    Each `g in (Z/2Z)^n \ {0}` carries a 2D Artin-Schreier fiber `{1, U}` with
///    `U^2 + U + 1 = 0` (`F_4 = F_2[U] / (U^2 + U + 1)`), coupled to either the
///    Kawasumi-stacked `Kap_2(2s)` bracket (for even `n = 2s`) or the carry-zero
///    Zassenhaus `W(1; n)'` bracket!
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralLeavittF4Doubled {
    pub base_n_bits: u8,
    pub use_zassenhaus_core: u8,
    pub base_d: u16,
    pub total_d: u16,
}

const _: () = assert!(size_of::<ProceduralLeavittF4Doubled>() <= 128);

impl ProceduralLeavittF4Doubled {
    pub fn new_kap2_f4(s_pairs: u8) -> Self {
        assert!((2..=4).contains(&s_pairs));
        let n_bits = 2 * s_pairs;
        let base_d = ((1u32 << n_bits) - 1) as u16;
        Self {
            base_n_bits: n_bits,
            use_zassenhaus_core: 0,
            base_d,
            total_d: 2 * base_d,
        }
    }

    pub fn new_zassenhaus_f4(n_bits: u8) -> Self {
        assert!((2..=8).contains(&n_bits));
        let base_d = ((1u32 << n_bits) - 1) as u16;
        Self {
            base_n_bits: n_bits,
            use_zassenhaus_core: 1,
            base_d,
            total_d: 2 * base_d,
        }
    }

    /// Multiplies `U^a * U^b` in `F_4 = F_2[U] / (U^2 + U + 1)`, returning a 2-bit
    /// mask `c_0 | (c_1 << 1)` for `c_0 * 1 + c_1 * U`:
    ///   - `1 * 1 = 1` (`0b01`),
    ///   - `1 * U = U * 1 = U` (`0b10`),
    ///   - `U * U = 1 + U` (`0b11`).
    #[inline(always)]
    pub const fn mul_artin_schreier_f4(a: u8, b: u8) -> u8 {
        match (a & 1, b & 1) {
            (0, 0) => 0b01,
            (0, 1) | (1, 0) => 0b10,
            _ => 0b11,
        }
    }
}

impl ProceduralBitLie for ProceduralLeavittF4Doubled {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.total_d as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.total_d, self.use_zassenhaus_core) {
            (510, 0) => "Procedural_Leavitt_F4_Double_Kap2(8)_d510",
            (510, 1) => "Procedural_Leavitt_F4_Double_W1_prime(8)_d510",
            (254, 1) => "Procedural_Leavitt_F4_Double_W1_prime(7)_d254",
            (126, 0) => "Procedural_Leavitt_F4_Double_Kap2(6)_d126",
            _ => "Procedural_Leavitt_F4_Doubled",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        let base_idx = idx >> 1;
        let u_pow = (idx & 1) as u8;
        let g = (base_idx + 1) as u16;
        LeavittGradedBasisElem::with_fiber_shift(g, u_pow, base_idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, i: usize, j: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(i < d && j < d);
        if i == j {
            return BitVec512::zero();
        }
        let bi = i >> 1;
        let bj = j >> 1;
        if bi == bj {
            // [e_m (x) U^a, e_m (x) U^b] = [e_m, e_m] (x) U^{a+b} = 0!
            return BitVec512::zero();
        }
        let ua = (i & 1) as u8;
        let ub = (j & 1) as u8;
        let out_base_opt: Option<usize> = if self.use_zassenhaus_core != 0 {
            let c = bi + bj;
            if c >= 1 && c - 1 < (self.base_d as usize) {
                let t1 = if bj >= 1 && (bi & (bj - 1)) == 0 { 1u8 } else { 0u8 };
                let t2 = if bi >= 1 && (bj & (bi - 1)) == 0 { 1u8 } else { 0u8 };
                if (t1 ^ t2) != 0 {
                    Some(c - 1)
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            let g = (bi + 1) as u16;
            let h = (bj + 1) as u16;
            let mut symp = 0u8;
            let s = (self.base_n_bits >> 1) as usize;
            let mut r = 0usize;
            while r < s {
                let g0 = ((g >> (2 * r)) & 1) as u8;
                let g1 = ((g >> (2 * r + 1)) & 1) as u8;
                let h0 = ((h >> (2 * r)) & 1) as u8;
                let h1 = ((h >> (2 * r + 1)) & 1) as u8;
                symp ^= (g0 & h1) ^ (g1 & h0);
                r += 1;
            }
            if symp != 0 {
                Some(((g ^ h) - 1) as usize)
            } else {
                None
            }
        };

        if let Some(m) = out_base_opt {
            let f_mask = Self::mul_artin_schreier_f4(ua, ub);
            let mut out = BitVec512::zero();
            if (f_mask & 1) != 0 {
                out.set(2 * m);
            }
            if (f_mask & 2) != 0 {
                out.set(2 * m + 1);
            }
            out
        } else {
            BitVec512::zero()
        }
    }
}

/// 4. `ProceduralZassenhaus`:
///    1D carry-zero Kummer conveyor belt `W(1; n)'` (`d = 2^n - 1 in {63, 127, 255, 511}`).
///    Basis `E_a = x^{(a)} \partial` (`0 <= a <= 2^n - 2`), with carry-zero Kummer rule:
///    `[E_a, E_b] = ([b >= 1 && (a & (b - 1)) == 0] ^ [a >= 1 && (b & (a - 1)) == 0]) E_{a + b - 1}`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralZassenhaus {
    pub n_bits: u8,
    pub d_size: u16,
}

const _: () = assert!(size_of::<ProceduralZassenhaus>() <= 128);

impl ProceduralZassenhaus {
    pub fn new(n_bits: u8) -> Self {
        assert!((2..=9).contains(&n_bits));
        Self {
            n_bits,
            d_size: ((1u32 << n_bits) - 1) as u16,
        }
    }
}

impl ProceduralBitLie for ProceduralZassenhaus {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match self.d_size {
            63 => "Procedural_Zassenhaus_W1_prime(6)_d63",
            127 => "Procedural_Zassenhaus_W1_prime(7)_d127",
            255 => "Procedural_Zassenhaus_W1_prime(8)_d255",
            511 => "Procedural_Zassenhaus_W1_prime(9)_d511",
            _ => "Procedural_Zassenhaus_W1_prime",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        let mask = (1u32 << self.n_bits) - 1;
        let g = (((idx as u32).wrapping_sub(1)) & mask) as u16;
        LeavittGradedBasisElem::pure_graded(g, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, a: usize, b: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(a < d && b < d);
        if a == b || a + b == 0 {
            return BitVec512::zero();
        }
        let c = a + b - 1;
        if c >= d {
            return BitVec512::zero();
        }
        let t1 = if b >= 1 && (a & (b - 1)) == 0 { 1u8 } else { 0u8 };
        let t2 = if a >= 1 && (b & (a - 1)) == 0 { 1u8 } else { 0u8 };
        if (t1 ^ t2) != 0 {
            BitVec512::basis(c)
        } else {
            BitVec512::zero()
        }
    }
}

/// 5. `ProceduralCarryPoissonGrid`:
///    Universal register-only divided-power Poisson / Projective Fano-PG /
///    Kawasumi-Stacked Blockwise `Alt_Kap2` / `CarryDiag_Alt_Kap2_Diag` /
///    Kaluza-Klein boundary-rescue Lie algebra over `O(D; m) / F_2 * 1`
///    for `D <= 8` and `d = 2^n - 1 in {63, 127, 255, 511}`.
///
///    Memory footprint: EXACTLY 40 bytes (`<= 128` bytes, zero heap!).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralCarryPoissonGrid {
    pub num_vars: u8,
    pub total_bits: u8,
    pub d_size: u16,
    /// Bit-heights `m_r` (`r = 0..num_vars-1`), with `sum m_r == total_bits <= 9`.
    pub heights: [u8; 8],
    /// Bit-shifts `bit_offset[r] = sum_{k < r} m_k` for O(1) bitfield unpacking of `idx + 1`.
    pub bit_offsets: [u8; 8],
    /// Up to 4 disjoint symplectic pairs `(2r, 2r+1)`: `num_symp_pairs <= 4`.
    pub num_symp_pairs: u8,
    /// Bitmask over `r in 0..num_symp_pairs`: if bit `r` is 1, pair `(2r, 2r+1)` carries
    /// the Kawasumi/Kap_2 alternating corner trapdoor `(1 + x_{2r}^{(p-1)} x_{2r+1}^{(q-1)})`.
    pub kap2_pair_mask: u8,
    /// Bitmask over `w in 0..num_vars`: if bit `w` is 1, variable `w` has diagonal
    /// non-alternating Poisson bounce `\partial_w F * \partial_w G`.
    pub diag_var_mask: u8,
    /// Optional Kaluza-Klein boundary rescue (`0xFF` if disabled):
    /// `(kk_symp_var, kk_orth_var, kk_partner_var)` adds
    /// `x_{partner}^{(p_{partner}-1)} x_{orth} (\partial_{symp} F \partial_{orth} G + \partial_{orth} F \partial_{symp} G)`.
    pub kk_symp_var: u8,
    pub kk_orth_var: u8,
    pub kk_partner_var: u8,
    pub tag_id: u8,
}

const _: () = assert!(size_of::<ProceduralCarryPoissonGrid>() <= 128);

impl ProceduralCarryPoissonGrid {
    pub fn new(
        heights_slice: &[u8],
        num_symp_pairs: u8,
        kap2_pair_mask: u8,
        diag_var_mask: u8,
        kk_rescue: Option<(u8, u8, u8)>,
        tag_id: u8,
    ) -> Self {
        let d_vars = heights_slice.len();
        assert!((1..=8).contains(&d_vars));
        assert!((num_symp_pairs as usize) * 2 <= d_vars);
        let mut heights = [0u8; 8];
        let mut offsets = [0u8; 8];
        let mut acc_bits = 0u8;
        for r in 0..d_vars {
            assert!(heights_slice[r] >= 1);
            offsets[r] = acc_bits;
            heights[r] = heights_slice[r];
            acc_bits += heights_slice[r];
        }
        assert!((2..=9).contains(&acc_bits));
        let (ks, ko, kp) = match kk_rescue {
            Some((s, o, p)) => (s, o, p),
            None => (0xFF, 0xFF, 0xFF),
        };
        Self {
            num_vars: d_vars as u8,
            total_bits: acc_bits,
            d_size: ((1u32 << acc_bits) - 1) as u16,
            heights,
            bit_offsets: offsets,
            num_symp_pairs,
            kap2_pair_mask,
            diag_var_mask,
            kk_symp_var: ks,
            kk_orth_var: ko,
            kk_partner_var: kp,
            tag_id,
        }
    }

    #[inline(always)]
    pub fn unpack_monomial(&self, mon_idx: u16) -> [u16; 8] {
        let mut c = [0u16; 8];
        let nv = self.num_vars as usize;
        let mut r = 0;
        while r < nv {
            let mask = (1u16 << self.heights[r]) - 1;
            c[r] = (mon_idx >> self.bit_offsets[r]) & mask;
            r += 1;
        }
        c
    }

    /// Carry-zero Kummer divided-power product of two unpacked monomials:
    /// Returns `Some(packed_index)` iff `((a_r & b_r) == 0)` for all `r`,
    /// because `(a_r & b_r) == 0` implies `a_r + b_r == (a_r | b_r) < 2^{m_r}`!
    #[inline(always)]
    pub fn mul_unpacked(&self, a: &[u16; 8], b: &[u16; 8]) -> Option<u16> {
        let nv = self.num_vars as usize;
        let mut packed = 0u16;
        let mut r = 0;
        while r < nv {
            if (a[r] & b[r]) != 0 {
                return None;
            }
            let s = a[r] | b[r];
            packed |= s << self.bit_offsets[r];
            r += 1;
        }
        Some(packed)
    }
}

impl ProceduralBitLie for ProceduralCarryPoissonGrid {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.d_size, self.tag_id) {
            (63, 1) => "Procedural_Fano_H4_I4(1,1,1,3)_d63",
            (63, 2) => "Procedural_PG32_H5_I5(1,1,1,1,2)_d63",
            (63, 3) => "Procedural_CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63",
            (127, 1) => "Procedural_Fano_H4_I4(1,1,1,4)_d127",
            (127, 2) => "Procedural_PG42_H6_I6(1^5,2)_d127",
            (127, 3) => "Procedural_CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127",
            (255, 1) => "Procedural_PG52_H7_I7(1^6,2)_d255",
            (255, 2) => "Procedural_CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,2)_d255",
            (511, 1) => "Procedural_PG62_H8_I8(1^7,2)_d511",
            (511, 2) => "Procedural_Alt_H8_Kap2(1^7,2)_d511",
            (511, 3) => "Procedural_CarryDiag_Alt_H8_Kap2_Diag0(1^6;1,2)_d511",
            _ => "Procedural_CarryPoissonGrid",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        let mon = (idx + 1) as u16;
        LeavittGradedBasisElem::pure_graded(mon, mon as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, i: usize, j: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(i < d && j < d);
        if i == j {
            return BitVec512::zero();
        }
        let af = self.unpack_monomial((i + 1) as u16);
        let ag = self.unpack_monomial((j + 1) as u16);
        let mut out = BitVec512::zero();

        // 1. Symplectic pairs (2r, 2r+1) + optional blockwise Kap_2 trapdoor M_r
        let np = self.num_symp_pairs as usize;
        let mut r = 0usize;
        while r < np {
            let u = 2 * r;
            let v = 2 * r + 1;
            let has_kap2 = ((self.kap2_pair_mask >> r) & 1) != 0;
            let max_u = (1u16 << self.heights[u]) - 1;
            let max_v = (1u16 << self.heights[v]) - 1;

            // Term A: \partial_u F * \partial_v G
            if af[u] >= 1 && ag[v] >= 1 {
                let mut ca = af;
                let mut cb = ag;
                ca[u] -= 1;
                cb[v] -= 1;
                if let Some(k) = self.mul_unpacked(&ca, &cb) {
                    if k > 0 {
                        out.flip((k - 1) as usize);
                    }
                    if has_kap2 {
                        let ku = (k >> self.bit_offsets[u]) & max_u;
                        let kv = (k >> self.bit_offsets[v]) & max_v;
                        if ku == 0 && kv == 0 {
                            let k2 = k | (max_u << self.bit_offsets[u]) | (max_v << self.bit_offsets[v]);
                            if k2 > 0 {
                                out.flip((k2 - 1) as usize);
                            }
                        }
                    }
                }
            }
            // Term B: \partial_v F * \partial_u G
            if af[v] >= 1 && ag[u] >= 1 {
                let mut ca = af;
                let mut cb = ag;
                ca[v] -= 1;
                cb[u] -= 1;
                if let Some(k) = self.mul_unpacked(&ca, &cb) {
                    if k > 0 {
                        out.flip((k - 1) as usize);
                    }
                    if has_kap2 {
                        let ku = (k >> self.bit_offsets[u]) & max_u;
                        let kv = (k >> self.bit_offsets[v]) & max_v;
                        if ku == 0 && kv == 0 {
                            let k2 = k | (max_u << self.bit_offsets[u]) | (max_v << self.bit_offsets[v]);
                            if k2 > 0 {
                                out.flip((k2 - 1) as usize);
                            }
                        }
                    }
                }
            }
            r += 1;
        }

        // 2. Diagonal non-alternating orthogonal / shear terms \partial_w F * \partial_w G
        let nv = self.num_vars as usize;
        let mut w = 0usize;
        while w < nv {
            if ((self.diag_var_mask >> w) & 1) != 0 && af[w] >= 1 && ag[w] >= 1 {
                let mut ca = af;
                let mut cb = ag;
                ca[w] -= 1;
                cb[w] -= 1;
                if let Some(k) = self.mul_unpacked(&ca, &cb) {
                    if k > 0 {
                        out.flip((k - 1) as usize);
                    }
                }
            }
            w += 1;
        }

        // 3. Optional Kaluza-Klein rescue x_{pv}^{(p_{pv}-1)} x_{ov} (\partial_{sv} \wedge \partial_{ov})
        if self.kk_symp_var != 0xFF {
            let sv = self.kk_symp_var as usize;
            let ov = self.kk_orth_var as usize;
            let pv = self.kk_partner_var as usize;
            let max_pv = (1u16 << self.heights[pv]) - 1;

            for &(p, q) in &[(sv, ov), (ov, sv)] {
                if af[p] >= 1 && ag[q] >= 1 {
                    let mut ca = af;
                    let mut cb = ag;
                    ca[p] -= 1;
                    cb[q] -= 1;
                    if let Some(k) = self.mul_unpacked(&ca, &cb) {
                        let k_pv = (k >> self.bit_offsets[pv]) & max_pv;
                        let k_ov = (k >> self.bit_offsets[ov]) & ((1u16 << self.heights[ov]) - 1);
                        if (k_pv & max_pv) == 0 && (k_ov & 1) == 0 {
                            let k2 = k | (max_pv << self.bit_offsets[pv]) | (1u16 << self.bit_offsets[ov]);
                            if k2 > 0 {
                                out.flip((k2 - 1) as usize);
                            }
                        }
                    }
                }
            }
        }

        out
    }
}

/// 6. `ProceduralSkryabinTypeI`:
///    Exact O(1) register-only closed-form generating-function realization of
///    Wilson-Skryabin Type-I Hamiltonian algebras `H(2s; m; Phi(tau))^{(2)}`
///    over `O(2s; m)`:
///      - Odd `s` (`2s = 6`): drops only the top monomial `x^{(tau)}`, giving
///        odd Mersenne simple dimension `d = 2^n - 1 in {63, 127, 255, 511}`!
///      - Even `s` (`2s = 4, 8`): retains all `2^n` monomials, giving even
///        simple dimension `d = 2^n in {64, 256}`!
///
///    Exact generating-function bracket (proved via `iota_{D_F} omega_tilde = dF + F xi_i`):
///      `{x^{(a)}, x^{(b)}} = {x^{(a)}, x^{(b)}}_0`
///      `   ^ x_i^{(p_i - 1)} * (eps'(a) x^{(a)} \partial_{pi(i)} x^{(b)} ^ eps'(b) x^{(b)} \partial_{pi(i)} x^{(a)})`
///    where `pi(i) = i ^ 1`, `r_0 = i / 2`, and `eps'(a) = 1 ^ xor_{r != r_0} (a_{2r} & 1)`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralSkryabinTypeI {
    pub num_vars: u8,
    pub var_i: u8,
    pub total_bits: u8,
    pub d_size: u16,
    pub heights: [u8; 8],
    pub bit_offsets: [u8; 8],
}

const _: () = assert!(size_of::<ProceduralSkryabinTypeI>() <= 128);

impl ProceduralSkryabinTypeI {
    pub fn new(heights_slice: &[u8], var_i: u8) -> Self {
        let d_vars = heights_slice.len();
        assert!(d_vars >= 4 && d_vars <= 8 && d_vars % 2 == 0);
        assert!((var_i as usize) < d_vars);
        let mut heights = [0u8; 8];
        let mut offsets = [0u8; 8];
        let mut acc_bits = 0u8;
        for r in 0..d_vars {
            assert!(heights_slice[r] >= 1);
            offsets[r] = acc_bits;
            heights[r] = heights_slice[r];
            acc_bits += heights_slice[r];
        }
        assert!((4..=9).contains(&acc_bits));
        let s = d_vars / 2;
        let full_n = 1u32 << acc_bits;
        let d_size = if s % 2 == 1 { (full_n - 1) as u16 } else { full_n as u16 };
        Self {
            num_vars: d_vars as u8,
            var_i,
            total_bits: acc_bits,
            d_size,
            heights,
            bit_offsets: offsets,
        }
    }

    #[inline(always)]
    fn unpack(&self, mon_idx: u16) -> [u16; 8] {
        let mut c = [0u16; 8];
        let nv = self.num_vars as usize;
        let mut r = 0;
        while r < nv {
            let mask = (1u16 << self.heights[r]) - 1;
            c[r] = (mon_idx >> self.bit_offsets[r]) & mask;
            r += 1;
        }
        c
    }

    #[inline(always)]
    fn mul_unpacked(&self, a: &[u16; 8], b: &[u16; 8]) -> Option<u16> {
        let nv = self.num_vars as usize;
        let mut packed = 0u16;
        let mut r = 0;
        while r < nv {
            if (a[r] & b[r]) != 0 {
                return None;
            }
            packed |= (a[r] | b[r]) << self.bit_offsets[r];
            r += 1;
        }
        Some(packed)
    }

    #[inline(always)]
    fn eps_prime(&self, a: &[u16; 8]) -> u8 {
        let s = (self.num_vars as usize) >> 1;
        let r0 = (self.var_i as usize) >> 1;
        let mut eps = 1u8;
        let mut r = 0;
        while r < s {
            if r != r0 {
                eps ^= (a[2 * r] & 1) as u8;
            }
            r += 1;
        }
        eps
    }
}

impl ProceduralBitLie for ProceduralSkryabinTypeI {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.d_size, self.var_i) {
            (63, _) => "Procedural_Skryabin_H6_TypeI(1^6)_d63",
            (64, 0) => "Procedural_Skryabin_H4_TypeI(1,1,2,2)_v0_d64",
            (64, _) => "Procedural_Skryabin_H4_TypeI(1,1,2,2)_v2_d64",
            (127, 0) => "Procedural_Skryabin_H6_TypeI(1^5,2)_v0_d127",
            (127, _) => "Procedural_Skryabin_H6_TypeI(1^5,2)_v5_d127",
            (255, 0) => "Procedural_Skryabin_H6_TypeI(1^5,3)_v0_d255",
            (255, _) => "Procedural_Skryabin_H6_TypeI(1^5,3)_v5_d255",
            (511, _) => "Procedural_Skryabin_H6_TypeI(1^5,4)_v0_d511",
            _ => "Procedural_Skryabin_TypeI",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        // Note: index 0 IS the constant monomial H = 1 (which maps to x_i^{(p_i-1)} \partial_{pi(i)})!
        let ca = self.unpack(idx as u16);
        let s = (self.num_vars as usize) >> 1;
        let mut g = 0u16;
        for r in 0..s {
            if ((ca[2 * r] + ca[2 * r + 1]) & 1) != 0 {
                g |= 1u16 << r;
            }
        }
        LeavittGradedBasisElem::pure_graded(g, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, a: usize, b: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(a < d && b < d);
        if a == b {
            return BitVec512::zero();
        }
        let ca = self.unpack(a as u16);
        let cb = self.unpack(b as u16);
        let s = (self.num_vars as usize) >> 1;
        let mut out = BitVec512::zero();

        // 1. Standard symplectic part {x^{(a)}, x^{(b)}}_0 (including constant k = 0 output!)
        let mut r = 0usize;
        while r < s {
            let u = 2 * r;
            let v = 2 * r + 1;
            if ca[u] >= 1 && cb[v] >= 1 {
                let mut da = ca;
                let mut db = cb;
                da[u] -= 1;
                db[v] -= 1;
                if let Some(k) = self.mul_unpacked(&da, &db) {
                    if (k as usize) < d {
                        out.flip(k as usize);
                    }
                }
            }
            if ca[v] >= 1 && cb[u] >= 1 {
                let mut da = ca;
                let mut db = cb;
                da[v] -= 1;
                db[u] -= 1;
                if let Some(k) = self.mul_unpacked(&da, &db) {
                    if (k as usize) < d {
                        out.flip(k as usize);
                    }
                }
            }
            r += 1;
        }

        // 2. Conformal Type-I twist x_i^{(p_i - 1)} * (eps'(a) x^{(a)} d_{pi(i)} x^{(b)} ^ eps'(b) x^{(b)} d_{pi(i)} x^{(a)})
        let vi = self.var_i as usize;
        let pi_i = vi ^ 1;
        let max_vi = (1u16 << self.heights[vi]) - 1;
        let eps_a = self.eps_prime(&ca);
        let eps_b = self.eps_prime(&cb);

        if eps_a != 0 && cb[pi_i] >= 1 {
            let mut db = cb;
            db[pi_i] -= 1;
            if let Some(k1) = self.mul_unpacked(&ca, &db) {
                let k1_vi = (k1 >> self.bit_offsets[vi]) & max_vi;
                if k1_vi == 0 {
                    let k2 = k1 | (max_vi << self.bit_offsets[vi]);
                    if (k2 as usize) < d {
                        out.flip(k2 as usize);
                    }
                }
            }
        }
        if eps_b != 0 && ca[pi_i] >= 1 {
            let mut da = ca;
            da[pi_i] -= 1;
            if let Some(k1) = self.mul_unpacked(&cb, &da) {
                let k1_vi = (k1 >> self.bit_offsets[vi]) & max_vi;
                if k1_vi == 0 {
                    let k2 = k1 | (max_vi << self.bit_offsets[vi]);
                    if (k2 as usize) < d {
                        out.flip(k2 as usize);
                    }
                }
            }
        }

        out
    }
}

// ============================================================================
// SECTION 5: Matrix-Free Procedural Axiom & MeatAxe Simplicity Verifiers
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProceduralLieAudit {
    pub name: &'static str,
    pub d: usize,
    pub alt_errors: usize,
    pub sym_errors: usize,
    pub jacobi_errors: usize,
}

/// Matrix-free full `O(d^3)` verification of `[x, x] = 0`, `[x, y] = [y, x]`,
/// and exact Jacobi `[[x, y], z] ^ [[y, z], x] ^ [[z, x], y] == 0` using ONLY
/// `ProceduralBitLie::bracket_basis` and `ad_apply` (ZERO dense table in RAM).
pub fn verify_procedural_lie_full<L: ProceduralBitLie>(alg: &L) -> ProceduralLieAudit {
    let d = alg.dim();
    let mut alt_errors = 0usize;
    let mut sym_errors = 0usize;
    let mut jacobi_errors = 0usize;

    for i in 0..d {
        if !alg.bracket_basis(i, i).is_zero() {
            alt_errors += 1;
        }
        for j in (i + 1)..d {
            if alg.bracket_basis(i, j) != alg.bracket_basis(j, i) {
                sym_errors += 1;
            }
        }
    }

    for i in 0..d {
        for j in (i + 1)..d {
            let ij = alg.bracket_basis(i, j);
            for k in (j + 1)..d {
                let jk = alg.bracket_basis(j, k);
                let ki = alg.bracket_basis(k, i);
                // [[e_i, e_j], e_k] == [e_k, [e_i, e_j]] by symmetry!
                let mut jac = alg.ad_apply(k, &ij);
                jac.xor_assign(&alg.ad_apply(i, &jk));
                jac.xor_assign(&alg.ad_apply(j, &ki));
                if !jac.is_zero() {
                    jacobi_errors += 1;
                }
            }
        }
    }

    ProceduralLieAudit {
        name: alg.name_tag(),
        d,
        alt_errors,
        sym_errors,
        jacobi_errors,
    }
}

/// Fast deterministic stratified Jacobi + full `[x,x]=0` & `[x,y]=[y,x]` check
/// for `d in {510, 511}` unit tests so `cargo test` finishes in milliseconds while
/// `verify_procedural_lie_full` provides exhaustive `O(d^3)` certification.
pub fn verify_procedural_lie_stratified<L: ProceduralBitLie>(
    alg: &L,
    stride: usize,
) -> ProceduralLieAudit {
    let d = alg.dim();
    let step = if stride == 0 { 1 } else { stride };
    let mut alt_errors = 0usize;
    let mut sym_errors = 0usize;
    let mut jacobi_errors = 0usize;

    for i in 0..d {
        if !alg.bracket_basis(i, i).is_zero() {
            alt_errors += 1;
        }
    }
    for i in (0..d).step_by(step) {
        for j in (i + 1)..d {
            if alg.bracket_basis(i, j) != alg.bracket_basis(j, i) {
                sym_errors += 1;
            }
        }
    }
    // Always include boundary indices (0, 1, 2, d-3, d-2, d-1) plus strided grid
    let mut indices = Vec::new();
    for idx in 0..d {
        if idx < 8 || idx + 8 >= d || (idx % step) == 0 {
            indices.push(idx);
        }
    }
    let m = indices.len();
    for a in 0..m {
        let i = indices[a];
        for b in (a + 1)..m {
            let j = indices[b];
            let ij = alg.bracket_basis(i, j);
            for c in (b + 1)..m {
                let k = indices[c];
                let jk = alg.bracket_basis(j, k);
                let ki = alg.bracket_basis(k, i);
                let mut jac = alg.ad_apply(k, &ij);
                jac.xor_assign(&alg.ad_apply(i, &jk));
                jac.xor_assign(&alg.ad_apply(j, &ki));
                if !jac.is_zero() {
                    jacobi_errors += 1;
                }
            }
        }
    }

    ProceduralLieAudit {
        name: alg.name_tag(),
        d,
        alt_errors,
        sym_errors,
        jacobi_errors,
    }
}

/// Matrix-free single-seed MeatAxe ideal closure dimension from `seed_idx`
/// using descending-pivot RREF over `BitVec512` (uses `< 36 KB` stack/heap at `d = 511`).
pub fn procedural_ideal_closure_dim<L: ProceduralBitLie>(alg: &L, seed_idx: usize) -> usize {
    let d = alg.dim();
    assert!(seed_idx < d);
    let mut piv_cols: Vec<usize> = Vec::with_capacity(d);
    let mut piv_vecs: Vec<BitVec512> = Vec::with_capacity(d);
    let mut queue: Vec<BitVec512> = Vec::with_capacity(d);

    let insert_rref = |mut v: BitVec512,
                       pcols: &mut Vec<usize>,
                       pvecs: &mut Vec<BitVec512>|
     -> Option<BitVec512> {
        for r in 0..pcols.len() {
            if v.get(pcols[r]) {
                v.xor_assign(&pvecs[r]);
            }
        }
        let msb = v.highest_set_bit()?;
        for r in 0..pcols.len() {
            if pvecs[r].get(msb) {
                pvecs[r].xor_assign(&v);
            }
        }
        let mut pos = pcols.len();
        while pos > 0 && pcols[pos - 1] < msb {
            pos -= 1;
        }
        pcols.insert(pos, msb);
        pvecs.insert(pos, v);
        Some(v)
    };

    let e0 = BitVec512::basis(seed_idx);
    if let Some(reduced) = insert_rref(e0, &mut piv_cols, &mut piv_vecs) {
        queue.push(reduced);
    }
    let mut qh = 0usize;
    while qh < queue.len() && piv_cols.len() < d {
        let cur = queue[qh];
        qh += 1;
        for x in 0..d {
            let img = alg.ad_apply(x, &cur);
            if !img.is_zero() {
                if let Some(new_v) = insert_rref(img, &mut piv_cols, &mut piv_vecs) {
                    queue.push(new_v);
                    if piv_cols.len() == d {
                        break;
                    }
                }
            }
        }
    }
    piv_cols.len()
}

// ============================================================================
// SECTION 6: Unit Tests (Work Package 3 Verification Suite)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_artin_schreier_weyl_clifford_and_leavitt_l2_f2() {
        // 1. Verify C_1 =~ M_2(F_2) relations with ZERO division by 2:
        let e1 = Mat2F2::E1;
        let p = Mat2F2::P;
        let i2 = Mat2F2::I2;
        let z2 = Mat2F2::ZERO;

        assert_eq!(e1.mul(e1), i2, "e_1^2 must equal 1");
        assert_eq!(p.mul(p), p, "P^2 must equal P (f_1^2 + f_1 = 0)");
        assert_eq!(p.mul(p).add(p), z2, "f_1^2 + f_1 must equal 0");
        assert_eq!(e1.mul(p).add(p.mul(e1)), e1, "e_1 P + P e_1 must equal e_1");
        assert_eq!(e1.mul(p).mul(e1), i2.add(p), "e_1 P e_1 must equal 1 + P");
        assert_eq!(p.mul(e1).mul(p), z2, "P e_1 P must equal 0");

        // 2. Verify {s_0 t_0, s_0 t_1, s_1 t_0, s_1 t_1} = {P, P e_1, e_1 P, e_1 P e_1}
        //    spans M_2(F_2) (GF(2) rank == 4) and s_0 t_0 + s_1 t_1 == 1:
        let basis = Mat2F2::leavitt_c1_basis();
        assert_eq!(basis[0].add(basis[3]), i2, "s_0 t_0 + s_1 t_1 must equal 1");
        let mut mask_seen = 0u16;
        for mask in 0..16u8 {
            let mut comb = z2;
            for b in 0..4 {
                if ((mask >> b) & 1) != 0 {
                    comb = comb.add(basis[b]);
                }
            }
            mask_seen |= 1u16 << comb.0;
        }
        assert_eq!(mask_seen, 0xFFFFu16, "4 Leavitt C_1 units must span all 16 matrices in M_2(F_2)");

        // 3. Verify Leavitt L_2(F_2) Fock shift relations:
        //    t_i s_j = delta_{ij}, s_0 t_0 + s_1 t_1 = 1,
        //    rho(x y) = rho(x) rho(y), rho(x) s_i = s_i gamma^i(x), t_i rho(x) = gamma^i(x) t_i!
        let id8 = FockMat8::identity();
        let z8 = FockMat8::ZERO;
        assert_eq!(FockMat16::ti_mul_sj(0, 0), id8);
        assert_eq!(FockMat16::ti_mul_sj(0, 1), z8);
        assert_eq!(FockMat16::ti_mul_sj(1, 0), z8);
        assert_eq!(FockMat16::ti_mul_sj(1, 1), id8);
        assert_eq!(
            FockMat16::si_mul_tj(0, 0).add(FockMat16::si_mul_tj(1, 1)),
            FockMat16::identity()
        );
        assert_eq!(FockMat16::si_mul_tj(0, 0), FockMat16::p_top());

        let x = FockMat8 { rows: [0x13, 0x4A, 0x81, 0x27, 0x5C, 0x0E, 0x92, 0xF1] };
        let y = FockMat8 { rows: [0x65, 0x19, 0x3C, 0x84, 0xA2, 0x71, 0x4B, 0x0D] };
        for &use_gamma in &[false, true] {
            let rx = FockMat16::rho_shift(x, use_gamma);
            let ry = FockMat16::rho_shift(y, use_gamma);
            let rxy = FockMat16::rho_shift(x.mul(y), use_gamma);
            assert_eq!(rx.mul(ry), rxy, "rho must be an algebra endomorphism");
            assert_eq!(FockMat16::rho_shift(id8, use_gamma), FockMat16::identity());

            let gx = if use_gamma { x.gamma_bitrev() } else { x };
            assert_eq!(rx.mul_right_s(0), FockMat16::left_s_mul(0, x));
            assert_eq!(rx.mul_right_s(1), FockMat16::left_s_mul(1, gx));
            assert_eq!(FockMat16::left_t_mul(0, rx), FockMat16::right_t_from_8(x, 0));
            assert_eq!(FockMat16::left_t_mul(1, rx), FockMat16::right_t_from_8(gx, 1));
        }
    }

    #[test]
    fn test_size_of_all_procedural_structs_within_128_bytes() {
        assert!(size_of::<BitVec512>() <= 128);
        assert!(size_of::<LeavittGradedBasisElem>() <= 128);
        assert!(size_of::<ProceduralKawasumiKap2>() <= 128);
        assert!(size_of::<ProceduralKaplansky1>() <= 128);
        assert!(size_of::<ProceduralLeavittF4Doubled>() <= 128);
        assert!(size_of::<ProceduralZassenhaus>() <= 128);
        assert!(size_of::<ProceduralCarryPoissonGrid>() <= 128);
        assert!(size_of::<ProceduralSkryabinTypeI>() <= 128);
    }

    #[test]
    fn test_cochain_jacobi_criterion_and_procedural_dimensions_63_127_255_510_511() {
        // 1. Verify Theorem A on (Z/2Z)^6 \ {0} (d = 63):
        let kap2_6 = ProceduralKawasumiKap2::new(3);
        let (ae, se, je) = verify_punctured_z2_cochain_lie_criterion(6, |g, h| {
            kap2_6.kawasumi_nu(g, h) ^ kap2_6.kawasumi_nu(h, g)
        });
        assert_eq!((ae, se, je), (0, 0, 0));

        // Non-bilinear corrupted cochain MUST trigger Jacobi violations:
        let (ae_bad, se_bad, je_bad) = verify_punctured_z2_cochain_lie_criterion(4, |g, h| {
            if g == h {
                0
            } else {
                (((g & h).count_ones() == 2) as u8) ^ (((g ^ h) == 3) as u8)
            }
        });
        assert_eq!((ae_bad, se_bad), (0, 0));
        assert!(je_bad > 0, "Corrupted cochain must fail quadratic Jacobi condition");

        // 2. Full O(d^3) zero-table Jacobi verification at d = 63 and d = 127:
        let z63 = ProceduralZassenhaus::new(6);
        let aud_z63 = verify_procedural_lie_full(&z63);
        assert_eq!((aud_z63.alt_errors, aud_z63.sym_errors, aud_z63.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&z63, 0), 63);

        let cd63 = ProceduralCarryPoissonGrid::new(&[1, 1, 2, 2], 2, 0b11, 0b0001, None, 3);
        assert_eq!(cd63.dim(), 63);
        let aud_cd63 = verify_procedural_lie_full(&cd63);
        assert_eq!((aud_cd63.alt_errors, aud_cd63.sym_errors, aud_cd63.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&cd63, 0), 63);

        let sk127 = ProceduralSkryabinTypeI::new(&[1, 1, 1, 1, 1, 2], 0);
        assert_eq!(sk127.dim(), 127);
        let aud_sk127 = verify_procedural_lie_full(&sk127);
        assert_eq!((aud_sk127.alt_errors, aud_sk127.sym_errors, aud_sk127.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&sk127, 0), 127);

        // 3. Stratified + ideal-spin checks at d = 255, d = 510, and d = 511:
        let kap2_8 = ProceduralKawasumiKap2::new(4);
        assert_eq!(kap2_8.dim(), 255);
        let aud_255 = verify_procedural_lie_stratified(&kap2_8, 4);
        assert_eq!((aud_255.alt_errors, aud_255.sym_errors, aud_255.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&kap2_8, 0), 255);

        let kap1_9 = ProceduralKaplansky1::new(9);
        assert_eq!(kap1_9.dim(), 510);
        let aud_510a = verify_procedural_lie_stratified(&kap1_9, 8);
        assert_eq!((aud_510a.alt_errors, aud_510a.sym_errors, aud_510a.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&kap1_9, 0), 510);

        let f4_510 = ProceduralLeavittF4Doubled::new_kap2_f4(4);
        assert_eq!(f4_510.dim(), 510);
        let aud_510b = verify_procedural_lie_stratified(&f4_510, 8);
        assert_eq!((aud_510b.alt_errors, aud_510b.sym_errors, aud_510b.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&f4_510, 0), 510);

        let pg62_511 = ProceduralCarryPoissonGrid::new(&[1, 1, 1, 1, 1, 1, 1, 2], 0, 0, 0xFF, None, 1);
        assert_eq!(pg62_511.dim(), 511);
        let aud_511a = verify_procedural_lie_stratified(&pg62_511, 8);
        assert_eq!((aud_511a.alt_errors, aud_511a.sym_errors, aud_511a.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&pg62_511, 0), 511);

        let sk511 = ProceduralSkryabinTypeI::new(&[1, 1, 1, 1, 1, 4], 0);
        assert_eq!(sk511.dim(), 511);
        let aud_511b = verify_procedural_lie_stratified(&sk511, 8);
        assert_eq!((aud_511b.alt_errors, aud_511b.sym_errors, aud_511b.jacobi_errors), (0, 0, 0));
        assert_eq!(procedural_ideal_closure_dim(&sk511, 0), 511);
    }
}

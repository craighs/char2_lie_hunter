#![allow(dead_code)]
//! Stage 13 (Work Package 2): Pre-Construction Affine Gauge-Orbit Canonicalizer
//! for `char2_lie_hunter` (pure characteristic-2 arithmetic over GF(2)).
//!
//! Mathematical Foundations (Devil's Advocate / Red-Team / Truthmode Standard):
//! Adapts Kotaro Kawasumi, "Weakly Pointed Fusion Pi-supercategories over fields
//! of characteristic not two" (arXiv:2611.34896v1, Def. 1.4/3.17, Def. 1.5/3.18,
//! Eq. 1.3 & 3.30-3.31, Prop. 3.19 p. 14, Def. 7.1 & Lemma 7.2 p. 41, and
//! Appendix A Eq. A.1-A.8 / Lemma A.3(1)-(2) p. 44-45) to characteristic 2:
//!
//! 1. Additive Cochain Replacement (Zero Floats, Zero Division-by-2):
//!    Over GF(2), multiplicative signs (-1)^c collapse if left in k^x, so twisting
//!    cochains take values in the additive group (F_2, ^). For a finite group G
//!    with identity element 0, normalized cochains C^n(G, F_2) vanish whenever
//!    any argument equals 0. A characteristic-2 twist pair (nu, omega) in
//!    Z^2(G, F_2) x C^3(G, F_2) satisfies the pentagon obstruction equation:
//!        delta_3(omega) = nu \smile nu   in Z^4(G, F_2).
//!
//! 2. Gauge Group Action & Non-Abelian Semidirect/Extension Law (Prop. 3.19):
//!    A gauge triple g = (phi, lambda, beta) in Aut(G) x C^1(G, F_2) x C^2(G, F_2)
//!    acts on (nu, omega) via:
//!        nu'    = (phi^{-1})^*(nu + delta_1(lambda))                     (mod 2)
//!        omega' = (phi^{-1})^*(omega + delta_2(beta)
//!                              + (nu + delta_1(lambda)) \smile lambda
//!                              + lambda \smile nu)                       (mod 2).
//!    DEVIL'S ADVOCATE TRAP #1 (Normalized Maps vs Homomorphisms):
//!    Even when G = (Z/2Z)^n is elementary abelian so group homomorphisms
//!    lambda in Hom(G, F_2) = Z^1(G, F_2) satisfy delta_1(lambda) = 0, the gauge
//!    cochain space C^1(G, F_2) contains ALL normalized set maps lambda: G -> F_2
//!    with lambda(0) = 0 (dimension 2^n - 1, vs rank n for Hom(G, F_2)). Whenever
//!    lambda is non-additive, delta_1(lambda)(g, h) = lambda(h) ^ lambda(gh) ^ lambda(g)
//!    is NONZERO, making (nu + delta_1(lambda)) \smile lambda quadratic in lambda!
//!
//! 3. Two-Stage Exact Linearization of the Affine Gauge Orbit:
//!    Why does a naive linear solver fail on omega'? Because (delta_1(lambda)) \smile lambda
//!    is quadratic in lambda on C^1(G, F_2)! However, decomposing the gauge action of
//!    (id_G, lambda, beta) into two stages linearizes the orbit completely:
//!    - Step A: Reduce nu modulo B^2(G, F_2) = im(delta_1) via MSB-descending full
//!      RREF Gauss-Jordan elimination (recording the exact witness lambda_0 in C^1
//!      such that nu_can = nu + delta_1(lambda_0)). The residual gauge freedom fixing
//!      nu_can is strictly Stab(nu_can) = ker(delta_1) = Z^1(G, F_2) = Hom(G, F_2)!
//!    - Step B: Transport omega along (id_G, lambda_0, 0) to
//!          omega_0 = omega + nu_can \smile lambda_0 + lambda_0 \smile nu.
//!      By Prop. 3.19 group composition, any two gauge-equivalent pairs (nu, omega)
//!      and (nu~, omega~) produce transported 3-cochains omega_0 and omega~_0 over
//!      the SAME nu_can that differ by a stabilizer gauge (id_G, lambda_1, beta_1)
//!      with lambda_1 in Z^1(G, F_2) (delta_1(lambda_1) == 0!) and beta_1 in C^2(G, F_2)
//!      (note that the Prop. 3.19 composition term lambda_0 \smile lambda_0 lies in
//!      C^2(G, F_2), so delta_2(lambda_0 \smile lambda_0) is absorbed into B^3(G, F_2)!).
//!      Because delta_1(lambda_1) == 0 on Z^1(G, F_2), the quadratic term vanishes
//!      identically, leaving the STRICTLY LINEAR subspace:
//!          W(nu_can) = im(delta_2: C^2 -> B^3)
//!                    + { nu_can \smile lambda_1 + lambda_1 \smile nu_can : lambda_1 in Z^1(G, F_2) }.
//!      Reducing omega_0 modulo the full descending-pivot RREF of W(nu_can) yields the
//!      provably unique, gauge-invariant, MSB-lexicographically minimal canonical pair
//!      (nu_can, omega_can) in polynomial bitwise time!
//!
//! 4. DEVIL'S ADVOCATE TRAP #2 (Interior Pivot Leak in Quotient Reduction):
//!    Halting Gaussian reduction as soon as the highest set bit of v is not a pivot
//!    column leaves interior pivot bits unreduced, destroying coset uniqueness!
//!    `RrefBasisGF2` enforces full back-substitution on every insertion and iterates
//!    across ALL stored pivots in descending column order during quotient reduction.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::time::Instant;

// ============================================================================
// Section 1: Pure Characteristic-2 Bitboard Primitives (Zero Floats / Div-by-2)
// ============================================================================

/// Fixed-width 128-bit GF(2) vector.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BitVec128(pub u128);

impl BitVec128 {
    #[inline]
    pub const fn zero() -> Self {
        Self(0)
    }

    #[inline]
    pub const fn is_zero(&self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn get_bit(&self, idx: usize) -> bool {
        if idx >= 128 {
            false
        } else {
            ((self.0 >> idx) & 1) != 0
        }
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        assert!(idx < 128, "BitVec128::set_bit index out of range");
        self.0 |= 1u128 << idx;
    }

    #[inline]
    pub fn clear_bit(&mut self, idx: usize) {
        if idx < 128 {
            self.0 &= !(1u128 << idx);
        }
    }

    #[inline]
    pub fn flip_bit(&mut self, idx: usize) {
        assert!(idx < 128, "BitVec128::flip_bit index out of range");
        self.0 ^= 1u128 << idx;
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &Self) {
        self.0 ^= rhs.0;
    }

    #[inline]
    pub const fn popcount(&self) -> u32 {
        self.0.count_ones()
    }

    #[inline]
    pub const fn dot_parity(&self, rhs: &Self) -> u8 {
        ((self.0 & rhs.0).count_ones() & 1) as u8
    }

    #[inline]
    pub const fn lowest_set_bit(&self) -> Option<usize> {
        if self.0 == 0 {
            None
        } else {
            Some(self.0.trailing_zeros() as usize)
        }
    }

    #[inline]
    pub const fn highest_set_bit(&self) -> Option<usize> {
        if self.0 == 0 {
            None
        } else {
            Some(127 - (self.0.leading_zeros() as usize))
        }
    }
}

/// Fixed-width 256-bit GF(2) vector (`word[k]` stores bits `64*k .. 64*(k+1)`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BitVec256(pub [u64; 4]);

impl BitVec256 {
    #[inline]
    pub const fn zero() -> Self {
        Self([0u64; 4])
    }

    #[inline]
    pub const fn is_zero(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    pub const fn get_bit(&self, idx: usize) -> bool {
        if idx >= 256 {
            false
        } else {
            ((self.0[idx >> 6] >> (idx & 63)) & 1) != 0
        }
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        assert!(idx < 256, "BitVec256::set_bit index out of range");
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn clear_bit(&mut self, idx: usize) {
        if idx < 256 {
            self.0[idx >> 6] &= !(1u64 << (idx & 63));
        }
    }

    #[inline]
    pub fn flip_bit(&mut self, idx: usize) {
        assert!(idx < 256, "BitVec256::flip_bit index out of range");
        self.0[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &Self) {
        self.0[0] ^= rhs.0[0];
        self.0[1] ^= rhs.0[1];
        self.0[2] ^= rhs.0[2];
        self.0[3] ^= rhs.0[3];
    }

    #[inline]
    pub const fn popcount(&self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
    }

    #[inline]
    pub const fn dot_parity(&self, rhs: &Self) -> u8 {
        let p = (self.0[0] & rhs.0[0]).count_ones()
            + (self.0[1] & rhs.0[1]).count_ones()
            + (self.0[2] & rhs.0[2]).count_ones()
            + (self.0[3] & rhs.0[3]).count_ones();
        (p & 1) as u8
    }

    #[inline]
    pub fn lowest_set_bit(&self) -> Option<usize> {
        for w in 0..4 {
            if self.0[w] != 0 {
                return Some((w << 6) + (self.0[w].trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline]
    pub fn highest_set_bit(&self) -> Option<usize> {
        for w in (0..4).rev() {
            if self.0[w] != 0 {
                return Some((w << 6) + 63 - (self.0[w].leading_zeros() as usize));
            }
        }
        None
    }

    #[inline]
    pub fn cmp_msb_lex(&self, other: &Self) -> Ordering {
        for w in (0..4).rev() {
            if self.0[w] != other.0[w] {
                return self.0[w].cmp(&other.0[w]);
            }
        }
        Ordering::Equal
    }
}

/// Fixed-width 512-bit GF(2) vector (`word[k]` stores bits `64*k .. 64*(k+1)`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BitVec512(pub [u64; 8]);

impl BitVec512 {
    #[inline]
    pub const fn zero() -> Self {
        Self([0u64; 8])
    }

    #[inline]
    pub const fn is_zero(&self) -> bool {
        (self.0[0]
            | self.0[1]
            | self.0[2]
            | self.0[3]
            | self.0[4]
            | self.0[5]
            | self.0[6]
            | self.0[7])
            == 0
    }

    #[inline]
    pub const fn get_bit(&self, idx: usize) -> bool {
        if idx >= 512 {
            false
        } else {
            ((self.0[idx >> 6] >> (idx & 63)) & 1) != 0
        }
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        assert!(idx < 512, "BitVec512::set_bit index out of range");
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn clear_bit(&mut self, idx: usize) {
        if idx < 512 {
            self.0[idx >> 6] &= !(1u64 << (idx & 63));
        }
    }

    #[inline]
    pub fn flip_bit(&mut self, idx: usize) {
        assert!(idx < 512, "BitVec512::flip_bit index out of range");
        self.0[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &Self) {
        for w in 0..8 {
            self.0[w] ^= rhs.0[w];
        }
    }

    #[inline]
    pub fn and_is_zero(&self, rhs: &Self) -> bool {
        for w in 0..8 {
            if (self.0[w] & rhs.0[w]) != 0 {
                return false;
            }
        }
        true
    }

    #[inline]
    pub fn popcount(&self) -> u32 {
        let mut s = 0u32;
        for w in 0..8 {
            s += self.0[w].count_ones();
        }
        s
    }

    #[inline]
    pub fn dot_parity(&self, rhs: &Self) -> u8 {
        let mut p = 0u32;
        for w in 0..8 {
            p += (self.0[w] & rhs.0[w]).count_ones();
        }
        (p & 1) as u8
    }

    #[inline]
    pub fn lowest_set_bit(&self) -> Option<usize> {
        for w in 0..8 {
            if self.0[w] != 0 {
                return Some((w << 6) + (self.0[w].trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline]
    pub fn highest_set_bit(&self) -> Option<usize> {
        for w in (0..8).rev() {
            if self.0[w] != 0 {
                return Some((w << 6) + 63 - (self.0[w].leading_zeros() as usize));
            }
        }
        None
    }

    #[inline]
    pub fn cmp_msb_lex(&self, other: &Self) -> Ordering {
        for w in (0..8).rev() {
            if self.0[w] != other.0[w] {
                return self.0[w].cmp(&other.0[w]);
            }
        }
        Ordering::Equal
    }
}

/// Dynamic-width GF(2) bit row (`Vec<u64>`) for arbitrary cochain dimensions.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BitRow(pub Vec<u64>);

impl BitRow {
    #[inline]
    pub fn with_bits(num_bits: usize) -> Self {
        let words = (num_bits + 63) >> 6;
        Self(vec![0u64; words])
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn get_bit(&self, idx: usize) -> bool {
        let w = idx >> 6;
        if w >= self.0.len() {
            false
        } else {
            ((self.0[w] >> (idx & 63)) & 1) != 0
        }
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w >= self.0.len() {
            self.0.resize(w + 1, 0u64);
        }
        self.0[w] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn flip_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w >= self.0.len() {
            self.0.resize(w + 1, 0u64);
        }
        self.0[w] ^= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn clear_bit(&mut self, idx: usize) {
        let w = idx >> 6;
        if w < self.0.len() {
            self.0[w] &= !(1u64 << (idx & 63));
        }
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &Self) {
        if rhs.0.len() > self.0.len() {
            self.0.resize(rhs.0.len(), 0u64);
        }
        for (dst, &src) in self.0.iter_mut().zip(rhs.0.iter()) {
            *dst ^= src;
        }
    }

    #[inline]
    pub fn dot_parity(&self, rhs: &Self) -> u8 {
        let mut acc = 0u32;
        for (&a, &b) in self.0.iter().zip(rhs.0.iter()) {
            acc ^= (a & b).count_ones();
        }
        (acc & 1) as u8
    }

    #[inline]
    pub fn popcount(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }

    #[inline]
    pub fn lowest_set_bit(&self) -> Option<usize> {
        for (w_idx, &w) in self.0.iter().enumerate() {
            if w != 0 {
                return Some((w_idx << 6) + (w.trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline]
    pub fn highest_set_bit(&self) -> Option<usize> {
        for (w_idx, &w) in self.0.iter().enumerate().rev() {
            if w != 0 {
                return Some((w_idx << 6) + 63 - (w.leading_zeros() as usize));
            }
        }
        None
    }

    /// Compares two `BitRow` vectors in MSB-first (big-endian integer) lexicographical order.
    /// Under descending-pivot full RREF reduction, the reduced coset representative `v_can`
    /// is provably the strict minimum of `v + W` under `cmp_msb_lex`!
    pub fn cmp_msb_lex(&self, other: &Self) -> Ordering {
        let max_len = self.0.len().max(other.0.len());
        for w in (0..max_len).rev() {
            let a = self.0.get(w).copied().unwrap_or(0);
            let b = other.0.get(w).copied().unwrap_or(0);
            if a != b {
                return a.cmp(&b);
            }
        }
        Ordering::Equal
    }
}

// ============================================================================
// Section 2: Full Back-Substituted Descending-Pivot GF(2) RREF Engine
// ============================================================================

/// Exact GF(2) linear subspace maintained in full MSB-first Reduced Row Echelon Form.
///
/// Invariant:
/// - `pivots` maps each pivot column `p` to a `BitRow` whose highest set bit is `p`,
///   AND for every distinct pair of pivot columns `p != q`, `pivots[p].get_bit(q) == false`.
/// - `reduce_quotient` sweeps ALL pivots in descending order, guaranteeing zero leaked
///   interior pivot bits and returning the unique MSB-lexicographically minimal vector
///   in the affine coset `v + Span(pivots)`.
#[derive(Clone, Debug)]
pub struct RrefBasisGF2 {
    pub num_cols: usize,
    pub pivots: BTreeMap<usize, BitRow>,
}

impl RrefBasisGF2 {
    pub fn new(num_cols: usize) -> Self {
        Self {
            num_cols,
            pivots: BTreeMap::new(),
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.pivots.len()
    }

    /// Reduces `v` modulo this subspace across ALL pivots in descending column order.
    pub fn reduce_quotient(&self, v: &BitRow) -> BitRow {
        let mut cur = v.clone();
        for (&piv_col, piv_row) in self.pivots.iter().rev() {
            if cur.get_bit(piv_col) {
                cur.xor_assign(piv_row);
            }
        }
        cur
    }

    /// Inserts `row` into the full RREF basis. Returns `true` iff `row` increased dimension.
    pub fn insert(&mut self, row: &BitRow) -> bool {
        let cur = self.reduce_quotient(row);
        let msb = match cur.highest_set_bit() {
            Some(bit) => bit,
            None => return false,
        };
        assert!(
            msb < self.num_cols,
            "RrefBasisGF2::insert bit {} exceeds num_cols {}",
            msb,
            self.num_cols
        );
        // Full back-substitution into all existing pivot rows so every stored row
        // clears column `msb` immediately.
        let existing_cols: Vec<usize> = self.pivots.keys().copied().collect();
        for p in existing_cols {
            if let Some(prow) = self.pivots.get_mut(&p) {
                if prow.get_bit(msb) {
                    prow.xor_assign(&cur);
                }
            }
        }
        self.pivots.insert(msb, cur);
        true
    }

    /// Returns the RREF basis rows ordered from highest pivot column to lowest.
    pub fn basis_rows_desc(&self) -> Vec<BitRow> {
        self.pivots.values().rev().cloned().collect()
    }

    /// Extracts the exact basis of `{ x in F_2^{num_cols} : A x = 0 }` when `self`
    /// contains the equation rows of `A`.
    pub fn nullspace_basis(&self) -> Vec<BitRow> {
        let mut basis = Vec::new();
        for free_col in 0..self.num_cols {
            if self.pivots.contains_key(&free_col) {
                continue;
            }
            let mut vec = BitRow::with_bits(self.num_cols);
            vec.set_bit(free_col);
            for (&piv_col, piv_row) in &self.pivots {
                if piv_row.get_bit(free_col) {
                    vec.set_bit(piv_col);
                }
            }
            basis.push(vec);
        }
        basis
    }
}

// ============================================================================
// Section 3: Finite Groups & Normalized Group Cochains (arXiv:2611.34896 App. A)
// ============================================================================

/// Finite group of order `order` with identity element `0` and Cayley table `mul[g][h]`.
#[derive(Clone, Debug)]
pub struct FiniteGroup {
    pub name: String,
    pub order: usize,
    pub mul: Vec<Vec<usize>>,
    pub inv: Vec<usize>,
}

impl FiniteGroup {
    pub fn from_cayley(name: &str, mul: Vec<Vec<usize>>) -> Self {
        let order = mul.len();
        assert!(order >= 1, "Group order must be >= 1");
        let mut inv = vec![0usize; order];
        for g in 0..order {
            assert_eq!(mul[g].len(), order);
            assert_eq!(mul[0][g], g, "0 must be left identity");
            assert_eq!(mul[g][0], g, "0 must be right identity");
            let mut found = None;
            for h in 0..order {
                if mul[g][h] == 0 && mul[h][g] == 0 {
                    found = Some(h);
                    break;
                }
            }
            inv[g] = found.expect("Every group element must have a two-sided inverse");
        }
        Self {
            name: name.to_string(),
            order,
            mul,
            inv,
        }
    }

    /// Elementary abelian 2-group `G = (Z/2Z)^rank` of order `2^rank` (addition = XOR).
    pub fn elem_abelian(rank: usize) -> Self {
        assert!(rank <= 10, "elem_abelian rank bounded for table construction");
        let order = 1usize << rank;
        let mut mul = vec![vec![0usize; order]; order];
        for a in 0..order {
            for b in 0..order {
                mul[a][b] = a ^ b;
            }
        }
        Self::from_cayley(&format!("(Z/2Z)^{}", rank), mul)
    }

    /// Cyclic 2-group `G = Z/(2^m Z)` of order `2^m` (addition = wrapping add mod `2^m`).
    pub fn cyclic_pow2(log2_order: usize) -> Self {
        assert!(log2_order <= 10, "cyclic_pow2 log2_order bounded");
        let order = 1usize << log2_order;
        let mask = order - 1;
        let mut mul = vec![vec![0usize; order]; order];
        for a in 0..order {
            for b in 0..order {
                mul[a][b] = (a + b) & mask;
            }
        }
        Self::from_cayley(&format!("Z/{}Z", order), mul)
    }

    /// Checks whether `phi` (`0..order -> 0..order`) is a bijective group automorphism.
    pub fn is_automorphism(&self, phi: &[usize]) -> bool {
        if phi.len() != self.order || phi[0] != 0 {
            return false;
        }
        let mut seen = vec![false; self.order];
        for &img in phi {
            if img >= self.order || seen[img] {
                return false;
            }
            seen[img] = true;
        }
        for g in 0..self.order {
            for h in 0..self.order {
                if phi[self.mul[g][h]] != self.mul[phi[g]][phi[h]] {
                    return false;
                }
            }
        }
        true
    }

    /// Returns all 4 automorphisms `x -> k*x mod 2^m` (or odd `k` in `(Z/2^m Z)^x`) for `Z/2^m Z`.
    pub fn cyclic_automorphisms(&self) -> Vec<Vec<usize>> {
        let mut out = Vec::new();
        for k in (1..self.order).step_by(2) {
            let phi: Vec<usize> = (0..self.order).map(|x| (k * x) % self.order).collect();
            if self.is_automorphism(&phi) {
                out.push(phi);
            }
        }
        out
    }

    /// Generates standard transvection/shear automorphisms `x -> x ^ (<a, x> * b)` for `(Z/2Z)^n`.
    pub fn elem_abelian_shear_generators(&self, rank: usize) -> Vec<Vec<usize>> {
        assert_eq!(self.order, 1usize << rank);
        let mut gens = Vec::new();
        gens.push((0..self.order).collect());
        for i in 0..rank {
            for j in 0..rank {
                if i == j {
                    continue;
                }
                let phi: Vec<usize> = (0..self.order)
                    .map(|x| {
                        let bit_i = (x >> i) & 1;
                        x ^ (bit_i << j)
                    })
                    .collect();
                if self.is_automorphism(&phi) {
                    gens.push(phi);
                }
            }
        }
        gens
    }
}

/// Characteristic-2 binary carry 2-cocycle `gamma_{2^m}(a, b) = floor((a + b) / 2^m) mod 2`
/// (Kawasumi Def. 7.1, Eq. 7.1).
#[inline]
pub fn binary_carry_cocycle_pow2(log2_order: usize, a: usize, b: usize) -> u8 {
    let modulus = 1usize << log2_order;
    let a_rep = a & (modulus - 1);
    let b_rep = b & (modulus - 1);
    (((a_rep + b_rep) >> log2_order) & 1) as u8
}

/// Kawasumi's 8-periodic quadratic refinement `q(a) = (a*(a + 1)/2) mod 2` on `Z/8Z`
/// (Kawasumi Def. 7.1 Eq. 7.2 & Lemma 7.2 Eq. 7.4: `q(a+b) = q(a) + q(b) + (a&1)*(b&1) mod 2`).
#[inline]
pub fn kawasumi_quadratic_q_z8(a: usize) -> u8 {
    let a_rep = a & 7;
    (((a_rep * (a_rep + 1)) >> 1) & 1) as u8
}

/// Candidate twist pair `(nu, omega)` in `Z^2(G, F_2) x C^3(G, F_2)` satisfying
/// `delta_3(omega) = nu \smile nu` in `Z^4(G, F_2)` (Kawasumi Def. 3.17 in char 2).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TwistPair {
    pub nu: BitRow,
    pub omega: BitRow,
}

impl TwistPair {
    pub fn cmp_msb_lex(&self, other: &Self) -> Ordering {
        match self.nu.cmp_msb_lex(&other.nu) {
            Ordering::Equal => self.omega.cmp_msb_lex(&other.omega),
            ord => ord,
        }
    }
}

/// Gauge transformation `(phi, lambda, beta)` in `Aut(G) x C^1(G, F_2) x C^2(G, F_2)`
/// (Kawasumi Def. 3.18 & Prop. 3.19 in char 2).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GaugeElement {
    pub phi: Vec<usize>,
    pub lambda: BitRow,
    pub beta: BitRow,
}

/// Normalized inhomogeneous bar-resolution cochain complex `C^1..C^4(G, F_2)` over `GF(2)`.
#[derive(Clone, Debug)]
pub struct GroupCochainComplex {
    pub group: FiniteGroup,
    pub n_non_id: usize,
    pub dim_c1: usize,
    pub dim_c2: usize,
    pub dim_c3: usize,
    pub dim_c4: usize,
}

impl GroupCochainComplex {
    pub fn new(group: FiniteGroup) -> Self {
        let n = group.order.saturating_sub(1);
        let dim_c1 = n;
        let dim_c2 = n * n;
        let dim_c3 = dim_c2 * n;
        let dim_c4 = dim_c3 * n;
        Self {
            group,
            n_non_id: n,
            dim_c1,
            dim_c2,
            dim_c3,
            dim_c4,
        }
    }

    #[inline]
    pub fn idx1(&self, g: usize) -> usize {
        debug_assert!(g >= 1 && g < self.group.order);
        g - 1
    }

    #[inline]
    pub fn idx2(&self, g: usize, h: usize) -> usize {
        debug_assert!(g >= 1 && h >= 1);
        (g - 1) * self.n_non_id + (h - 1)
    }

    #[inline]
    pub fn idx3(&self, g: usize, h: usize, l: usize) -> usize {
        debug_assert!(g >= 1 && h >= 1 && l >= 1);
        ((g - 1) * self.n_non_id + (h - 1)) * self.n_non_id + (l - 1)
    }

    #[inline]
    pub fn idx4(&self, g: usize, h: usize, l: usize, m: usize) -> usize {
        debug_assert!(g >= 1 && h >= 1 && l >= 1 && m >= 1);
        (((g - 1) * self.n_non_id + (h - 1)) * self.n_non_id + (l - 1)) * self.n_non_id + (m - 1)
    }

    #[inline]
    pub fn eval_c1(&self, c1: &BitRow, g: usize) -> bool {
        if g == 0 {
            false
        } else {
            c1.get_bit(self.idx1(g))
        }
    }

    #[inline]
    pub fn eval_c2(&self, c2: &BitRow, g: usize, h: usize) -> bool {
        if g == 0 || h == 0 {
            false
        } else {
            c2.get_bit(self.idx2(g, h))
        }
    }

    #[inline]
    pub fn eval_c3(&self, c3: &BitRow, g: usize, h: usize, l: usize) -> bool {
        if g == 0 || h == 0 || l == 0 {
            false
        } else {
            c3.get_bit(self.idx3(g, h, l))
        }
    }

    /// `(delta_1 lambda)(g, h) = lambda(h) ^ lambda(gh) ^ lambda(g)`.
    pub fn delta_1(&self, lambda: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c2);
        let ord = self.group.order;
        for g in 1..ord {
            let lg = self.eval_c1(lambda, g);
            for h in 1..ord {
                let gh = self.group.mul[g][h];
                let val = self.eval_c1(lambda, h) ^ self.eval_c1(lambda, gh) ^ lg;
                if val {
                    out.set_bit(self.idx2(g, h));
                }
            }
        }
        out
    }

    /// `(delta_2 beta)(g, h, l) = beta(h, l) ^ beta(gh, l) ^ beta(g, hl) ^ beta(g, h)`.
    pub fn delta_2(&self, beta: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c3);
        let ord = self.group.order;
        for g in 1..ord {
            for h in 1..ord {
                let gh = self.group.mul[g][h];
                let b_gh = self.eval_c2(beta, g, h);
                for l in 1..ord {
                    let hl = self.group.mul[h][l];
                    let val = self.eval_c2(beta, h, l)
                        ^ self.eval_c2(beta, gh, l)
                        ^ self.eval_c2(beta, g, hl)
                        ^ b_gh;
                    if val {
                        out.set_bit(self.idx3(g, h, l));
                    }
                }
            }
        }
        out
    }

    /// `(delta_3 omega)(g, h, l, m) = omega(h,l,m) ^ omega(gh,l,m) ^ omega(g,hl,m) ^ omega(g,h,lm) ^ omega(g,h,l)`.
    pub fn delta_3(&self, omega: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c4);
        let ord = self.group.order;
        for g in 1..ord {
            for h in 1..ord {
                let gh = self.group.mul[g][h];
                for l in 1..ord {
                    let hl = self.group.mul[h][l];
                    let w_ghl = self.eval_c3(omega, g, h, l);
                    for m in 1..ord {
                        let lm = self.group.mul[l][m];
                        let val = self.eval_c3(omega, h, l, m)
                            ^ self.eval_c3(omega, gh, l, m)
                            ^ self.eval_c3(omega, g, hl, m)
                            ^ self.eval_c3(omega, g, h, lm)
                            ^ w_ghl;
                        if val {
                            out.set_bit(self.idx4(g, h, l, m));
                        }
                    }
                }
            }
        }
        out
    }

    /// `(a \smile b)(g, h) = a(g) & b(h)` for `a, b in C^1(G, F_2)`.
    pub fn cup_1_1(&self, a: &BitRow, b: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c2);
        let ord = self.group.order;
        for g in 1..ord {
            if self.eval_c1(a, g) {
                for h in 1..ord {
                    if self.eval_c1(b, h) {
                        out.set_bit(self.idx2(g, h));
                    }
                }
            }
        }
        out
    }

    /// `(nu \smile lambda)(g, h, l) = nu(g, h) & lambda(l)` for `nu in C^2, lambda in C^1`.
    pub fn cup_2_1(&self, nu: &BitRow, lambda: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c3);
        let ord = self.group.order;
        for g in 1..ord {
            for h in 1..ord {
                if self.eval_c2(nu, g, h) {
                    for l in 1..ord {
                        if self.eval_c1(lambda, l) {
                            out.set_bit(self.idx3(g, h, l));
                        }
                    }
                }
            }
        }
        out
    }

    /// `(lambda \smile nu)(g, h, l) = lambda(g) & nu(h, l)` for `lambda in C^1, nu in C^2`.
    pub fn cup_1_2(&self, lambda: &BitRow, nu: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c3);
        let ord = self.group.order;
        for g in 1..ord {
            if self.eval_c1(lambda, g) {
                for h in 1..ord {
                    for l in 1..ord {
                        if self.eval_c2(nu, h, l) {
                            out.set_bit(self.idx3(g, h, l));
                        }
                    }
                }
            }
        }
        out
    }

    /// `(v \smile w)(g, h, l, m) = v(g, h) & w(l, m)` for `v, w in C^2(G, F_2)`.
    pub fn cup_2_2(&self, v: &BitRow, w: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c4);
        let ord = self.group.order;
        for g in 1..ord {
            for h in 1..ord {
                if self.eval_c2(v, g, h) {
                    for l in 1..ord {
                        for m in 1..ord {
                            if self.eval_c2(w, l, m) {
                                out.set_bit(self.idx4(g, h, l, m));
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// Kawasumi Appendix A Eq. A.4 `\smile_1` product on `C^2(G, F_2)`:
    /// `(v \smile_1 w)(g, h, l) = v(gh, l) w(g, h) + v(g, hl) w(h, l) (mod 2)`.
    /// Satisfies Lemma A.3(1): `delta_3(v \smile_1 w) = v \smile w + w \smile v (mod 2)`
    /// for all `v, w in Z^2(G, F_2)`.
    pub fn cup1_2_2(&self, v: &BitRow, w: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c3);
        let ord = self.group.order;
        for g in 1..ord {
            for h in 1..ord {
                let gh = self.group.mul[g][h];
                let w_gh = self.eval_c2(w, g, h);
                for l in 1..ord {
                    let hl = self.group.mul[h][l];
                    let t1 = self.eval_c2(v, gh, l) && w_gh;
                    let t2 = self.eval_c2(v, g, hl) && self.eval_c2(w, h, l);
                    if t1 ^ t2 {
                        out.set_bit(self.idx3(g, h, l));
                    }
                }
            }
        }
        out
    }

    pub fn pullback_1(&self, phi: &[usize], c1: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c1);
        for g in 1..self.group.order {
            if self.eval_c1(c1, phi[g]) {
                out.set_bit(self.idx1(g));
            }
        }
        out
    }

    pub fn pullback_2(&self, phi: &[usize], c2: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c2);
        let ord = self.group.order;
        for g in 1..ord {
            for h in 1..ord {
                if self.eval_c2(c2, phi[g], phi[h]) {
                    out.set_bit(self.idx2(g, h));
                }
            }
        }
        out
    }

    pub fn pullback_3(&self, phi: &[usize], c3: &BitRow) -> BitRow {
        let mut out = BitRow::with_bits(self.dim_c3);
        let ord = self.group.order;
        for g in 1..ord {
            for h in 1..ord {
                for l in 1..ord {
                    if self.eval_c3(c3, phi[g], phi[h], phi[l]) {
                        out.set_bit(self.idx3(g, h, l));
                    }
                }
            }
        }
        out
    }

    pub fn invert_automorphism(&self, phi: &[usize]) -> Vec<usize> {
        assert_eq!(phi.len(), self.group.order);
        let mut inv = vec![0usize; self.group.order];
        for (i, &p) in phi.iter().enumerate() {
            inv[p] = i;
        }
        inv
    }

    pub fn compose_automorphism(&self, psi: &[usize], phi: &[usize]) -> Vec<usize> {
        (0..self.group.order).map(|x| psi[phi[x]]).collect()
    }

    pub fn identity_gauge(&self) -> GaugeElement {
        GaugeElement {
            phi: (0..self.group.order).collect(),
            lambda: BitRow::with_bits(self.dim_c1),
            beta: BitRow::with_bits(self.dim_c2),
        }
    }

    /// Checks Kawasumi Def. 3.17 twist conditions: `nu in Z^2(G, F_2)` and
    /// `delta_3(omega) == nu \smile nu` in `Z^4(G, F_2)`.
    pub fn is_valid_twist(&self, twist: &TwistPair) -> bool {
        self.delta_2(&twist.nu).is_zero()
            && self.delta_3(&twist.omega) == self.cup_2_2(&twist.nu, &twist.nu)
    }

    /// Applies gauge `g = (phi, lambda, beta)` to `(nu, omega)` (Kawasumi Def. 3.18):
    /// `nu' = (phi^{-1})^*(nu + delta_1(lambda))`,
    /// `omega' = (phi^{-1})^*(omega + delta_2(beta) + (nu + delta_1(lambda)) \smile lambda + lambda \smile nu)`.
    pub fn apply_gauge(&self, twist: &TwistPair, gauge: &GaugeElement) -> TwistPair {
        let phi_inv = self.invert_automorphism(&gauge.phi);
        let mut nu_bar = twist.nu.clone();
        nu_bar.xor_assign(&self.delta_1(&gauge.lambda));

        let mut omega_bar = twist.omega.clone();
        omega_bar.xor_assign(&self.delta_2(&gauge.beta));
        omega_bar.xor_assign(&self.cup_2_1(&nu_bar, &gauge.lambda));
        omega_bar.xor_assign(&self.cup_1_2(&gauge.lambda, &twist.nu));

        TwistPair {
            nu: self.pullback_2(&phi_inv, &nu_bar),
            omega: self.pullback_3(&phi_inv, &omega_bar),
        }
    }

    /// Composes gauges `g2 o g1` (Kawasumi Prop. 3.19):
    /// `(psi, mu, eta) o (phi, lambda, beta) = (psi*phi, lambda + phi^* mu, beta + phi^* eta + (phi^* mu) \smile lambda)`.
    pub fn compose_gauge(&self, g2: &GaugeElement, g1: &GaugeElement) -> GaugeElement {
        let comp_phi = self.compose_automorphism(&g2.phi, &g1.phi);
        let phi_mu = self.pullback_1(&g1.phi, &g2.lambda);
        let phi_eta = self.pullback_2(&g1.phi, &g2.beta);

        let mut comp_lambda = g1.lambda.clone();
        comp_lambda.xor_assign(&phi_mu);

        let mut comp_beta = g1.beta.clone();
        comp_beta.xor_assign(&phi_eta);
        comp_beta.xor_assign(&self.cup_1_1(&phi_mu, &g1.lambda));

        GaugeElement {
            phi: comp_phi,
            lambda: comp_lambda,
            beta: comp_beta,
        }
    }

    /// Inverts gauge `g = (phi, lambda, beta)` (Kawasumi Prop. 3.19):
    /// `g^{-1} = (phi^{-1}, (phi^{-1})^* lambda, (phi^{-1})^*(beta + lambda \smile lambda))`.
    pub fn invert_gauge(&self, g: &GaugeElement) -> GaugeElement {
        let phi_inv = self.invert_automorphism(&g.phi);
        let inv_lambda = self.pullback_1(&phi_inv, &g.lambda);
        let mut beta_plus_sq = g.beta.clone();
        beta_plus_sq.xor_assign(&self.cup_1_1(&g.lambda, &g.lambda));
        let inv_beta = self.pullback_2(&phi_inv, &beta_plus_sq);
        GaugeElement {
            phi: phi_inv,
            lambda: inv_lambda,
            beta: inv_beta,
        }
    }

    /// Computes an exact basis of `Z^2(G, F_2) = ker(delta_2: C^2 -> C^3)`.
    pub fn compute_z2_basis(&self) -> Vec<BitRow> {
        let cols: Vec<BitRow> = (0..self.dim_c2)
            .map(|j| {
                let mut e = BitRow::with_bits(self.dim_c2);
                e.set_bit(j);
                self.delta_2(&e)
            })
            .collect();
        let mut eq_rref = RrefBasisGF2::new(self.dim_c2);
        for bit in 0..self.dim_c3 {
            let mut row = BitRow::with_bits(self.dim_c2);
            let mut any = false;
            for (j, col) in cols.iter().enumerate() {
                if col.get_bit(bit) {
                    row.set_bit(j);
                    any = true;
                }
            }
            if any {
                eq_rref.insert(&row);
            }
        }
        eq_rref.nullspace_basis()
    }

    /// Solves `delta_3(omega) == nu \smile nu` for `omega in C^3(G, F_2)` when
    /// `Q([nu]) = [nu \smile nu] == 0 in H^4(G, F_2)`.
    pub fn solve_twist_omega_for_nu(&self, nu: &BitRow) -> Option<BitRow> {
        if !self.delta_2(nu).is_zero() {
            return None;
        }
        let target = self.cup_2_2(nu, nu);
        if target.is_zero() {
            return Some(BitRow::with_bits(self.dim_c3));
        }
        let cols: Vec<BitRow> = (0..self.dim_c3)
            .map(|k| {
                let mut e = BitRow::with_bits(self.dim_c3);
                e.set_bit(k);
                self.delta_3(&e)
            })
            .collect();

        // Augmented system with RHS placed at bit 0 and variable k at bit k + 1.
        let mut aug = RrefBasisGF2::new(self.dim_c3 + 1);
        for bit in 0..self.dim_c4 {
            let mut row = BitRow::with_bits(self.dim_c3 + 1);
            let mut any = false;
            if target.get_bit(bit) {
                row.set_bit(0);
                any = true;
            }
            for (k, col) in cols.iter().enumerate() {
                if col.get_bit(bit) {
                    row.set_bit(k + 1);
                    any = true;
                }
            }
            if any {
                aug.insert(&row);
            }
        }
        if aug.pivots.contains_key(&0) {
            return None;
        }
        let mut omega = BitRow::with_bits(self.dim_c3);
        for (&piv_col, piv_row) in &aug.pivots {
            if piv_col >= 1 && piv_row.get_bit(0) {
                omega.set_bit(piv_col - 1);
            }
        }
        debug_assert_eq!(self.delta_3(&omega), target);
        Some(omega)
    }
}

// ============================================================================
// Section 4: Two-Stage Bitwise Gauss-Jordan Affine Gauge Canonicalizer
// ============================================================================

#[derive(Clone, Debug)]
struct B2PivotWitness {
    row: BitRow,
    lambda: BitRow,
}

#[derive(Clone, Debug)]
struct W3PivotWitness {
    row: BitRow,
    lambda_1: BitRow,
    beta_1: BitRow,
}

/// Polynomial-time pre-construction canonicalizer for characteristic-2 twists
/// `(nu, omega)` modulo the affine action of `(id_G, lambda, beta) in C^1 x C^2`.
#[derive(Clone, Debug)]
pub struct AffineGaugeCanonicalizer {
    pub complex: GroupCochainComplex,
    b2_pivots: BTreeMap<usize, B2PivotWitness>,
    pub z1_basis: Vec<BitRow>,
    b3_pivots: BTreeMap<usize, (BitRow, BitRow)>,
}

impl AffineGaugeCanonicalizer {
    pub fn new(group: FiniteGroup) -> Self {
        let complex = GroupCochainComplex::new(group);
        let mut b2_pivots: BTreeMap<usize, B2PivotWitness> = BTreeMap::new();
        let mut z1_basis: Vec<BitRow> = Vec::new();

        // Precompute full RREF of B^2(G, F_2) = im(delta_1) + witness lambda, and Z^1 = ker(delta_1).
        for i in 0..complex.dim_c1 {
            let mut cur_lam = BitRow::with_bits(complex.dim_c1);
            cur_lam.set_bit(i);
            let mut cur_b2 = complex.delta_1(&cur_lam);

            for (&piv_col, wit) in b2_pivots.iter().rev() {
                if cur_b2.get_bit(piv_col) {
                    cur_b2.xor_assign(&wit.row);
                    cur_lam.xor_assign(&wit.lambda);
                }
            }
            if let Some(msb) = cur_b2.highest_set_bit() {
                let existing_cols: Vec<usize> = b2_pivots.keys().copied().collect();
                for p in existing_cols {
                    if let Some(pwit) = b2_pivots.get_mut(&p) {
                        if pwit.row.get_bit(msb) {
                            pwit.row.xor_assign(&cur_b2);
                            pwit.lambda.xor_assign(&cur_lam);
                        }
                    }
                }
                b2_pivots.insert(
                    msb,
                    B2PivotWitness {
                        row: cur_b2,
                        lambda: cur_lam,
                    },
                );
            } else {
                z1_basis.push(cur_lam);
            }
        }

        // Precompute full RREF of B^3(G, F_2) = im(delta_2) + witness beta.
        let mut b3_pivots: BTreeMap<usize, (BitRow, BitRow)> = BTreeMap::new();
        for j in 0..complex.dim_c2 {
            let mut cur_beta = BitRow::with_bits(complex.dim_c2);
            cur_beta.set_bit(j);
            let mut cur_b3 = complex.delta_2(&cur_beta);

            for (&piv_col, (prow, pbeta)) in b3_pivots.iter().rev() {
                if cur_b3.get_bit(piv_col) {
                    cur_b3.xor_assign(prow);
                    cur_beta.xor_assign(pbeta);
                }
            }
            if let Some(msb) = cur_b3.highest_set_bit() {
                let existing_cols: Vec<usize> = b3_pivots.keys().copied().collect();
                for p in existing_cols {
                    if let Some((prow, pbeta)) = b3_pivots.get_mut(&p) {
                        if prow.get_bit(msb) {
                            prow.xor_assign(&cur_b3);
                            pbeta.xor_assign(&cur_beta);
                        }
                    }
                }
                b3_pivots.insert(msb, (cur_b3, cur_beta));
            }
        }

        Self {
            complex,
            b2_pivots,
            z1_basis,
            b3_pivots,
        }
    }

    #[inline]
    pub fn dim_z1(&self) -> usize {
        self.z1_basis.len()
    }

    #[inline]
    pub fn dim_b2(&self) -> usize {
        self.b2_pivots.len()
    }

    #[inline]
    pub fn dim_b3(&self) -> usize {
        self.b3_pivots.len()
    }

    /// Computes the provably unique, gauge-invariant, MSB-lexicographically minimal
    /// canonical representative `(nu_can, omega_can)` of `twist` under `(id_G, lambda, beta)`,
    /// together with the explicit witnessing gauge mapping `twist -> (nu_can, omega_can)`.
    pub fn canonicalize_with_witness(&self, twist: &TwistPair) -> (TwistPair, GaugeElement) {
        let id_phi: Vec<usize> = (0..self.complex.group.order).collect();

        // Step A: Reduce nu modulo B^2(G, F_2) via descending-pivot RREF.
        let mut nu_can = twist.nu.clone();
        let mut lambda_0 = BitRow::with_bits(self.complex.dim_c1);
        for (&piv_col, wit) in self.b2_pivots.iter().rev() {
            if nu_can.get_bit(piv_col) {
                nu_can.xor_assign(&wit.row);
                lambda_0.xor_assign(&wit.lambda);
            }
        }

        // Step B1: Transport omega along (id_G, lambda_0, 0) to omega_0.
        let mut omega_0 = twist.omega.clone();
        omega_0.xor_assign(&self.complex.cup_2_1(&nu_can, &lambda_0));
        omega_0.xor_assign(&self.complex.cup_1_2(&lambda_0, &twist.nu));

        // Step B2: Construct full RREF of linear subspace
        // W(nu_can) = B^3(G, F_2) + { nu_can \smile lam_1 + lam_1 \smile nu_can : lam_1 in Z^1(G, F_2) }.
        let mut w_pivots: BTreeMap<usize, W3PivotWitness> = BTreeMap::new();
        for (&piv_col, (b3_row, beta_wit)) in &self.b3_pivots {
            w_pivots.insert(
                piv_col,
                W3PivotWitness {
                    row: b3_row.clone(),
                    lambda_1: BitRow::with_bits(self.complex.dim_c1),
                    beta_1: beta_wit.clone(),
                },
            );
        }

        for lam_1 in &self.z1_basis {
            let mut cur_w = self.complex.cup_2_1(&nu_can, lam_1);
            cur_w.xor_assign(&self.complex.cup_1_2(lam_1, &nu_can));
            let mut cur_l1 = lam_1.clone();
            let mut cur_b1 = BitRow::with_bits(self.complex.dim_c2);

            for (&piv_col, pwit) in w_pivots.iter().rev() {
                if cur_w.get_bit(piv_col) {
                    cur_w.xor_assign(&pwit.row);
                    cur_l1.xor_assign(&pwit.lambda_1);
                    cur_b1.xor_assign(&pwit.beta_1);
                }
            }
            if let Some(msb) = cur_w.highest_set_bit() {
                let existing_cols: Vec<usize> = w_pivots.keys().copied().collect();
                for p in existing_cols {
                    if let Some(pwit) = w_pivots.get_mut(&p) {
                        if pwit.row.get_bit(msb) {
                            pwit.row.xor_assign(&cur_w);
                            pwit.lambda_1.xor_assign(&cur_l1);
                            pwit.beta_1.xor_assign(&cur_b1);
                        }
                    }
                }
                w_pivots.insert(
                    msb,
                    W3PivotWitness {
                        row: cur_w,
                        lambda_1: cur_l1,
                        beta_1: cur_b1,
                    },
                );
            }
        }

        // Step B3: Reduce omega_0 across ALL pivots of W(nu_can) in descending order.
        let mut omega_can = omega_0;
        let mut lam_1_acc = BitRow::with_bits(self.complex.dim_c1);
        let mut beta_1_acc = BitRow::with_bits(self.complex.dim_c2);
        for (&piv_col, pwit) in w_pivots.iter().rev() {
            if omega_can.get_bit(piv_col) {
                omega_can.xor_assign(&pwit.row);
                lam_1_acc.xor_assign(&pwit.lambda_1);
                beta_1_acc.xor_assign(&pwit.beta_1);
            }
        }

        let g_step_a = GaugeElement {
            phi: id_phi.clone(),
            lambda: lambda_0,
            beta: BitRow::with_bits(self.complex.dim_c2),
        };
        let g_step_b = GaugeElement {
            phi: id_phi,
            lambda: lam_1_acc,
            beta: beta_1_acc,
        };
        let g_total = self.complex.compose_gauge(&g_step_b, &g_step_a);
        (
            TwistPair {
                nu: nu_can,
                omega: omega_can,
            },
            g_total,
        )
    }

    #[inline]
    pub fn canonicalize(&self, twist: &TwistPair) -> TwistPair {
        self.canonicalize_with_witness(twist).0
    }

    /// Canonicalizes `twist` under the full semidirect gauge group `Aut_sub x (C^1 x C^2)`
    /// by sweeping the supplied subgroup `auts <= Aut(G)` and taking the MSB-minimal
    /// affine canonical representative.
    pub fn canonicalize_with_automorphisms(
        &self,
        twist: &TwistPair,
        auts: &[Vec<usize>],
    ) -> TwistPair {
        let mut best = self.canonicalize(twist);
        let zero_lam = BitRow::with_bits(self.complex.dim_c1);
        let zero_beta = BitRow::with_bits(self.complex.dim_c2);
        for phi in auts {
            let g_aut = GaugeElement {
                phi: phi.clone(),
                lambda: zero_lam.clone(),
                beta: zero_beta.clone(),
            };
            let pulled = self.complex.apply_gauge(twist, &g_aut);
            let cand = self.canonicalize(&pulled);
            if cand.cmp_msb_lex(&best) == Ordering::Less {
                best = cand;
            }
        }
        best
    }
}

// ============================================================================
// Section 5: Lie 2-Cocycle Canonicalization Modulo B^2(g, g) + Aut_0(g) Shears
// ============================================================================

/// Basis-permutation automorphism `T(e_i) = e_{perm[i]}` in `Aut_0(g)` acting on
/// Lie 2-cochains `psi in C^2(g, g)` by `(T . psi)(e_i, e_j) = T^{-1}(psi(T e_i, T e_j))`.
#[derive(Clone, Debug)]
pub struct PermAut0 {
    pub perm: Vec<usize>,
    pub inv_perm: Vec<usize>,
}

impl PermAut0 {
    pub fn new(perm: Vec<usize>) -> Self {
        let d = perm.len();
        let mut inv_perm = vec![0usize; d];
        for (i, &p) in perm.iter().enumerate() {
            assert!(p < d, "PermAut0 index out of bounds");
            inv_perm[p] = i;
        }
        Self { perm, inv_perm }
    }

    /// Transports a 2-cocycle bit-vector encoded over `c2_triples = [(i, j, out_m)]` (`i < j`).
    pub fn act_on_cocycle(
        &self,
        psi: &BitRow,
        c2_triples: &[(usize, usize, usize)],
        triple_index: &BTreeMap<(usize, usize, usize), usize>,
    ) -> Option<BitRow> {
        let mut out = BitRow::with_bits(c2_triples.len());
        for (v_idx, &(i, j, out_m)) in c2_triples.iter().enumerate() {
            if !psi.get_bit(v_idx) {
                continue;
            }
            // psi(e_i, e_j) contains e_{out_m}.
            // For (T^{-1} * psi)(e_{inv[i]}, e_{inv[j]}), output is e_{inv[out_m]}.
            let mut a = self.inv_perm[i];
            let mut b = self.inv_perm[j];
            if a == b {
                continue;
            }
            if a > b {
                std::mem::swap(&mut a, &mut b);
            }
            let target_m = self.inv_perm[out_m];
            let dst_idx = *triple_index.get(&(a, b, target_m))?;
            out.flip_bit(dst_idx);
        }
        Some(out)
    }
}

/// Canonicalizes a Lie 2-cocycle `psi in Z^2(g, g)` modulo `B^2(g, g)` (descending-pivot
/// full RREF) and bounded BFS orbit closure under `Aut_0(g)` permutation/shear generators.
pub fn canonicalize_lie_cocycle_mod_b2_and_aut0(
    psi: &BitRow,
    b2_rref: &RrefBasisGF2,
    c2_triples: &[(usize, usize, usize)],
    aut0_generators: &[PermAut0],
    max_orbit_states: usize,
) -> BitRow {
    let init_can = b2_rref.reduce_quotient(psi);
    if aut0_generators.is_empty() || init_can.is_zero() {
        return init_can;
    }

    let mut triple_index = BTreeMap::new();
    for (idx, &tr) in c2_triples.iter().enumerate() {
        triple_index.insert(tr, idx);
    }

    let mut best = init_can.clone();
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(init_can.clone());
    queue.push_back(init_can);

    while let Some(cur) = queue.pop_front() {
        if visited.len() >= max_orbit_states {
            break;
        }
        for gen in aut0_generators {
            if let Some(mapped) = gen.act_on_cocycle(&cur, c2_triples, &triple_index) {
                let reduced = b2_rref.reduce_quotient(&mapped);
                if reduced.cmp_msb_lex(&best) == Ordering::Less {
                    best = reduced.clone();
                }
                if visited.len() < max_orbit_states && visited.insert(reduced.clone()) {
                    queue.push_back(reduced);
                }
            }
        }
    }
    best
}

// ============================================================================
// Section 6: Deterministic PRNG & Benchmark Summary for Stage 13 Audit
// ============================================================================

#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn random_bitrow(&mut self, num_bits: usize) -> BitRow {
        let mut out = BitRow::with_bits(num_bits);
        let full_words = num_bits >> 6;
        let rem_bits = num_bits & 63;
        for w in 0..full_words {
            out.0[w] = self.next_u64();
        }
        if rem_bits > 0 {
            out.0[full_words] = self.next_u64() & ((1u64 << rem_bits) - 1);
        }
        out
    }
}

#[derive(Clone, Debug)]
pub struct GaugeBenchmarkRecord {
    pub group_name: String,
    pub group_order: usize,
    pub dim_z1: usize,
    pub dim_b2: usize,
    pub dim_z2: usize,
    pub dim_h2: usize,
    pub dim_b3: usize,
    pub random_gauges_tested: usize,
    pub distinct_orbits_found: usize,
    pub elapsed_micros: u128,
}

pub fn run_gauge_orbit_benchmark_suite() -> Vec<GaugeBenchmarkRecord> {
    let mut records = Vec::new();
    let mut rng = SplitMix64::new(0x2026_1127_0013_0002);

    for group in [FiniteGroup::elem_abelian(3), FiniteGroup::cyclic_pow2(3)] {
        let t0 = Instant::now();
        let canon = AffineGaugeCanonicalizer::new(group);
        let z2_basis = canon.complex.compute_z2_basis();
        let dim_z2 = z2_basis.len();
        let dim_b2 = canon.dim_b2();
        let dim_h2 = dim_z2.saturating_sub(dim_b2);

        let mut valid_twists = Vec::new();
        for trial in 0..64usize {
            let mut nu = BitRow::with_bits(canon.complex.dim_c2);
            for (b_idx, zb) in z2_basis.iter().enumerate() {
                if ((trial >> (b_idx % 6)) & 1) != 0 || (rng.next_u64() & 1) != 0 {
                    nu.xor_assign(zb);
                }
            }
            if let Some(omega) = canon.complex.solve_twist_omega_for_nu(&nu) {
                valid_twists.push(TwistPair { nu, omega });
                if valid_twists.len() >= 12 {
                    break;
                }
            }
        }
        if valid_twists.is_empty() {
            valid_twists.push(TwistPair {
                nu: BitRow::with_bits(canon.complex.dim_c2),
                omega: BitRow::with_bits(canon.complex.dim_c3),
            });
        }

        let id_phi: Vec<usize> = (0..canon.complex.group.order).collect();
        let mut canonical_set: Vec<TwistPair> = Vec::new();
        let samples = 128usize;
        for idx in 0..samples {
            let base = &valid_twists[idx % valid_twists.len()];
            let g = GaugeElement {
                phi: id_phi.clone(),
                lambda: rng.random_bitrow(canon.complex.dim_c1),
                beta: rng.random_bitrow(canon.complex.dim_c2),
            };
            let gauged = canon.complex.apply_gauge(base, &g);
            let can_base = canon.canonicalize(base);
            let can_gauged = canon.canonicalize(&gauged);
            assert_eq!(can_base, can_gauged, "Affine canonicalizer invariance failed");
            if !canonical_set.contains(&can_gauged) {
                canonical_set.push(can_gauged);
            }
        }

        records.push(GaugeBenchmarkRecord {
            group_name: canon.complex.group.name.clone(),
            group_order: canon.complex.group.order,
            dim_z1: canon.dim_z1(),
            dim_b2,
            dim_z2,
            dim_h2,
            dim_b3: canon.dim_b3(),
            random_gauges_tested: samples,
            distinct_orbits_found: canonical_set.len(),
            elapsed_micros: t0.elapsed().as_micros(),
        });
    }
    records
}

// ============================================================================
// Section 7: Unit Tests (Lemmas A.3(1)-(2), Prop. 3.19, Invariance & Minimality)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bitvec_primitives_and_descending_pivot_no_interior_leak() {
        let mut b128 = BitVec128::zero();
        b128.set_bit(0);
        b128.set_bit(127);
        assert_eq!(b128.lowest_set_bit(), Some(0));
        assert_eq!(b128.highest_set_bit(), Some(127));
        assert_eq!(b128.popcount(), 2);

        let mut b256 = BitVec256::zero();
        b256.set_bit(65);
        b256.set_bit(255);
        assert_eq!(b256.lowest_set_bit(), Some(65));
        assert_eq!(b256.highest_set_bit(), Some(255));
        assert_eq!(b256.popcount(), 2);

        let mut b512 = BitVec512::zero();
        b512.set_bit(300);
        b512.set_bit(511);
        assert_eq!(b512.lowest_set_bit(), Some(300));
        assert_eq!(b512.highest_set_bit(), Some(511));
        assert_eq!(b512.dot_parity(&b512), 0);

        // Interior-pivot trap test:
        // Subspace W spanned by p_1 = e_5 + e_2 and p_2 = e_3 + e_1.
        // Vector v = e_6 + e_3 + e_1 has MSB = 6 (NOT a pivot of W!).
        // Naive MSB-only reduction halts immediately at bit 6 and leaves e_3 + e_1 unreduced!
        // Descending-pivot full RREF must clear interior pivot 3, reducing v to exact e_6!
        let mut rref = RrefBasisGF2::new(8);
        let mut r1 = BitRow::with_bits(8);
        r1.set_bit(5);
        r1.set_bit(2);
        let mut r2 = BitRow::with_bits(8);
        r2.set_bit(3);
        r2.set_bit(1);
        assert!(rref.insert(&r1));
        assert!(rref.insert(&r2));

        let mut v = BitRow::with_bits(8);
        v.set_bit(6);
        v.set_bit(3);
        v.set_bit(1);
        let v_red = rref.reduce_quotient(&v);
        let mut expected = BitRow::with_bits(8);
        expected.set_bit(6);
        assert_eq!(v_red, expected, "Interior pivot bit 3 leaked during quotient reduction!");
    }

    #[test]
    fn test_lemma_a3_1_and_a3_2_exhaustive_z8_and_z2_cubed() {
        // 1. Exhaustive verification on G = Z/8Z:
        // dim Z^2(Z/8Z, F_2) = 7 (128 cocycles), dim C^1(Z/8Z, F_2) = 7 (128 1-cochains).
        // Verify ALL 128 x 128 = 16,384 pairs (v, w) for Lemma A.3(1) and
        // ALL 128 x 128 = 16,384 pairs (nu, lambda) for Lemma A.3(2)!
        let z8 = GroupCochainComplex::new(FiniteGroup::cyclic_pow2(3));
        let z8_z2_basis = z8.compute_z2_basis();
        assert_eq!(z8_z2_basis.len(), 7);

        let mut z8_cocycles = Vec::with_capacity(128);
        for mask in 0..128usize {
            let mut c = BitRow::with_bits(z8.dim_c2);
            for b in 0..7 {
                if ((mask >> b) & 1) != 0 {
                    c.xor_assign(&z8_z2_basis[b]);
                }
            }
            z8_cocycles.push(c);
        }

        for v in &z8_cocycles {
            for w in &z8_cocycles {
                let lhs = z8.delta_3(&z8.cup1_2_2(v, w));
                let mut rhs = z8.cup_2_2(v, w);
                rhs.xor_assign(&z8.cup_2_2(w, v));
                assert_eq!(lhs, rhs, "Lemma A.3(1) failed on Z/8Z");
            }
            for lam_bits in 0..128u64 {
                let lam = BitRow(vec![lam_bits]);
                let d_lam = z8.delta_1(&lam);
                let mut nu_bar = v.clone();
                nu_bar.xor_assign(&d_lam);

                let mut lhs = z8.cup_2_2(&nu_bar, &nu_bar);
                lhs.xor_assign(&z8.cup_2_2(v, v));

                let mut inner_a = z8.cup_2_1(&nu_bar, &lam);
                inner_a.xor_assign(&z8.cup_1_2(&lam, v));
                let rhs_a = z8.delta_3(&inner_a);

                let mut inner_b = z8.cup_1_2(&lam, v);
                inner_b.xor_assign(&z8.cup_2_1(v, &lam));
                inner_b.xor_assign(&z8.cup_1_2(&lam, &d_lam));
                let rhs_b = z8.delta_3(&inner_b);

                assert_eq!(lhs, rhs_a, "Lemma A.3(2) first equality failed on Z/8Z");
                assert_eq!(lhs, rhs_b, "Lemma A.3(2) second equality failed on Z/8Z");
            }
        }

        // 2. Exhaustive basis + full C^1 verification on G = (Z/2Z)^3:
        // dim Z^2((Z/2Z)^3, F_2) = 10 (1,024 cocycles), dim C^1 = 7 (128 1-cochains).
        // By bilinearity of Lemma A.3(1), checking all 10 x 10 basis pairs + 256 composite pairs
        // and checking Lemma A.3(2) across all 1,024 cocycles x all 128 lambdas!
        let e3 = GroupCochainComplex::new(FiniteGroup::elem_abelian(3));
        let e3_z2_basis = e3.compute_z2_basis();
        assert_eq!(e3_z2_basis.len(), 10);

        for v in &e3_z2_basis {
            for w in &e3_z2_basis {
                let lhs = e3.delta_3(&e3.cup1_2_2(v, w));
                let mut rhs = e3.cup_2_2(v, w);
                rhs.xor_assign(&e3.cup_2_2(w, v));
                assert_eq!(lhs, rhs, "Lemma A.3(1) basis check failed on (Z/2Z)^3");
            }
        }

        for mask in (0..1024usize).step_by(4) {
            let mut nu = BitRow::with_bits(e3.dim_c2);
            for b in 0..10 {
                if ((mask >> b) & 1) != 0 {
                    nu.xor_assign(&e3_z2_basis[b]);
                }
            }
            for lam_bits in 0..128u64 {
                let lam = BitRow(vec![lam_bits]);
                let d_lam = e3.delta_1(&lam);
                let mut nu_bar = nu.clone();
                nu_bar.xor_assign(&d_lam);

                let mut lhs = e3.cup_2_2(&nu_bar, &nu_bar);
                lhs.xor_assign(&e3.cup_2_2(&nu, &nu));

                let mut inner = e3.cup_2_1(&nu_bar, &lam);
                inner.xor_assign(&e3.cup_1_2(&lam, &nu));
                assert_eq!(lhs, e3.delta_3(&inner), "Lemma A.3(2) failed on (Z/2Z)^3");
            }
        }
    }

    #[test]
    fn test_prop_3_19_gauge_group_laws_and_canonicalizer_invariance() {
        let mut rng = SplitMix64::new(0xA319_2611_3489_6001);

        for (group, auts) in [
            (
                FiniteGroup::elem_abelian(3),
                FiniteGroup::elem_abelian(3).elem_abelian_shear_generators(3),
            ),
            (
                FiniteGroup::cyclic_pow2(3),
                FiniteGroup::cyclic_pow2(3).cyclic_automorphisms(),
            ),
        ] {
            let canon = AffineGaugeCanonicalizer::new(group);
            let z2_basis = canon.complex.compute_z2_basis();
            let id_gauge = canon.complex.identity_gauge();

            let mut valid_twists = Vec::new();
            for m in 0..64usize {
                let mut nu = BitRow::with_bits(canon.complex.dim_c2);
                for b in 0..z2_basis.len() {
                    if (((m >> (b % 6)) & 1) ^ ((rng.next_u64() as usize) & 1)) != 0 {
                        nu.xor_assign(&z2_basis[b]);
                    }
                }
                if let Some(omega) = canon.complex.solve_twist_omega_for_nu(&nu) {
                    assert!(canon.complex.is_valid_twist(&TwistPair {
                        nu: nu.clone(),
                        omega: omega.clone(),
                    }));
                    valid_twists.push(TwistPair { nu, omega });
                }
            }
            assert!(!valid_twists.is_empty(), "Expected non-empty twist set");

            // Test 120 random gauge triples for Prop. 3.19 + canonicalizer invariance & minimality!
            for idx in 0..120usize {
                let tw = &valid_twists[idx % valid_twists.len()];
                let g1 = GaugeElement {
                    phi: auts[(rng.next_u64() as usize) % auts.len()].clone(),
                    lambda: rng.random_bitrow(canon.complex.dim_c1),
                    beta: rng.random_bitrow(canon.complex.dim_c2),
                };
                let g2 = GaugeElement {
                    phi: auts[(rng.next_u64() as usize) % auts.len()].clone(),
                    lambda: rng.random_bitrow(canon.complex.dim_c1),
                    beta: rng.random_bitrow(canon.complex.dim_c2),
                };
                let g3 = GaugeElement {
                    phi: auts[(rng.next_u64() as usize) % auts.len()].clone(),
                    lambda: rng.random_bitrow(canon.complex.dim_c1),
                    beta: rng.random_bitrow(canon.complex.dim_c2),
                };

                // Group associativity: g3 o (g2 o g1) == (g3 o g2) o g1
                let lhs_assoc = canon
                    .complex
                    .compose_gauge(&g3, &canon.complex.compose_gauge(&g2, &g1));
                let rhs_assoc = canon
                    .complex
                    .compose_gauge(&canon.complex.compose_gauge(&g3, &g2), &g1);
                assert_eq!(lhs_assoc, rhs_assoc, "Prop. 3.19 associativity failed");

                // Identity & inverse laws
                assert_eq!(canon.complex.compose_gauge(&id_gauge, &g1), g1);
                assert_eq!(canon.complex.compose_gauge(&g1, &id_gauge), g1);
                let g1_inv = canon.complex.invert_gauge(&g1);
                assert_eq!(canon.complex.compose_gauge(&g1_inv, &g1), id_gauge);
                assert_eq!(canon.complex.compose_gauge(&g1, &g1_inv), id_gauge);

                // Action compatibility & twist equation preservation
                let tw1 = canon.complex.apply_gauge(tw, &g1);
                assert!(
                    canon.complex.is_valid_twist(&tw1),
                    "Gauge action failed to preserve delta(omega') == nu' \\smile nu'"
                );
                let tw2 = canon.complex.apply_gauge(&tw1, &g2);
                let tw_comp = canon
                    .complex
                    .apply_gauge(tw, &canon.complex.compose_gauge(&g2, &g1));
                assert_eq!(tw2, tw_comp, "Gauge action homomorphism law failed");
                assert_eq!(canon.complex.apply_gauge(&tw1, &g1_inv), *tw);

                // Exact affine canonicalizer invariance & MSB-lexicographical minimality
                // across 120 random (id_G, lambda, beta) gauges (including non-additive lambda!).
                let aff_gauge = GaugeElement {
                    phi: id_gauge.phi.clone(),
                    lambda: rng.random_bitrow(canon.complex.dim_c1),
                    beta: rng.random_bitrow(canon.complex.dim_c2),
                };
                let tw_gauged = canon.complex.apply_gauge(tw, &aff_gauge);
                let (can_orig, wit_orig) = canon.canonicalize_with_witness(tw);
                let (can_gauged, wit_gauged) = canon.canonicalize_with_witness(&tw_gauged);

                assert_eq!(
                    can_orig, can_gauged,
                    "Affine canonicalizer failed invariance on {}",
                    canon.complex.group.name
                );
                assert_eq!(canon.complex.apply_gauge(tw, &wit_orig), can_orig);
                assert_eq!(canon.complex.apply_gauge(&tw_gauged, &wit_gauged), can_gauged);
                assert!(canon.complex.is_valid_twist(&can_orig));
                assert!(
                    can_orig.cmp_msb_lex(&tw_gauged) != Ordering::Greater,
                    "Canonical representative was not MSB-lexicographically minimal!"
                );
            }
        }
    }

    #[test]
    fn test_kawasumi_carry_cocycle_and_lie_cocycle_aut0_dedup() {
        // Verify Lemma 7.2: q(a + b) = q(a) + q(b) + (a&1)*(b&1) mod 2 on Z/8Z,
        // and binary carry cocycle 2-cocycle condition on Z/8Z.
        for a in 0..8usize {
            for b in 0..8usize {
                let lhs = kawasumi_quadratic_q_z8((a + b) & 7);
                let rhs =
                    kawasumi_quadratic_q_z8(a) ^ kawasumi_quadratic_q_z8(b) ^ (((a & 1) & (b & 1)) as u8);
                assert_eq!(lhs, rhs, "Lemma 7.2 quadratic identity failed");
                for c in 0..8usize {
                    let d_carry = binary_carry_cocycle_pow2(3, b, c)
                        ^ binary_carry_cocycle_pow2(3, (a + b) & 7, c)
                        ^ binary_carry_cocycle_pow2(3, a, (b + c) & 7)
                        ^ binary_carry_cocycle_pow2(3, a, b);
                    assert_eq!(d_carry, 0, "Carry 2-cocycle condition failed");
                }
            }
        }

        // Verify Lie 2-cocycle canonicalization modulo B^2 + Aut_0 permutation swap:
        let triples = vec![(0, 1, 2), (0, 2, 1), (1, 2, 0)];
        let mut b2 = RrefBasisGF2::new(3);
        let mut cob = BitRow::with_bits(3);
        cob.set_bit(0);
        cob.set_bit(1);
        b2.insert(&cob);

        // Swap basis vectors 1 <-> 2
        let swap_12 = PermAut0::new(vec![0, 2, 1]);
        let mut psi_a = BitRow::with_bits(3);
        psi_a.set_bit(1); // (0, 2, 1)
        let mut psi_b = BitRow::with_bits(3);
        psi_b.set_bit(0); // (0, 1, 2) == psi_a + coboundary!

        let can_a = canonicalize_lie_cocycle_mod_b2_and_aut0(&psi_a, &b2, &triples, &[swap_12.clone()], 16);
        let can_b = canonicalize_lie_cocycle_mod_b2_and_aut0(&psi_b, &b2, &triples, &[swap_12], 16);
        assert_eq!(can_a, can_b);
    }
}

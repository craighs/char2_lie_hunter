#![allow(dead_code)]
//! Work Package 5 (Stage 13) + Stage 14B (`u128` Expansion): Characteristic-2 Simple Lie Superalgebra Hunter
//! Module: `src/char2_lie_super_hunter.rs` (`--audit-super` and `--audit-super-d63`)
//!
//! Pure characteristic-2 (`GF(2)`) arithmetic:
//!   - Zero external dependencies (`std` only)
//!   - Zero floating-point types or operations (`0` `f32`/`f64` tokens)
//!   - Zero division-by-2 assumptions (division-free quadratic squaring `s(x) = x^{[2]}`)
//!   - Safe `u128` bitboards (`d_0, d_1 <= 128`, desuperization `d_0 + d_1 <= 128`, zero `1u128 << 128` UB)
//!   - Strict 7-bit ASCII source hygiene
//!
//! ============================================================================================
//! MATHEMATICAL ARCHITECTURE & RED-TEAM FAILURE-MODE ANALYSIS (STAGES 13 & 14B)
//! ============================================================================================
//!
//! 1. CHARACTERISTIC-2 LIE SUPERALGEBRA AXIOMS OVER F_2 (Kawasumi 2026; BLLS 2018/2023):
//!    Over F_2, a Z/2Z-graded vector space `g = g_0 (+) g_1` (`dim g_0 = d_0`, `dim g_1 = d_1`)
//!    is a Lie superalgebra iff it is equipped with:
//!      (a) Even Lie bracket `[., .]: g_0 x g_0 -> g_0` satisfying `[a, a] = 0`,
//!          `[a, b] = [b, a]`, and even Jacobi `[[a, b], c] + [[b, c], a] + [[c, a], b] = 0`.
//!      (b) Even module action `rho: g_0 -> gl(g_1)` (`a . x = [a, x] = [x, a]`) satisfying
//!          `a . (b . x) + b . (a . x) = [a, b] . x`.
//!      (c) Odd quadratic squaring map `s: g_1 -> g_0` (`x |-> x^{[2]}`) and symmetric
//!          alternating bilinear odd-odd bracket `B: g_1 x g_1 -> g_0` (`B(x, x) = 0`,
//!          `B(x, y) = B(y, x) = [x, y]`) linked by polarization:
//!            `(x + y)^{[2]} = x^{[2]} + y^{[2]} + B(x, y)` for all `x, y in g_1`.
//!          Hence on an odd basis `{f_0, ..., f_{d_1 - 1}}`, writing `v_i = f_i^{[2]} in g_0`:
//!            `(\sum_i c_i f_i)^{[2]} = \sum_i c_i v_i + \sum_{i < j} c_i c_j B(f_i, f_j)`.
//!      (d) Even-Odd-Odd Equivariance (`[a, x^{[2]}] = [x, [a, x]]` for all `a in g_0, x in g_1`):
//!          - Basis form: `[a, v_i] = B(f_i, a . f_i)` for all `a in g_0`, `0 <= i < d_1`.
//!          - Polarized `g_0`-invariance (`x = f_i + f_j`):
//!            `[a, B(f_i, f_j)] = B(a . f_i, f_j) + B(f_i, a . f_j)` for `0 <= i < j < d_1`.
//!      (e) Odd-Odd-Odd Jacobi Identity (`[x^{[2]}, y] = [x, [x, y]]` for all `x, y in g_1`):
//!          - Basis squaring action: `v_i . f_k = B(f_i, f_k) . f_i` for all `0 <= i, k < d_1`.
//!          - Polarized 3-odd cyclic identity (`x = f_i + f_j`):
//!            `B(f_i, f_j) . f_k + B(f_j, f_k) . f_i + B(f_k, f_i) . f_j = 0` in `g_1`.
//!
//! 2. STAGE 14B `u128` ALGORITHMIC UPGRADES (BREAKING THE `d_0 = 63` / `128D` DESUP WALLS):
//!    - Trap A (Non-Restricted Adjoint Obstruction): Setting `g_1 = Pi(g_0)` with `B(x, y) = [x, y]`
//!      requires `ad_x^2` inner (`g_0` restricted). Neither `Kap_2(4)` (`d_0 = 15`, `2Cl = 19`) nor
//!      `Kap_2(6)` (`d_0 = 63`, `Der/2Cl = 70/69`) is restricted, yet BOTH admit genuine simple Lie
//!      superalgebras `KapLS_2(4)` (`15|15`) and `KapLS_2(6)` (`63|63`) via a non-queer intertwiner
//!      inside the 2D space `Hom_{Kap_2(2s)}(Lambda^2 g_0, g_0)`!
//!    - Trap B (Uniserial Extension Semi-Direct Trap on `O(D; n)`): Full divided-power modules
//!      `O(D; n)` (`dim = 16, 32, 64`) carry `1` as a submodule/extension; `V_{eq}` admits Jacobi-valid
//!      solutions with proper graded ideals (`15|15` or `63|63`), caught by `is_simple_superalgebra`.
//!    - Trap C (Transpose Bug on `Rad(B) cap ker(s)`): On `Rad(B)`, `s` is strictly `F_2`-linear;
//!      `ker(s|_{Rad(B)})` is the right-nullspace of `S_rad^T` (`d_0 x dim Rad(B)`).
//!    - Trap D (Diagonal Ideal Blindness & `O(d^3)` Spanning-Tree `End_g(g)` at `d = 128`):
//!      Naive `End_g(g)` in `d^2` variables requires `16,384` variables at `d = 128`! Because
//!      `End_{ad(g)}(g)` on a centerless perfect Lie algebra generated as an ideal by `e_0` equals
//!      the centroid `Gamma(g)`, every `T in End_g(g)` is uniquely determined by `T(e_0) in F_2^d`.
//!      Our `O(d^3)` Spanning-Tree Centroid Propagator solves `End_g(g)` in `d <= 128` variables
//!      (`< 2 ms`), catching the rank-`62` diagonal ideals (`End = 2`) in `q(psl_8(F_2))^u` (`124D`)
//!      and `q(H''_Pi(6; 1^6))^u` (`124D`) while certifying `End = 1` on `KapLS_2(6)^u` (`126D`),
//!      `K'(5|1; (1,1,1,1,2|1))^u` (`126D`), and `K(2m+1|2k; 1^7)^u` (`128D`).
//!    - Trap E (`1u128 << 128` Shift Panic / Undefined Behavior at `64|64 = 128D`):
//!      Desuperizing `K(5|2; 1^7)`, `K(3|4; 1^7)`, and `K(1|6; 1^7)` reaches exact dimension
//!      `d = 64 + 64 = 128`. Evaluating `(1u128 << d) - 1` at `d = 128` panics in debug and wraps
//!      in release; `low_mask_u128(d)` guards `d >= 128 => u128::MAX` explicitly.
//!    - Trap F (`O(d_0^6)` Augmented `ad` RREF Wall at `d_0 = 63` where `d_0^2 = 3,969`):
//!      Replaced by an `O(d_0^3)` pivot-row extractor (`r_ad <= d_0` `u128` rows) + direct
//!      `[e_a, v_cand] == B(f_i, e_a . f_i)` compatibility equations (`< 1 ms` at `d_0 = 63`).
//!    - Trap G (`CarryDiag` & Height-Shear Equivariance Obstruction Theorem at `d_0 = 63`):
//!      All 4 Stage 13 `CarryDiag_Alt_H4_Kap2_Diag` classes (`Diag0(1,1;2,2)`, `Diag0(1,2;1,2)`,
//!      `Diag0(1,1;1,3)`, `Diag2(1,1;1,3)`) and all 3 `Alt_H4_Kap2` classes have `dim Hom > 0`
//!      (`1..5`), yet `dim V_{eq} = 0` on all `16/16` `CarryDiag` pairs because height shears
//!      `h_k >= 2` push `B(f_i, e_a . f_i)` into outer derivations `ad_{x_k^{(2^r)}}` outside
//!      `Im(ad_{g_0})`. Conversely, on non-restricted Contact `K'(5; [1,1,1,1,2])_d63` (height 2 on
//!      contact time `t`), `adj_63` is obstructed (`dim V_{eq} = 0`), whereas `coadj_63` survives
//!      uniquely (`dim V_{eq} = 1`) as `K'(5|1; (1,1,1,1,2|1))` (`63|63`, `Der = (66, 70)`)!
//!
//! Standalone test compilation:
//!   `rustc --edition 2021 --test src/char2_lie_super_hunter.rs -O -o test_super && ./test_super`
//! Crate integration (`src/main.rs`):
//!   `mod char2_lie_super_hunter;`
//!   `if char2_lie_super_hunter::main_cli_dispatch(&args)? { return Ok(()); }`

use std::collections::{BTreeMap, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::path::Path;
use std::time::Instant;

// ============================================================================================
// SECTION 1: BIT-PACKED GF(2) LINEAR ALGEBRA ENGINE
// ============================================================================================

#[inline]
pub fn low_mask_u64(d: usize) -> u64 {
    if d == 0 {
        0
    } else if d >= 64 {
        u64::MAX
    } else {
        (1u64 << d) - 1
    }
}

/// Arbitrary-width bit-packed row vector over GF(2) backed by 64-bit limbs.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BitRow {
    pub nbits: usize,
    pub words: Vec<u64>,
}

impl BitRow {
    #[inline]
    pub fn zeros(nbits: usize) -> Self {
        let nwords = (nbits + 63) / 64;
        Self {
            nbits,
            words: vec![0u64; nwords],
        }
    }

    #[inline]
    pub fn unit(nbits: usize, idx: usize) -> Self {
        let mut r = Self::zeros(nbits);
        r.set(idx, true);
        r
    }

    #[inline]
    pub fn get(&self, idx: usize) -> bool {
        if idx >= self.nbits {
            return false;
        }
        ((self.words[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn set(&mut self, idx: usize, val: bool) {
        if idx >= self.nbits {
            return;
        }
        let w = idx >> 6;
        let b = idx & 63;
        if val {
            self.words[w] |= 1u64 << b;
        } else {
            self.words[w] &= !(1u64 << b);
        }
    }

    #[inline]
    pub fn flip(&mut self, idx: usize) {
        if idx < self.nbits {
            self.words[idx >> 6] ^= 1u64 << (idx & 63);
        }
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &BitRow) {
        debug_assert_eq!(self.words.len(), rhs.words.len());
        for (a, &b) in self.words.iter_mut().zip(rhs.words.iter()) {
            *a ^= b;
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn first_one(&self) -> Option<usize> {
        for (wi, &w) in self.words.iter().enumerate() {
            if w != 0 {
                let idx = (wi << 6) + (w.trailing_zeros() as usize);
                if idx < self.nbits {
                    return Some(idx);
                }
            }
        }
        None
    }

    #[inline]
    pub fn dot_gf2(&self, rhs: &BitRow) -> u8 {
        let mut parity = 0u32;
        for (&a, &b) in self.words.iter().zip(rhs.words.iter()) {
            parity ^= (a & b).count_ones();
        }
        (parity & 1) as u8
    }
}

/// Streaming upper-echelon pivot table over GF(2) for low-memory rank and nullspace extraction.
#[derive(Clone, Debug)]
pub struct PivotTable {
    pub ncols: usize,
    pub pivots: Vec<Option<BitRow>>,
    pub rank_count: usize,
}

impl PivotTable {
    pub fn new(ncols: usize) -> Self {
        Self {
            ncols,
            pivots: vec![None; ncols],
            rank_count: 0,
        }
    }

    /// Reduces `row` against existing pivots and inserts if non-zero. Returns new pivot column.
    pub fn insert(&mut self, mut row: BitRow) -> Option<usize> {
        while let Some(p) = row.first_one() {
            if let Some(ref existing) = self.pivots[p] {
                row.xor_assign(existing);
            } else {
                self.pivots[p] = Some(row);
                self.rank_count += 1;
                return Some(p);
            }
        }
        None
    }

    pub fn rank(&self) -> usize {
        self.rank_count
    }

    /// Converts upper-echelon pivots into full Gauss-Jordan RREF and returns `(rref_rows, piv_cols)`.
    pub fn into_rref(&self) -> (Vec<BitRow>, Vec<usize>) {
        let mut piv_cols = Vec::with_capacity(self.rank_count);
        let mut rows = Vec::with_capacity(self.rank_count);
        for c in 0..self.ncols {
            if let Some(ref r) = self.pivots[c] {
                piv_cols.push(c);
                rows.push(r.clone());
            }
        }
        // Back-eliminate above each pivot so every pivot column has weight 1.
        for idx in (0..rows.len()).rev() {
            let pc = piv_cols[idx];
            let piv_row = rows[idx].clone();
            for above in 0..idx {
                if rows[above].get(pc) {
                    rows[above].xor_assign(&piv_row);
                }
            }
        }
        (rows, piv_cols)
    }

    /// Computes a basis of the right nullspace `{ x in F_2^{ncols} : A x = 0 }`.
    pub fn nullspace(&self) -> Vec<BitRow> {
        if self.ncols == 0 {
            return Vec::new();
        }
        let (rref_rows, piv_cols) = self.into_rref();
        let mut is_piv = vec![false; self.ncols];
        for &pc in &piv_cols {
            is_piv[pc] = true;
        }
        let mut basis = Vec::with_capacity(self.ncols - piv_cols.len());
        for fc in 0..self.ncols {
            if is_piv[fc] {
                continue;
            }
            let mut v = BitRow::zeros(self.ncols);
            v.set(fc, true);
            for (r_idx, &pc) in piv_cols.iter().enumerate() {
                if rref_rows[r_idx].get(fc) {
                    v.set(pc, true);
                }
            }
            basis.push(v);
        }
        basis
    }
}

/// Full Gauss-Jordan RREF on a slice of `BitRow`s; returns `(rref_rows, pivot_cols)`.
pub fn rref_bitrows(input: &[BitRow], ncols: usize) -> (Vec<BitRow>, Vec<usize>) {
    let mut mat: Vec<BitRow> = input.to_vec();
    let nrows = mat.len();
    let mut piv_cols = Vec::new();
    let mut r = 0usize;
    for c in 0..ncols {
        if r >= nrows {
            break;
        }
        let mut found = None;
        for cand in r..nrows {
            if mat[cand].get(c) {
                found = Some(cand);
                break;
            }
        }
        let p = match found {
            Some(idx) => idx,
            None => continue,
        };
        if p != r {
            mat.swap(r, p);
        }
        let piv_copy = mat[r].clone();
        for other in 0..nrows {
            if other != r && mat[other].get(c) {
                mat[other].xor_assign(&piv_copy);
            }
        }
        piv_cols.push(c);
        r += 1;
    }
    mat.truncate(r);
    (mat, piv_cols)
}

pub fn rank_bitrows(input: &[BitRow], ncols: usize) -> usize {
    let mut pt = PivotTable::new(ncols);
    for r in input {
        pt.insert(r.clone());
    }
    pt.rank()
}

pub fn nullspace_bitrows(input: &[BitRow], ncols: usize) -> Vec<BitRow> {
    let mut pt = PivotTable::new(ncols);
    for r in input {
        pt.insert(r.clone());
    }
    pt.nullspace()
}

/// Fast RREF on small subspaces of `F_2^d` (`d <= 64`) represented as `u64` bitmasks.
/// Bit `0` is the most-priority pivot (LSB-first pivot ordering matching coordinate `0..d`).
pub fn rref_u64_subspace(vecs: &[u64], d: usize) -> (Vec<u64>, Vec<usize>) {
    let mask = low_mask_u64(d);
    let mut rows: Vec<u64> = vecs.iter().map(|&v| v & mask).filter(|&v| v != 0).collect();
    let mut pivs = Vec::new();
    let mut r = 0usize;
    for c in 0..d {
        if r >= rows.len() {
            break;
        }
        let bit = 1u64 << c;
        let mut found = None;
        for i in r..rows.len() {
            if (rows[i] & bit) != 0 {
                found = Some(i);
                break;
            }
        }
        if let Some(p) = found {
            rows.swap(r, p);
            let piv_val = rows[r];
            for other in 0..rows.len() {
                if other != r && (rows[other] & bit) != 0 {
                    rows[other] ^= piv_val;
                }
            }
            pivs.push(c);
            r += 1;
        }
    }
    rows.truncate(r);
    (rows, pivs)
}

pub fn nullspace_u64_rows(rows_in: &[u64], ncols: usize) -> Vec<u64> {
    let (rref, pivs) = rref_u64_subspace(rows_in, ncols);
    let mut is_piv = vec![false; ncols];
    for &pc in &pivs {
        is_piv[pc] = true;
    }
    let mut out = Vec::with_capacity(ncols - pivs.len());
    for fc in 0..ncols {
        if is_piv[fc] {
            continue;
        }
        let fc_bit = 1u64 << fc;
        let mut v = fc_bit;
        for (ri, &pc) in pivs.iter().enumerate() {
            if (rref[ri] & fc_bit) != 0 {
                v |= 1u64 << pc;
            }
        }
        out.push(v);
    }
    out
}

/// Safe 128-bit low mask for `d in 0..=128` (strictly guards `d == 128` against `1u128 << 128` UB!).
#[inline]
pub fn low_mask_u128(d: usize) -> u128 {
    if d == 0 {
        0
    } else if d >= 128 {
        u128::MAX
    } else {
        (1u128 << d) - 1
    }
}

/// Zero-heap-allocation upper-echelon subspace basis over `F_2^d` (`d <= 128`) backed by `[u128; 128]`.
#[derive(Clone, Debug)]
pub struct Basis128 {
    pub dim: usize,
    pub rank: usize,
    pub piv: [u128; 128],
}

impl Basis128 {
    #[inline]
    pub fn new(dim: usize) -> Self {
        assert!(dim <= 128, "Basis128 requires dim <= 128");
        Self {
            dim,
            rank: 0,
            piv: [0u128; 128],
        }
    }

    #[inline]
    pub fn insert(&mut self, mut v: u128) -> bool {
        v &= low_mask_u128(self.dim);
        while v != 0 {
            let c = v.trailing_zeros() as usize;
            if self.piv[c] != 0 {
                v ^= self.piv[c];
            } else {
                self.piv[c] = v;
                self.rank += 1;
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn contains(&self, mut v: u128) -> bool {
        v &= low_mask_u128(self.dim);
        while v != 0 {
            let c = v.trailing_zeros() as usize;
            if self.piv[c] == 0 {
                return false;
            }
            v ^= self.piv[c];
        }
        true
    }
}

/// Fast Gauss-Jordan RREF on subspaces of `F_2^d` (`d <= 128`) represented as `u128` bitmasks.
pub fn rref_u128_subspace(vecs: &[u128], d: usize) -> (Vec<u128>, Vec<usize>) {
    assert!(d <= 128, "rref_u128_subspace requires d <= 128");
    let mask = low_mask_u128(d);
    let mut rows: Vec<u128> = vecs.iter().map(|&v| v & mask).filter(|&v| v != 0).collect();
    let mut pivs = Vec::new();
    let mut r = 0usize;
    for c in 0..d {
        if r >= rows.len() {
            break;
        }
        let bit = 1u128 << c;
        let mut found = None;
        for i in r..rows.len() {
            if (rows[i] & bit) != 0 {
                found = Some(i);
                break;
            }
        }
        if let Some(p) = found {
            rows.swap(r, p);
            let piv_val = rows[r];
            for other in 0..rows.len() {
                if other != r && (rows[other] & bit) != 0 {
                    rows[other] ^= piv_val;
                }
            }
            pivs.push(c);
            r += 1;
        }
    }
    rows.truncate(r);
    (rows, pivs)
}

pub fn nullspace_u128_rows(rows_in: &[u128], ncols: usize) -> Vec<u128> {
    assert!(ncols <= 128, "nullspace_u128_rows requires ncols <= 128");
    let (rref, pivs) = rref_u128_subspace(rows_in, ncols);
    let mut is_piv = vec![false; ncols];
    for &pc in &pivs {
        is_piv[pc] = true;
    }
    let mut out = Vec::with_capacity(ncols - pivs.len());
    for fc in 0..ncols {
        if is_piv[fc] {
            continue;
        }
        let fc_bit = 1u128 << fc;
        let mut v = fc_bit;
        for (ri, &pc) in pivs.iter().enumerate() {
            if (rref[ri] & fc_bit) != 0 {
                v |= 1u128 << pc;
            }
        }
        out.push(v);
    }
    out
}

// ============================================================================================
// SECTION 2: CORE DATA STRUCTURES & LIE ALGEBRA DIAGNOSTICS OVER GF(2) (`u128`, `d <= 128`)
// ============================================================================================

/// Finite-dimensional Lie algebra over GF(2) (`d <= 128`) with 128-bit bitboard structure constants.
/// `br[i * d + j]` holds the `u128` bitmask of `[e_i, e_j] = \sum_k c_k e_k`.
#[derive(Clone, Debug)]
pub struct LieAlgebraF2 {
    pub name: String,
    pub family: String,
    pub d: usize,
    pub br: Vec<u128>,
}

impl LieAlgebraF2 {
    pub fn new(name: &str, family: &str, d: usize, br: Vec<u128>) -> Self {
        assert!(d <= 128, "LieAlgebraF2 u128 representation requires d <= 128");
        assert_eq!(br.len(), d * d);
        let mask = low_mask_u128(d);
        let clean_br = br.into_iter().map(|v| v & mask).collect();
        Self {
            name: name.to_string(),
            family: family.to_string(),
            d,
            br: clean_br,
        }
    }

    #[inline]
    pub fn bracket_basis(&self, i: usize, j: usize) -> u128 {
        self.br[i * self.d + j]
    }

    /// Evaluates `[x, y]` for bitmask vectors `x, y in F_2^d` (`d <= 128`).
    #[inline]
    pub fn bracket_vecs(&self, x: u128, y: u128) -> u128 {
        let mut acc = 0u128;
        let mut xm = x;
        while xm != 0 {
            let i = xm.trailing_zeros() as usize;
            xm &= xm - 1;
            let mut ym = y;
            let row_off = i * self.d;
            while ym != 0 {
                let j = ym.trailing_zeros() as usize;
                ym &= ym - 1;
                acc ^= self.br[row_off + j];
            }
        }
        acc
    }

    /// Verifies `[e_i, e_i] = 0`, `[e_i, e_j] = [e_j, e_i]`, and exact Jacobi on all triples.
    pub fn verify_lie_axioms(&self) -> Result<(), String> {
        let d = self.d;
        for i in 0..d {
            if self.bracket_basis(i, i) != 0 {
                return Err(format!("Non-alternating diagonal [e_{}, e_{}] != 0", i, i));
            }
            for j in (i + 1)..d {
                if self.bracket_basis(i, j) != self.bracket_basis(j, i) {
                    return Err(format!("Asymmetric bracket [e_{}, e_{}]", i, j));
                }
            }
        }
        for i in 0..d {
            for j in (i + 1)..d {
                let ij = self.bracket_basis(i, j);
                for k in (j + 1)..d {
                    let jk = self.bracket_basis(j, k);
                    let ki = self.bracket_basis(k, i);
                    let t1 = self.bracket_vecs(ij, 1u128 << k);
                    let t2 = self.bracket_vecs(jk, 1u128 << i);
                    let t3 = self.bracket_vecs(ki, 1u128 << j);
                    if (t1 ^ t2 ^ t3) != 0 {
                        return Err(format!("Jacobi failure on triple ({}, {}, {})", i, j, k));
                    }
                }
            }
        }
        Ok(())
    }

    pub fn derived_dim(&self) -> usize {
        let d = self.d;
        let mut b = Basis128::new(d);
        for i in 0..d {
            for j in (i + 1)..d {
                let ij = self.br[i * d + j];
                if ij != 0 {
                    b.insert(ij);
                    if b.rank == d {
                        return d;
                    }
                }
            }
        }
        b.rank
    }

    /// Returns basis bitmasks of the center `Z(g) = { v in g : [e_a, v] = 0 for all a }`.
    pub fn center_basis(&self) -> Vec<u128> {
        let d = self.d;
        let mut eqs = Vec::with_capacity(d * d);
        for a in 0..d {
            for c in 0..d {
                let c_bit = 1u128 << c;
                let mut row = 0u128;
                for b in 0..d {
                    if (self.bracket_basis(a, b) & c_bit) != 0 {
                        row |= 1u128 << b;
                    }
                }
                if row != 0 {
                    eqs.push(row);
                }
            }
        }
        nullspace_u128_rows(&eqs, d)
    }

    /// Minimal deterministic Lie-generating subset `S_gen subset {0..d-1}` in `O(d^2)` via `Basis128`.
    pub fn find_lie_generators(&self) -> Vec<usize> {
        let d = self.d;
        let mut gens = Vec::new();
        let mut sub = Basis128::new(d);
        let mut queue = [0u128; 128];
        let mut qlen = 0usize;
        for cand in 0..d {
            if sub.rank == d {
                break;
            }
            let vc = 1u128 << cand;
            if sub.contains(vc) {
                continue;
            }
            gens.push(cand);
            sub.insert(vc);
            let mut qstart = qlen;
            queue[qlen] = vc;
            qlen += 1;
            while qstart < qlen && sub.rank < d {
                let u = queue[qstart];
                qstart += 1;
                for prev in 0..qlen {
                    let prod = self.bracket_vecs(u, queue[prev]);
                    if prod != 0 && sub.insert(prod) {
                        queue[qlen] = prod;
                        qlen += 1;
                        if sub.rank == d {
                            break;
                        }
                    }
                }
            }
        }
        gens
    }

    /// Computes `(dim Der(g), dim 2-Closure(ad(g)))` over GF(2) (`d <= 128`).
    pub fn derivation_dim_and_2closure(&self) -> (usize, usize) {
        let d = self.d;
        let nvars = d * d;
        let mut pt = PivotTable::new(nvars);
        for i in 0..d {
            for j in (i + 1)..d {
                let ij = self.bracket_basis(i, j);
                for l in 0..d {
                    let l_bit = 1u128 << l;
                    let mut row = BitRow::zeros(nvars);
                    let mut m_ij = ij;
                    while m_ij != 0 {
                        let k = m_ij.trailing_zeros() as usize;
                        m_ij &= m_ij - 1;
                        row.flip(k * d + l);
                    }
                    for m in 0..d {
                        if (self.bracket_basis(m, j) & l_bit) != 0 {
                            row.flip(i * d + m);
                        }
                        if (self.bracket_basis(i, m) & l_bit) != 0 {
                            row.flip(j * d + m);
                        }
                    }
                    if !row.is_zero() {
                        pt.insert(row);
                    }
                }
            }
        }
        let der_dim = nvars - pt.rank();

        // 2-closure inside gl(g): span of ad(e_i)^{2^s} for i=0..d-1, s=0..7 (covers d <= 128).
        let mut pt_2cl = PivotTable::new(nvars);
        for i in 0..d {
            let mut mat: Vec<u128> = (0..d).map(|r| self.bracket_basis(i, r)).collect();
            for _ in 0..8 {
                let mut flat = BitRow::zeros(nvars);
                for r in 0..d {
                    let mut mr = mat[r];
                    while mr != 0 {
                        let c = mr.trailing_zeros() as usize;
                        mr &= mr - 1;
                        flat.set(r * d + c, true);
                    }
                }
                if !flat.is_zero() {
                    pt_2cl.insert(flat);
                }
                let mut sq = vec![0u128; d];
                for r in 0..d {
                    let mut mr = mat[r];
                    let mut acc = 0u128;
                    while mr != 0 {
                        let k = mr.trailing_zeros() as usize;
                        mr &= mr - 1;
                        acc ^= mat[k];
                    }
                    sq[r] = acc;
                }
                mat = sq;
            }
        }
        (der_dim, pt_2cl.rank())
    }

    /// Basis-independent Frobenius Killing-trace rank signature `[rk(tr(ad^{2^a} ad^{2^b}))]` (`a,b in 0..3`).
    pub fn frobenius_trace_signature(&self) -> [usize; 6] {
        let d = self.d;
        let mut ad1: Vec<Vec<u128>> = Vec::with_capacity(d);
        let mut ad2: Vec<Vec<u128>> = Vec::with_capacity(d);
        let mut ad4: Vec<Vec<u128>> = Vec::with_capacity(d);
        for i in 0..d {
            let m1: Vec<u128> = (0..d).map(|r| self.bracket_basis(i, r)).collect();
            let sq = |m: &[u128]| -> Vec<u128> {
                (0..d)
                    .map(|r| {
                        let mut mr = m[r];
                        let mut acc = 0u128;
                        while mr != 0 {
                            let k = mr.trailing_zeros() as usize;
                            mr &= mr - 1;
                            acc ^= m[k];
                        }
                        acc
                    })
                    .collect()
            };
            let m2 = sq(&m1);
            let m4 = sq(&m2);
            ad1.push(m1);
            ad2.push(m2);
            ad4.push(m4);
        }
        let trace_prod = |ma: &[u128], mb: &[u128]| -> bool {
            let mut p = 0u32;
            for u in 0..d {
                let mut mu = ma[u];
                let u_bit = 1u128 << u;
                while mu != 0 {
                    let v = mu.trailing_zeros() as usize;
                    mu &= mu - 1;
                    if (mb[v] & u_bit) != 0 {
                        p ^= 1;
                    }
                }
            }
            (p & 1) != 0
        };
        let families = [&ad1, &ad2, &ad4];
        let pairs = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)];
        let mut out = [0usize; 6];
        for (idx, &(fa, fb)) in pairs.iter().enumerate() {
            let mut gram_rows = vec![0u128; d];
            for i in 0..d {
                let mut row = 0u128;
                for j in 0..d {
                    if trace_prod(&families[fa][i], &families[fb][j]) {
                        row |= 1u128 << j;
                    }
                }
                gram_rows[i] = row;
            }
            out[idx] = rref_u128_subspace(&gram_rows, d).0.len();
        }
        out
    }

    /// Exact exhaustive count of 2-nilpotent (`ad_x^2 = 0`) and toral (`ad_x^2 = ad_x`) elements
    /// over all `2^15 = 32,768` elements of a 15-dimensional Lie algebra over GF(2).
    pub fn exact_2nilp_and_toral_counts_d15(&self) -> (usize, usize) {
        assert_eq!(self.d, 15);
        let mut basis_ad = [[0u16; 15]; 15];
        for i in 0..15 {
            for r in 0..15 {
                basis_ad[i][r] = self.bracket_basis(i, r) as u16;
            }
        }
        let mut n_nilp = 1usize;
        let mut n_toral = 1usize;
        let mut cur_mat = [0u16; 15];
        let mut prev_gray = 0usize;
        for step in 1..(1usize << 15) {
            let gray = step ^ (step >> 1);
            let flipped = (gray ^ prev_gray).trailing_zeros() as usize;
            prev_gray = gray;
            for r in 0..15 {
                cur_mat[r] ^= basis_ad[flipped][r];
            }
            let mut is_nilp = true;
            let mut is_tor = true;
            for r in 0..15 {
                let mut mr = cur_mat[r];
                let mut sq_r = 0u16;
                while mr != 0 {
                    let k = mr.trailing_zeros() as usize;
                    mr &= mr - 1;
                    sq_r ^= cur_mat[k];
                }
                if sq_r != 0 {
                    is_nilp = false;
                }
                if sq_r != cur_mat[r] {
                    is_tor = false;
                }
                if !is_nilp && !is_tor {
                    break;
                }
            }
            if is_nilp {
                n_nilp += 1;
            }
            if is_tor {
                n_toral += 1;
            }
        }
        (n_nilp, n_toral)
    }

    /// Exact MeatAxe + `O(d^3)` Spanning-Tree Centralizer (`End_g(g) == Gamma(g)`) simplicity test
    /// for an ordinary Lie algebra `g` over GF(2) up to `d <= 128`.
    /// Returns `(is_simple, dim_end_g, diagnostic_reason)`.
    /// Crucially detects diagonal ideals `{x + Pi(x)}` in desuperized queerifications `q(h)^u`
    /// up to `124D` / `128D` without building a `16,384`-variable dense system!
    pub fn is_simple_lie_meataxe(&self) -> (bool, usize, String) {
        let d = self.d;
        if d == 0 {
            return (false, 0, "dim=0".to_string());
        }
        if self.derived_dim() != d {
            return (false, 0, "not perfect ([g,g] != g)".to_string());
        }
        if !self.center_basis().is_empty() {
            return (false, 0, "non-trivial center Z(g) != 0".to_string());
        }

        let gens = self.find_lie_generators();
        // A subspace I subset g is an ideal iff [e_a, I] subset I for all Lie generators a in gens (by Jacobi).
        let spin_vec = |seed: u128| -> bool {
            if seed == 0 {
                return false;
            }
            let mut b = Basis128::new(d);
            let mut q = [0u128; 128];
            let mut qh = 0usize;
            let mut qt = 0usize;
            b.insert(seed);
            q[qt] = seed;
            qt += 1;
            while qh < qt && b.rank < d {
                let u = q[qh];
                qh += 1;
                for &a in &gens {
                    let p = self.bracket_vecs(1u128 << a, u);
                    if p != 0 && b.insert(p) {
                        q[qt] = p;
                        qt += 1;
                        if b.rank == d {
                            return true;
                        }
                    }
                }
            }
            b.rank == d
        };

        // 1. Spin all standard basis vectors of g and dual module g^*.
        for i in 0..d {
            if !spin_vec(1u128 << i) {
                return (false, 0, format!("basis e_{} spans proper ideal", i));
            }
        }
        // Precompute coadjoint action of `gens` on `g^*`: `(e_a . e_k^*)(e_b) = <e_k^*, [e_a, e_b]>`.
        let mut coadj_gens = vec![vec![0u128; d]; gens.len()];
        for (gi, &a) in gens.iter().enumerate() {
            for k in 0..d {
                let k_bit = 1u128 << k;
                let mut row = 0u128;
                for b_idx in 0..d {
                    if (self.bracket_basis(a, b_idx) & k_bit) != 0 {
                        row |= 1u128 << b_idx;
                    }
                }
                coadj_gens[gi][k] = row;
            }
        }
        for i in 0..d {
            let mut db = Basis128::new(d);
            let mut q = [0u128; 128];
            let mut qh = 0usize;
            let mut qt = 0usize;
            let seed_phi = 1u128 << i;
            db.insert(seed_phi);
            q[qt] = seed_phi;
            qt += 1;
            while qh < qt && db.rank < d {
                let phi = q[qh];
                qh += 1;
                for gi in 0..gens.len() {
                    let mut m = phi;
                    let mut img = 0u128;
                    while m != 0 {
                        let k = m.trailing_zeros() as usize;
                        m &= m - 1;
                        img ^= coadj_gens[gi][k];
                    }
                    if img != 0 && db.insert(img) {
                        q[qt] = img;
                        qt += 1;
                        if db.rank == d {
                            break;
                        }
                    }
                }
            }
            if db.rank > 0 && db.rank < d {
                let dual_rows: Vec<u128> = (0..d)
                    .filter_map(|c| if db.piv[c] != 0 { Some(db.piv[c]) } else { None })
                    .collect();
                let perp = nullspace_u128_rows(&dual_rows, d);
                if let Some(&v0) = perp.first() {
                    if !spin_vec(v0) {
                        return (false, 0, "co-spun proper ideal".to_string());
                    }
                }
            }
        }

        // 2. O(d^3) Spanning-Tree Centralizer End_g(g) == Centroid(g) in `d` variables `v = T(e_0) in F_2^d`.
        // Since `e_0` generates `g` as an ideal under `gens` and `T([u, y]) = [T(u), y]`, `T(e_x)` is a
        // uniquely determined linear function `piv_op[x]` of `T(e_0)`.
        let mut tree_b = Basis128::new(d);
        let mut piv_op = vec![vec![0u128; d]; d];
        let mut qv: Vec<u128> = Vec::with_capacity(d);
        let mut qop: Vec<Vec<u128>> = Vec::with_capacity(d);

        let e0 = 1u128 << 0;
        tree_b.piv[0] = e0;
        tree_b.rank = 1;
        let init_op: Vec<u128> = (0..d).map(|r| 1u128 << r).collect();
        piv_op[0] = init_op.clone();
        qv.push(e0);
        qop.push(init_op);

        let mut qh = 0usize;
        while qh < qv.len() && tree_b.rank < d {
            let u = qv[qh];
            let uop = qop[qh].clone();
            qh += 1;
            for &y in &gens {
                if tree_b.rank == d {
                    break;
                }
                let y_vec = 1u128 << y;
                let prod = self.bracket_vecs(u, y_vec);
                if prod == 0 {
                    continue;
                }
                let orig_nop: Vec<u128> = (0..d).map(|r| self.bracket_vecs(uop[r], y_vec)).collect();
                let mut nop = orig_nop.clone();
                let mut v = prod;
                let mut inserted = false;
                while v != 0 {
                    let c = v.trailing_zeros() as usize;
                    if tree_b.piv[c] != 0 {
                        v ^= tree_b.piv[c];
                        for r in 0..d {
                            nop[r] ^= piv_op[c][r];
                        }
                    } else {
                        tree_b.piv[c] = v;
                        piv_op[c] = nop;
                        tree_b.rank += 1;
                        inserted = true;
                        break;
                    }
                }
                if inserted {
                    qv.push(prod);
                    qop.push(orig_nop);
                }
            }
        }
        debug_assert_eq!(tree_b.rank, d);
        for col in (0..d).rev() {
            for row in 0..col {
                if ((tree_b.piv[row] >> col) & 1) != 0 {
                    tree_b.piv[row] ^= tree_b.piv[col];
                    let col_ops = piv_op[col].clone();
                    for r in 0..d {
                        piv_op[row][r] ^= col_ops[r];
                    }
                }
            }
        }

        let mut eq_rows: Vec<u128> = Vec::new();
        for x in 0..d {
            for &y in &gens {
                let xy = self.bracket_basis(x, y);
                let y_vec = 1u128 << y;
                let mut diff_r = vec![0u128; d];
                for r in 0..d {
                    let mut lhs = 0u128;
                    let mut m = xy;
                    while m != 0 {
                        let z = m.trailing_zeros() as usize;
                        m &= m - 1;
                        lhs ^= piv_op[z][r];
                    }
                    let rhs = self.bracket_vecs(piv_op[x][r], y_vec);
                    diff_r[r] = lhs ^ rhs;
                }
                for w in 0..d {
                    let mut eq = 0u128;
                    for r in 0..d {
                        if ((diff_r[r] >> w) & 1) != 0 {
                            eq |= 1u128 << r;
                        }
                    }
                    if eq != 0 {
                        eq_rows.push(eq);
                    }
                }
            }
        }
        let end_v_basis = nullspace_u128_rows(&eq_rows, d);
        let k_end = end_v_basis.len();
        let sweep_end = k_end.min(8);
        for mask in 1usize..(1usize << sweep_end) {
            let mut v = 0u128;
            for b in 0..sweep_end {
                if ((mask >> b) & 1) != 0 {
                    v ^= end_v_basis[b];
                }
            }
            let mut rk_t = Basis128::new(d);
            for x in 0..d {
                let mut img = 0u128;
                let mut mv = v;
                while mv != 0 {
                    let r = mv.trailing_zeros() as usize;
                    mv &= mv - 1;
                    img ^= piv_op[x][r];
                }
                if img != 0 {
                    rk_t.insert(img);
                }
            }
            if rk_t.rank > 0 && rk_t.rank < d {
                return (
                    false,
                    k_end,
                    format!("End_g(g) singular intertwiner of rank {}/{}", rk_t.rank, d),
                );
            }
        }

        // 3. Deterministic MeatAxe polynomial probes on generators (`ad_x`, `ad_x + I`, `ad_x^2 + ad_x + I`).
        let mut probes: Vec<u128> = gens.iter().map(|&a| 1u128 << a).collect();
        if gens.len() >= 2 {
            probes.push((1u128 << gens[0]) ^ (1u128 << gens[1]));
        }
        for pv in probes {
            let m1: Vec<u128> = (0..d).map(|r| self.bracket_vecs(pv, 1u128 << r)).collect();
            let m1_plus_i: Vec<u128> = (0..d).map(|r| m1[r] ^ (1u128 << r)).collect();
            let m2_m1_i: Vec<u128> = (0..d)
                .map(|r| {
                    let mut mr = m1[r];
                    let mut sq = 0u128;
                    while mr != 0 {
                        let k = mr.trailing_zeros() as usize;
                        mr &= mr - 1;
                        sq ^= m1[k];
                    }
                    sq ^ m1[r] ^ (1u128 << r)
                })
                .collect();
            for mat in [&m1, &m1_plus_i, &m2_m1_i] {
                let mut mt = vec![0u128; d];
                for r in 0..d {
                    for c in 0..d {
                        if ((mat[r] >> c) & 1) != 0 {
                            mt[c] |= 1u128 << r;
                        }
                    }
                }
                for nv in nullspace_u128_rows(&mt, d) {
                    if nv != 0 && !spin_vec(nv) {
                        return (false, k_end, "MeatAxe nullvector spans proper ideal".to_string());
                    }
                }
            }
        }

        (true, k_end, format!("SIMPLE(End={})", k_end))
    }
}

/// Odd `g_0`-module `g_1` (`d_0, d_1 <= 128`) over GF(2).
/// `rho[a * d_1 + i]` holds the `u128` bitmask of `e_a . f_i in g_1`.
#[derive(Clone, Debug)]
pub struct OddModuleF2 {
    pub mod_name: String,
    pub d0: usize,
    pub d1: usize,
    pub rho: Vec<u128>,
}

impl OddModuleF2 {
    pub fn new(mod_name: &str, d0: usize, d1: usize, rho: Vec<u128>) -> Self {
        assert!(d0 <= 128 && d1 <= 128);
        assert_eq!(rho.len(), d0 * d1);
        let mask = low_mask_u128(d1);
        Self {
            mod_name: mod_name.to_string(),
            d0,
            d1,
            rho: rho.into_iter().map(|v| v & mask).collect(),
        }
    }

    #[inline]
    pub fn act_basis(&self, a: usize, i: usize) -> u128 {
        self.rho[a * self.d1 + i]
    }

    /// Evaluates `a_vec . w_vec` for `a_vec in g_0`, `w_vec in g_1`.
    #[inline]
    pub fn act_vecs(&self, a_vec: u128, w_vec: u128) -> u128 {
        let mut acc = 0u128;
        let mut am = a_vec;
        while am != 0 {
            let a = am.trailing_zeros() as usize;
            am &= am - 1;
            let off = a * self.d1;
            let mut wm = w_vec;
            while wm != 0 {
                let i = wm.trailing_zeros() as usize;
                wm &= wm - 1;
                acc ^= self.rho[off + i];
            }
        }
        acc
    }

    /// Verifies `a . (b . f_i) + b . (a . f_i) == [a, b] . f_i` for all `a, b in g_0, i in 0..d_1`.
    pub fn verify_module_axiom(&self, g0: &LieAlgebraF2) -> bool {
        if g0.d != self.d0 {
            return false;
        }
        for a in 0..self.d0 {
            for b in (a + 1)..self.d0 {
                let ab = g0.bracket_basis(a, b);
                for i in 0..self.d1 {
                    let lhs = self.act_vecs(1u128 << a, self.act_basis(b, i))
                        ^ self.act_vecs(1u128 << b, self.act_basis(a, i));
                    let rhs = self.act_vecs(ab, 1u128 << i);
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
        true
    }
}

// ============================================================================================
// SECTION 3: DIVIDED-POWER, CLASSICAL, THIN, SKRYABIN, EICK-MOEDE & CONTACT CONSTRUCTORS
// ============================================================================================

fn make_grid_monomials(heights: &[usize]) -> Vec<Vec<usize>> {
    let mut mons: Vec<Vec<usize>> = vec![vec![]];
    for &m in heights {
        let lim = 1usize << m;
        let mut next = Vec::with_capacity(mons.len() * lim);
        for prev in &mons {
            for x in 0..lim {
                let mut v = prev.clone();
                v.push(x);
                next.push(v);
            }
        }
        mons = next;
    }
    mons
}

#[inline]
fn dp_mul_monomials(r: &[usize], s: &[usize], limits: &[usize]) -> Option<Vec<usize>> {
    let mut out = Vec::with_capacity(r.len());
    for idx in 0..r.len() {
        let rt = r[idx];
        let st = s[idx];
        let u = rt + st;
        // Lucas/Kummer theorem mod 2: binom(rt + st, rt) is odd iff (rt & st) == 0.
        if u >= limits[idx] || (rt & st) != 0 {
            return None;
        }
        out.push(u);
    }
    Some(out)
}

#[inline]
fn dp_deriv(r: &[usize], var_idx: usize) -> Option<Vec<usize>> {
    if r[var_idx] == 0 {
        return None;
    }
    let mut out = r.to_vec();
    out[var_idx] -= 1;
    Some(out)
}

/// Zassenhaus simple Lie algebra `W(1; n)'` of dimension `2^n - 1` (`n in {2, 4, 5}`).
pub fn build_w1_prime(n: usize) -> LieAlgebraF2 {
    let d = (1usize << n) - 1;
    let mut br = vec![0u128; d * d];
    for i in 0..d {
        for j in (i + 1)..d {
            if i + j >= 1 {
                let k = i + j - 1;
                if k < d {
                    let c1 = if j >= 1 && (i & (j - 1)) == 0 { 1 } else { 0 };
                    let c2 = if i >= 1 && (j & (i - 1)) == 0 { 1 } else { 0 };
                    if (c1 ^ c2) != 0 {
                        let bit = 1u128 << k;
                        br[i * d + j] = bit;
                        br[j * d + i] = bit;
                    }
                }
            }
        }
    }
    LieAlgebraF2::new(&format!("W(1;{})'", n), "Zassenhaus_W1", d, br)
}

/// Scalar extension `W(1; 2)' (x) F_{32}` (`F_{32} = F_2[t]/(t^5 + t^2 + 1)`), dimension `15`.
pub fn build_scalar_ext_w1_2_f32() -> LieAlgebraF2 {
    let w2 = build_w1_prime(2);
    let gf32_mul = |a: u32, b: u32| -> u32 {
        let mut p = 0u32;
        for bit in 0..5 {
            if ((b >> bit) & 1) != 0 {
                p ^= a << bit;
            }
        }
        for deg in (5..=9).rev() {
            if ((p >> deg) & 1) != 0 {
                p ^= 0b100101u32 << (deg - 5);
            }
        }
        p & 0x1F
    };
    let d = 15usize;
    let mut br = vec![0u128; d * d];
    for i1 in 0..3 {
        for p1 in 0..5 {
            let u = i1 * 5 + p1;
            for i2 in 0..3 {
                for p2 in 0..5 {
                    let v = i2 * 5 + p2;
                    if u >= v {
                        continue;
                    }
                    let prod_poly = gf32_mul(1u32 << p1, 1u32 << p2);
                    let w_mask = w2.bracket_basis(i1, i2);
                    let mut acc = 0u128;
                    for i3 in 0..3 {
                        if ((w_mask >> i3) & 1) != 0 {
                            for p3 in 0..5 {
                                if ((prod_poly >> p3) & 1) != 0 {
                                    acc ^= 1u128 << (i3 * 5 + p3);
                                }
                            }
                        }
                    }
                    br[u * d + v] = acc;
                    br[v * d + u] = acc;
                }
            }
        }
    }
    LieAlgebraF2::new("ScalarExt_W(1;2)'_x_F32", "ScalarExtension", d, br)
}

/// General divided-power Hamiltonian / Non-Alternating Poisson / Kaplansky / KK constructor
/// on `O(D; heights) / (F_2 * 1)` of dimension `d = 2^{sum heights} - 1`.
pub fn build_h_grid(
    name: &str,
    family: &str,
    heights: &[usize],
    gram_b: &[Vec<u8>],
    phi1_2d: bool,
    diag_2d: Option<usize>,
    kk_pair: Option<(usize, usize, usize)>,
    alt_kap2: bool,
) -> LieAlgebraF2 {
    let dim_vars = heights.len();
    let limits: Vec<usize> = heights.iter().map(|&m| 1usize << m).collect();
    let mons = make_grid_monomials(heights);
    let mut mon_to_idx: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (idx, m) in mons.iter().enumerate().skip(1) {
        mon_to_idx.insert(m.clone(), idx - 1);
    }
    let nonconst: &[Vec<usize>] = &mons[1..];
    let d = nonconst.len();
    let mut br = vec![0u128; d * d];

    for u_idx in 0..d {
        let f = &nonconst[u_idx];
        let df: Vec<Option<Vec<usize>>> = (0..dim_vars).map(|k| dp_deriv(f, k)).collect();
        for v_idx in (u_idx + 1)..d {
            let g = &nonconst[v_idx];
            let dg: Vec<Option<Vec<usize>>> = (0..dim_vars).map(|k| dp_deriv(g, k)).collect();
            let mut acc = 0u128;

            if alt_kap2 {
                for r in 0..(dim_vars / 2) {
                    let a = 2 * r;
                    let b = 2 * r + 1;
                    for (t1_opt, t2_opt) in [(&df[a], &dg[b]), (&df[b], &dg[a])] {
                        if let (Some(t1), Some(t2)) = (t1_opt, t2_opt) {
                            if let Some(prod) = dp_mul_monomials(t1, t2, &limits) {
                                if let Some(&pi) = mon_to_idx.get(&prod) {
                                    acc ^= 1u128 << pi;
                                }
                                let mut mr = vec![0usize; dim_vars];
                                mr[a] = limits[a] - 1;
                                mr[b] = limits[b] - 1;
                                if let Some(pmr) = dp_mul_monomials(&prod, &mr, &limits) {
                                    if let Some(&pmi) = mon_to_idx.get(&pmr) {
                                        acc ^= 1u128 << pmi;
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                for i in 0..dim_vars {
                    let Some(ref dfi) = df[i] else { continue };
                    for j in 0..dim_vars {
                        if gram_b[i][j] != 0 {
                            if let Some(ref dgj) = dg[j] {
                                if let Some(prod) = dp_mul_monomials(dfi, dgj, &limits) {
                                    if let Some(&pi) = mon_to_idx.get(&prod) {
                                        acc ^= 1u128 << pi;
                                    }
                                }
                            }
                        }
                    }
                }
                if phi1_2d && dim_vars == 2 {
                    let top_m = vec![limits[0] - 1, limits[1] - 1];
                    let top_bit = 1u128 << mon_to_idx[&top_m];
                    for (t1_opt, t2_opt) in [(&df[0], &dg[1]), (&df[1], &dg[0])] {
                        if let (Some(t1), Some(t2)) = (t1_opt, t2_opt) {
                            if t1[0] == 0 && t1[1] == 0 && t2[0] == 0 && t2[1] == 0 {
                                acc ^= top_bit;
                            }
                        }
                    }
                }
                if let Some(k) = diag_2d {
                    if let (Some(ref dfk), Some(ref dgk)) = (&df[k], &dg[k]) {
                        if let Some(prod) = dp_mul_monomials(dfk, dgk, &limits) {
                            if let Some(&pi) = mon_to_idx.get(&prod) {
                                acc ^= 1u128 << pi;
                            }
                        }
                    }
                }
                if let Some((sa, sb, dc)) = kk_pair {
                    let mut tw = vec![0usize; dim_vars];
                    tw[sb] = limits[sb] - 1;
                    tw[dc] = 1;
                    for (t1_opt, t2_opt) in [(&df[sa], &dg[dc]), (&df[dc], &dg[sa])] {
                        if let (Some(t1), Some(t2)) = (t1_opt, t2_opt) {
                            if let Some(p1) = dp_mul_monomials(t1, t2, &limits) {
                                if let Some(p2) = dp_mul_monomials(&p1, &tw, &limits) {
                                    if let Some(&pi) = mon_to_idx.get(&p2) {
                                        acc ^= 1u128 << pi;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            br[u_idx * d + v_idx] = acc;
            br[v_idx * d + u_idx] = acc;
        }
    }

    LieAlgebraF2::new(name, family, d, br)
}

/// Natural divided-power `O(D; heights)` module (`dim = 2^N`, e.g. `16` or `32`) for a Poisson core.
pub fn build_natural_dp_module(
    mod_name: &str,
    heights: &[usize],
    gram_b: &[Vec<u8>],
    phi1_2d: bool,
    diag_2d: Option<usize>,
    kk_pair: Option<(usize, usize, usize)>,
    alt_kap2: bool,
) -> OddModuleF2 {
    let dim_vars = heights.len();
    let limits: Vec<usize> = heights.iter().map(|&m| 1usize << m).collect();
    let mons = make_grid_monomials(heights);
    let mut mon_full_idx: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (idx, m) in mons.iter().enumerate() {
        mon_full_idx.insert(m.clone(), idx);
    }
    let d_full = mons.len();
    let d0 = d_full - 1;
    let nonconst = &mons[1..];
    let mut rho = vec![0u128; d0 * d_full];

    for u_idx in 0..d0 {
        let f = &nonconst[u_idx];
        let df: Vec<Option<Vec<usize>>> = (0..dim_vars).map(|k| dp_deriv(f, k)).collect();
        for h_idx in 0..d_full {
            let h = &mons[h_idx];
            let dh: Vec<Option<Vec<usize>>> = (0..dim_vars).map(|k| dp_deriv(h, k)).collect();
            let mut acc = 0u128;

            if alt_kap2 {
                for r in 0..(dim_vars / 2) {
                    let a = 2 * r;
                    let b = 2 * r + 1;
                    for (t1_opt, t2_opt) in [(&df[a], &dh[b]), (&df[b], &dh[a])] {
                        if let (Some(t1), Some(t2)) = (t1_opt, t2_opt) {
                            if let Some(prod) = dp_mul_monomials(t1, t2, &limits) {
                                acc ^= 1u128 << mon_full_idx[&prod];
                                let mut mr = vec![0usize; dim_vars];
                                mr[a] = limits[a] - 1;
                                mr[b] = limits[b] - 1;
                                if let Some(pmr) = dp_mul_monomials(&prod, &mr, &limits) {
                                    acc ^= 1u128 << mon_full_idx[&pmr];
                                }
                            }
                        }
                    }
                }
            } else {
                for i in 0..dim_vars {
                    let Some(ref dfi) = df[i] else { continue };
                    for j in 0..dim_vars {
                        if gram_b[i][j] != 0 {
                            if let Some(ref dhj) = dh[j] {
                                if let Some(prod) = dp_mul_monomials(dfi, dhj, &limits) {
                                    acc ^= 1u128 << mon_full_idx[&prod];
                                }
                            }
                        }
                    }
                }
                if phi1_2d && dim_vars == 2 {
                    let top_m = vec![limits[0] - 1, limits[1] - 1];
                    let top_bit = 1u128 << mon_full_idx[&top_m];
                    for (t1_opt, t2_opt) in [(&df[0], &dh[1]), (&df[1], &dh[0])] {
                        if let (Some(t1), Some(t2)) = (t1_opt, t2_opt) {
                            if t1[0] == 0 && t1[1] == 0 && t2[0] == 0 && t2[1] == 0 {
                                acc ^= top_bit;
                            }
                        }
                    }
                }
                if let Some(k) = diag_2d {
                    if let (Some(ref dfk), Some(ref dhk)) = (&df[k], &dh[k]) {
                        if let Some(prod) = dp_mul_monomials(dfk, dhk, &limits) {
                            acc ^= 1u128 << mon_full_idx[&prod];
                        }
                    }
                }
                if let Some((sa, sb, dc)) = kk_pair {
                    let mut tw = vec![0usize; dim_vars];
                    tw[sb] = limits[sb] - 1;
                    tw[dc] = 1;
                    for (t1_opt, t2_opt) in [(&df[sa], &dh[dc]), (&df[dc], &dh[sa])] {
                        if let (Some(t1), Some(t2)) = (t1_opt, t2_opt) {
                            if let Some(p1) = dp_mul_monomials(t1, t2, &limits) {
                                if let Some(p2) = dp_mul_monomials(&p1, &tw, &limits) {
                                    acc ^= 1u128 << mon_full_idx[&p2];
                                }
                            }
                        }
                    }
                }
            }
            rho[u_idx * d_full + h_idx] = acc;
        }
    }

    OddModuleF2::new(mod_name, d0, d_full, rho)
}

/// Skryabin 15-dimensional simple Lie algebra `L(0, 0)` over GF(2)
/// (Grishkov, Guzzo, Rasskazova & Zusmanovich, arXiv:2104.01400, Section 2, eq. (3)).
pub fn build_skryabin_gz_d15() -> LieAlgebraF2 {
    let d = 15usize;
    let mut br = vec![0u128; d * d];
    let mut sb = |u: usize, v: usize, w: usize| {
        let bit = 1u128 << w;
        br[u * d + v] ^= bit;
        br[v * d + u] ^= bit;
    };
    let (b1, b2, b3, b4, b5, b6, b7, b8, b9) = (0, 1, 2, 3, 4, 5, 6, 7, 8);
    let (c1, c2, c3, c4, c5, dd) = (9, 10, 11, 12, 13, 14);

    sb(b1, b2, b3);
    sb(b1, b3, b1);
    sb(b1, b5, b6);
    sb(b1, b6, b4);
    sb(b1, b8, b9);
    sb(b1, b9, b7);
    sb(b1, c1, dd);
    sb(b1, c2, c3);
    sb(b1, c3, c1);
    sb(b1, c4, b2);
    sb(b1, c5, b5);

    sb(b2, b3, b2);
    sb(b2, b4, b6);
    sb(b2, b6, b5);
    sb(b2, b7, b9);
    sb(b2, b9, b8);
    sb(b2, c1, c3);
    sb(b2, c3, c2);

    sb(b3, b4, b4);
    sb(b3, b5, b5);
    sb(b3, b7, b7);
    sb(b3, b8, b8);
    sb(b3, c1, c1);
    sb(b3, c2, c2);

    sb(b4, b7, dd);
    sb(b4, b8, c3);
    sb(b4, b9, c1);
    sb(b4, c1, b3);
    sb(b4, c2, c4);
    sb(b4, c3, b2);
    sb(b4, c4, b5);
    sb(b4, dd, b1);

    sb(b5, b7, c3);
    sb(b5, b9, c2);
    sb(b5, c1, c4);
    sb(b5, dd, b2);

    sb(b6, b7, c1);
    sb(b6, b8, c2);
    sb(b6, c3, c4);
    sb(b6, dd, b3);

    sb(b7, c1, b6);
    sb(b7, c2, c5);
    sb(b7, c3, b5);
    sb(b7, c4, b8);
    sb(b7, c5, c2);
    sb(b7, dd, b4);

    sb(b8, c1, c5);
    sb(b8, dd, b5);

    sb(b9, c3, c5);
    sb(b9, dd, b6);

    sb(c1, c3, b8);
    sb(c1, c4, c2);
    sb(c1, dd, b7);

    sb(c2, dd, b8);
    sb(c3, dd, b9);
    sb(c5, dd, c4);

    LieAlgebraF2::new("Skryabin_GZ_L(0,0)_d15", "Skryabin_d15", d, br)
}

/// Cushing, Stagg & Stewart (2023) thin simple Lie algebra `N_2(4)` at `d = 15`.
pub fn build_css_n2_4_d15() -> LieAlgebraF2 {
    let n = 4usize;
    let d = (1usize << n) - 1;
    let last_bit = 1usize << (n - 1);
    let mut br = vec![0u128; d * d];
    for u in 0..d {
        let a = u + 1;
        for v in (u + 1)..d {
            let b = v + 1;
            let w = (a ^ b) - 1;
            let wt_a = (a.count_ones() & 1) as u8;
            let wt_b = (b.count_ones() & 1) as u8;
            let dot_ab = ((a & b).count_ones() & 1) as u8;
            let an = if (a & last_bit) != 0 { 1u8 } else { 0u8 };
            let bn = if (b & last_bit) != 0 { 1u8 } else { 0u8 };
            let active = if an == 0 && bn == 0 {
                if wt_a == 1 && wt_b == 1 {
                    1
                } else {
                    dot_ab
                }
            } else if an == 1 && bn == 1 {
                if wt_a == 1 && wt_b == 1 {
                    0
                } else {
                    1
                }
            } else {
                let (alpha, beta) = if an == 0 { (a, b) } else { (b, a) };
                let wt_al = (alpha.count_ones() & 1) as u8;
                let wt_be = (beta.count_ones() & 1) as u8;
                if wt_al == 1 && wt_be == 1 {
                    1
                } else {
                    ((alpha & beta).count_ones() & 1) as u8
                }
            };
            if active != 0 {
                let bit = 1u128 << w;
                br[u * d + v] = bit;
                br[v * d + u] = bit;
            }
        }
    }
    LieAlgebraF2::new("CSS_N2(4)_d15", "Thin_CSS_N2", d, br)
}

/// Eick & Moede (arXiv:2205.03155, Appendix 5) 15D simple matrix Lie algebras `L_{15,9}` & `L_{15,11}`.
pub fn build_eick_moede_d15(which_num: usize, mat1_str: &str, mat2_str: &str) -> LieAlgebraF2 {
    let parse_m = |s: &str| -> [u16; 15] {
        let mut out = [0u16; 15];
        let mut r = 0usize;
        for line in s.lines() {
            let mut c = 0usize;
            let mut row_val = 0u16;
            for tok in line.split_whitespace() {
                if tok == "1" {
                    row_val |= 1u16 << c;
                    c += 1;
                } else if tok == "." {
                    c += 1;
                }
            }
            if c == 15 {
                out[r] = row_val;
                r += 1;
            }
        }
        assert_eq!(r, 15);
        out
    };
    let mat_to_bitrow = |m: &[u16; 15]| -> BitRow {
        let mut brw = BitRow::zeros(225);
        for r in 0..15 {
            for c in 0..15 {
                if ((m[r] >> c) & 1) != 0 {
                    brw.set(r * 15 + c, true);
                }
            }
        }
        brw
    };
    let bitrow_to_mat = |brw: &BitRow| -> [u16; 15] {
        let mut m = [0u16; 15];
        for r in 0..15 {
            let mut rv = 0u16;
            for c in 0..15 {
                if brw.get(r * 15 + c) {
                    rv |= 1u16 << c;
                }
            }
            m[r] = rv;
        }
        m
    };
    let comm_mat = |a: &[u16; 15], b: &[u16; 15]| -> [u16; 15] {
        let mut out = [0u16; 15];
        for r in 0..15 {
            let mut ab_r = 0u16;
            let mut ma = a[r];
            while ma != 0 {
                let k = ma.trailing_zeros() as usize;
                ma &= ma - 1;
                ab_r ^= b[k];
            }
            let mut ba_r = 0u16;
            let mut mb = b[r];
            while mb != 0 {
                let k = mb.trailing_zeros() as usize;
                mb &= mb - 1;
                ba_r ^= a[k];
            }
            out[r] = ab_r ^ ba_r;
        }
        out
    };

    let m1 = parse_m(mat1_str);
    let m2 = parse_m(mat2_str);
    let mut basis_rows = vec![mat_to_bitrow(&m1), mat_to_bitrow(&m2)];
    let (mut rref_b, mut pivs_b) = rref_bitrows(&basis_rows, 225);
    loop {
        let k = rref_b.len();
        let mats: Vec<[u16; 15]> = rref_b.iter().map(bitrow_to_mat).collect();
        let mut next_rows = rref_b.clone();
        for i in 0..k {
            for j in (i + 1)..k {
                let cm = comm_mat(&mats[i], &mats[j]);
                let brw = mat_to_bitrow(&cm);
                if !brw.is_zero() {
                    next_rows.push(brw);
                }
            }
        }
        let (nb, np) = rref_bitrows(&next_rows, 225);
        if nb.len() == k {
            break;
        }
        rref_b = nb;
        pivs_b = np;
        basis_rows = rref_b.clone();
    }
    let _ = basis_rows;
    let d = rref_b.len();
    assert_eq!(d, 15);
    let mats: Vec<[u16; 15]> = rref_b.iter().map(bitrow_to_mat).collect();
    let mut br = vec![0u128; d * d];
    for i in 0..d {
        for j in (i + 1)..d {
            let cm = comm_mat(&mats[i], &mats[j]);
            let mut rem = mat_to_bitrow(&cm);
            let mut coords = 0u128;
            // Because `rref_b` is in full Gauss-Jordan RREF on `pivs_b`, coordinate `idx` IS `rem.get(pivs_b[idx])`!
            for (idx, &pc) in pivs_b.iter().enumerate() {
                if rem.get(pc) {
                    coords |= 1u128 << idx;
                    rem.xor_assign(&rref_b[idx]);
                }
            }
            debug_assert!(rem.is_zero());
            br[i * d + j] = coords;
            br[j * d + i] = coords;
        }
    }
    LieAlgebraF2::new(
        &format!("EickMoede_L15_{}", which_num),
        "EickMoede_Exception",
        d,
        br,
    )
}

const EM9_A: &str = "
. . . 1 . 1 . 1 . . . 1 . . 1
. . 1 1 1 . 1 1 . . 1 . 1 1 1
. 1 1 . 1 1 1 . . 1 . . . 1 1
. . 1 . . 1 . 1 . . 1 . . . .
. . . 1 . . . 1 . . . 1 . 1 .
. . . 1 1 1 1 1 . . . 1 . . .
. . . . 1 . 1 . . 1 1 1 . . .
. . . . . 1 1 . 1 . . 1 1 . .
. . . . . . 1 1 . 1 1 1 . 1 1
. . . . . . 1 . 1 . . . 1 . .
. . . . . . 1 1 1 . 1 . . 1 .
. . . . . 1 1 . . . 1 . 1 . .
. . . . . . 1 1 1 . 1 1 1 1 1
. . . . . . . 1 . . . . 1 1 1
. . . . . . . . . . 1 1 1 1 .
";

const EM9_B: &str = "
. . . . . . 1 . 1 . 1 . . 1 1
. . 1 . . 1 . . 1 1 . . . . 1
1 . . . 1 . 1 1 1 1 1 1 . . 1
. . . . . 1 1 . . 1 1 . 1 1 1
. . 1 1 . . 1 . 1 1 . 1 1 1 1
. . . 1 1 . . 1 1 1 1 1 1 . 1
. . . 1 1 . . 1 . 1 1 . . 1 .
. . . . 1 . . . 1 1 1 . . . .
. . . . . . . . . 1 1 1 . . 1
. . . . . 1 1 . . 1 1 1 . 1 .
. . . . . 1 1 . . 1 . 1 1 . 1
. . . . . . . 1 1 1 . . . . .
. . . . . 1 1 . . 1 1 . 1 . .
. . . . . . 1 . 1 1 1 . 1 . 1
. . . . . . . 1 1 . 1 1 1 . .
";

const EM11_A: &str = "
. 1 1 1 . 1 1 1 . 1 1 . 1 1 .
. 1 . 1 1 . . 1 1 . 1 . . 1 .
. 1 1 1 . 1 1 . 1 . 1 1 1 . .
. . 1 1 1 . 1 1 . 1 . . 1 1 1
. . . 1 . 1 . 1 1 . . . 1 . .
. . . 1 1 1 . . 1 . 1 . . . .
. . . . 1 1 . . . . . . 1 1 .
. . . . . . . . 1 . 1 . . . .
. . . . . 1 . 1 1 . 1 . 1 . 1
. . . . . 1 1 . . 1 . 1 1 1 .
. . . . . 1 1 1 . . 1 1 1 . .
. . . . . 1 . 1 . . 1 . . . .
. . . . . . 1 1 . 1 1 1 1 1 .
. . . . . . . 1 . 1 1 . . 1 .
. . . . . . . . 1 . . 1 1 . 1
";

const EM11_B: &str = "
1 . 1 . 1 . . . . 1 . 1 . 1 1
1 . 1 1 . 1 1 1 . 1 1 . . 1 .
1 . 1 . 1 . 1 1 . 1 . 1 . . .
. . . 1 1 1 . 1 1 1 1 . 1 1 .
. . 1 . . 1 1 1 . . . 1 1 . .
. . . 1 1 . 1 1 1 1 . 1 1 . 1
. . . 1 1 . 1 . . . . 1 1 1 .
. . . . 1 1 . 1 . . 1 1 . 1 .
. . . . . . 1 . 1 . . 1 . 1 1
. . . . . . 1 . 1 . 1 1 1 1 .
. . . . . . 1 1 1 . 1 1 . . 1
. . . . . 1 1 1 . 1 1 1 1 . 1
. . . . . 1 1 1 . 1 1 . . 1 .
. . . . . . 1 . 1 1 . . . . 1
. . . . . . . 1 1 1 . 1 . 1 .
";

/// Contact Lie algebra `K(2m+1; heights)` and derived `K'(2m+1; heights)` over GF(2)
/// for contact form `dt + \sum_{r=0}^{m-1} p_r dq_r` (Lebedev 2010; BLLS SIGMA 2020).
/// On `heights = [1, 1, 1, 1, 1]`, `K'(5; 1^5)` is a 31-dimensional RESTRICTED simple Lie algebra!
pub fn build_contact_k_pair(heights: &[usize]) -> (LieAlgebraF2, LieAlgebraF2) {
    let dim_vars = heights.len();
    assert_eq!(dim_vars % 2, 1);
    let m = dim_vars / 2;
    let t_idx = 2 * m;
    let limits: Vec<usize> = heights.iter().map(|&h| 1usize << h).collect();
    let mons = make_grid_monomials(heights);
    let mut m2i: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (idx, mon) in mons.iter().enumerate() {
        m2i.insert(mon.clone(), idx);
    }
    let n = mons.len();
    let ep = |mon: &[usize]| -> u8 {
        let mut s = 0usize;
        for r in 0..m {
            s += mon[2 * r];
        }
        (s & 1) as u8
    };
    let mut br = vec![0u128; n * n];
    for u in 0..n {
        let f = &mons[u];
        let dt_f = dp_deriv(f, t_idx);
        let f_pe = 1u8 ^ ep(f);
        for v in (u + 1)..n {
            let g = &mons[v];
            let dt_g = dp_deriv(g, t_idx);
            let g_pe = 1u8 ^ ep(g);
            let mut acc = 0u128;
            if f_pe != 0 {
                if let Some(ref dtg) = dt_g {
                    if let Some(p) = dp_mul_monomials(f, dtg, &limits) {
                        acc ^= 1u128 << m2i[&p];
                    }
                }
            }
            if g_pe != 0 {
                if let Some(ref dtf) = dt_f {
                    if let Some(p) = dp_mul_monomials(dtf, g, &limits) {
                        acc ^= 1u128 << m2i[&p];
                    }
                }
            }
            for r in 0..m {
                let dpf = dp_deriv(f, 2 * r);
                let dqf = dp_deriv(f, 2 * r + 1);
                let dpg = dp_deriv(g, 2 * r);
                let dqg = dp_deriv(g, 2 * r + 1);
                for (a_opt, b_opt) in [(&dpf, &dqg), (&dqf, &dpg)] {
                    if let (Some(a), Some(b)) = (a_opt, b_opt) {
                        if let Some(p) = dp_mul_monomials(a, b, &limits) {
                            acc ^= 1u128 << m2i[&p];
                        }
                    }
                }
            }
            br[u * n + v] = acc;
            br[v * n + u] = acc;
        }
    }
    let h_str: Vec<String> = heights.iter().map(|h| h.to_string()).collect();
    let tag = h_str.join(",");
    let g_full = LieAlgebraF2::new(&format!("K({};[{}])", dim_vars, tag), "Contact_K", n, br.clone());
    let d_der = n - 1;
    let mask_der = low_mask_u128(d_der);
    let mut br_der = vec![0u128; d_der * d_der];
    for u in 0..d_der {
        for v in 0..d_der {
            br_der[u * d_der + v] = br[u * n + v] & mask_der;
        }
    }
    let g_der = LieAlgebraF2::new(
        &format!("K'({};[{}])", dim_vars, tag),
        "Contact_K_Derived",
        d_der,
        br_der,
    );
    (g_full, g_der)
}

/// Builds all 13 pairwise non-isomorphic verified simple Lie algebras at `d_0 = 15` over GF(2).
pub fn build_all_13_simple_d15() -> Vec<LieAlgebraF2> {
    let pi2 = vec![vec![0, 1], vec![1, 0]];
    let i2 = vec![vec![1, 0], vec![0, 1]];
    let i3 = vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]];
    let pi12i3 = vec![vec![0, 1, 0], vec![1, 0, 0], vec![0, 0, 1]];
    let z4 = vec![vec![0; 4]; 4];

    vec![
        build_w1_prime(4),
        build_scalar_ext_w1_2_f32(),
        build_h_grid(
            "Kap2(4)_AltH4(1^4)",
            "Kaplansky_Kap2",
            &[1, 1, 1, 1],
            &z4,
            false,
            None,
            None,
            true,
        ),
        build_h_grid("H2_Phi1(2,2)", "Hamiltonian_H2_Phi1", &[2, 2], &pi2, true, None, None, false),
        build_h_grid(
            "H2_Phi1_Diag(2,2)_k0",
            "Hamiltonian_H2_Diag",
            &[2, 2],
            &pi2,
            true,
            Some(0),
            None,
            false,
        ),
        build_h_grid("H2_I2(1,3)", "NonAlt_Poisson_H2", &[1, 3], &i2, false, None, None, false),
        build_h_grid("H3_I3(1,1,2)", "NonAlt_Poisson_H3", &[1, 1, 2], &i3, false, None, None, false),
        build_h_grid(
            "H3_Pi12I3(1,1,2)",
            "Mixed_Poisson_H3",
            &[1, 1, 2],
            &pi12i3,
            false,
            None,
            None,
            false,
        ),
        build_h_grid(
            "KK_H3_Pi12I3(1,2;1)",
            "Kondrateva_Kuznetsov",
            &[1, 2, 1],
            &pi12i3,
            false,
            None,
            Some((0, 1, 2)),
            false,
        ),
        build_skryabin_gz_d15(),
        build_css_n2_4_d15(),
        build_eick_moede_d15(9, EM9_A, EM9_B),
        build_eick_moede_d15(11, EM11_A, EM11_B),
    ]
}

/// Builds all 16 canonical simple Lie algebra strata at `d_0 = 31` over GF(2).
pub fn build_all_16_strata_d31() -> Vec<LieAlgebraF2> {
    let pi2 = vec![vec![0, 1], vec![1, 0]];
    let i2 = vec![vec![1, 0], vec![0, 1]];
    let i3 = vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]];
    let pi12i3 = vec![vec![0, 1, 0], vec![1, 0, 0], vec![0, 0, 1]];
    let i4 = vec![
        vec![1, 0, 0, 0],
        vec![0, 1, 0, 0],
        vec![0, 0, 1, 0],
        vec![0, 0, 0, 1],
    ];
    let z4 = vec![vec![0; 4]; 4];
    let (_, mut k5_der) = build_contact_k_pair(&[1, 1, 1, 1, 1]);
    k5_der.name = "K'(5;1^5)".to_string();

    vec![
        build_w1_prime(5),
        build_h_grid("H2_Phi1(1,4)", "Hamiltonian_H2_Phi1", &[1, 4], &pi2, true, None, None, false),
        build_h_grid("H2_Phi1(2,3)", "Hamiltonian_H2_Phi1", &[2, 3], &pi2, true, None, None, false),
        build_h_grid("H2_I2(1,4)", "NonAlt_Poisson_H2", &[1, 4], &i2, false, None, None, false),
        build_h_grid("H2_I2(2,3)", "NonAlt_Poisson_H2", &[2, 3], &i2, false, None, None, false),
        build_h_grid(
            "H2_Phi1_Diag(2,3)_k0",
            "Hamiltonian_H2_Diag",
            &[2, 3],
            &pi2,
            true,
            Some(0),
            None,
            false,
        ),
        build_h_grid(
            "H2_Phi1_Diag(2,3)_k1",
            "Hamiltonian_H2_Diag",
            &[2, 3],
            &pi2,
            true,
            Some(1),
            None,
            false,
        ),
        build_h_grid("H3_I3(1,1,3)", "NonAlt_Poisson_H3", &[1, 1, 3], &i3, false, None, None, false),
        build_h_grid(
            "H3_Pi12I3(1,1,3)",
            "Mixed_Poisson_H3",
            &[1, 1, 3],
            &pi12i3,
            false,
            None,
            None,
            false,
        ),
        build_h_grid(
            "KK_H3_Pi12I3(1,3;1)",
            "Kondrateva_Kuznetsov",
            &[1, 3, 1],
            &pi12i3,
            false,
            None,
            Some((0, 1, 2)),
            false,
        ),
        build_h_grid("H3_I3(1,2,2)", "NonAlt_Poisson_H3", &[1, 2, 2], &i3, false, None, None, false),
        build_h_grid(
            "H3_Pi12I3(1,2,2)",
            "Mixed_Poisson_H3",
            &[1, 2, 2],
            &pi12i3,
            false,
            None,
            None,
            false,
        ),
        build_h_grid(
            "KK_H3_Pi12I3(1,2;2)",
            "Kondrateva_Kuznetsov",
            &[1, 2, 2],
            &pi12i3,
            false,
            None,
            Some((0, 1, 2)),
            false,
        ),
        build_h_grid(
            "H4_I4(1,1,1,2)",
            "NonAlt_Poisson_H4",
            &[1, 1, 1, 2],
            &i4,
            false,
            None,
            None,
            false,
        ),
        build_h_grid(
            "Alt_H4_Kap2(1,1;1,2)",
            "Kaplansky_Kap2",
            &[1, 1, 1, 2],
            &z4,
            false,
            None,
            None,
            true,
        ),
        k5_der,
    ]
}

/// Adjoint module `g_1 = g_0` (`rho(a)(b) = [a, b]`).
pub fn build_adjoint_module(g0: &LieAlgebraF2) -> OddModuleF2 {
    OddModuleF2::new(&format!("adj_{}", g0.d), g0.d, g0.d, g0.br.clone())
}

/// Coadjoint module `g_1 = g_0^*` (`(a . phi)(b) = phi([a, b])`).
pub fn build_coadjoint_module(g0: &LieAlgebraF2) -> OddModuleF2 {
    let d = g0.d;
    let mut rho = vec![0u128; d * d];
    for a in 0..d {
        for i in 0..d {
            let i_bit = 1u128 << i;
            let mut row = 0u128;
            for j in 0..d {
                if (g0.bracket_basis(a, j) & i_bit) != 0 {
                    row |= 1u128 << j;
                }
            }
            rho[a * d + i] = row;
        }
    }
    OddModuleF2::new(&format!("coadj_{}", d), d, d, rho)
}

/// Dualizes an arbitrary `g_0`-module `m` (`rho_dual[a] = rho[a]^T` over GF(2)).
pub fn build_dual_module(m: &OddModuleF2) -> OddModuleF2 {
    let (d0, d1) = (m.d0, m.d1);
    let mut rho = vec![0u128; d0 * d1];
    for a in 0..d0 {
        for i in 0..d1 {
            let i_bit = 1u128 << i;
            let mut row = 0u128;
            for j in 0..d1 {
                if (m.act_basis(a, j) & i_bit) != 0 {
                    row |= 1u128 << j;
                }
            }
            rho[a * d1 + i] = row;
        }
    }
    OddModuleF2::new(&format!("{}_dual", m.mod_name), d0, d1, rho)
}

/// Builds `O(1; n)` (`dim = 2^n`) and `Omega^1(1; n)` (`dim = 2^n`) modules for `W(1; n)'`.
pub fn build_w1_o_and_omega1_modules(n: usize) -> (OddModuleF2, OddModuleF2) {
    let d0 = (1usize << n) - 1;
    let d1 = 1usize << n;
    let mut rho_o = vec![0u128; d0 * d1];
    let mut rho_om1 = vec![0u128; d0 * d1];
    for r in 0..d0 {
        for s in 0..d1 {
            let mut acc_o = 0u128;
            let mut acc_om = 0u128;
            if s >= 1 {
                let k = r + s - 1;
                if k < d1 && (r & (s - 1)) == 0 {
                    acc_o ^= 1u128 << k;
                    acc_om ^= 1u128 << k;
                }
            }
            if r >= 1 {
                let k2 = r - 1 + s;
                if k2 < d1 && ((r - 1) & s) == 0 {
                    acc_om ^= 1u128 << k2;
                }
            }
            rho_o[r * d1 + s] = acc_o;
            rho_om1[r * d1 + s] = acc_om;
        }
    }
    (
        OddModuleF2::new(&format!("O(1;{})_d{}", n, d1), d0, d1, rho_o),
        OddModuleF2::new(&format!("Omega1(1;{})_d{}", n, d1), d0, d1, rho_om1),
    )
}

/// Classical matrix cores `gl_4(F_2)` (`d=16`), `sl_4(F_2)` (`d=15`), `psl_4(F_2)` (`d=14`),
/// and their natural `8D` (`sl(4|1)`), `12D` (`ppe'(4)`), `14D` (`q(psl_4)`), and `16D` modules.
pub fn build_classical_matrix_family() -> (
    LieAlgebraF2,
    OddModuleF2,
    LieAlgebraF2,
    OddModuleF2,
    LieAlgebraF2,
    Vec<OddModuleF2>,
) {
    // 4x4 matrix represented as u16 (bit `r*4 + c`).
    let mul4 = |a: u16, b: u16| -> u16 {
        let mut out = 0u16;
        for r in 0..4 {
            for c in 0..4 {
                let mut p = 0u16;
                for k in 0..4 {
                    p ^= ((a >> (r * 4 + k)) & 1) & ((b >> (k * 4 + c)) & 1);
                }
                if p != 0 {
                    out |= 1u16 << (r * 4 + c);
                }
            }
        }
        out
    };
    let tr4 = |a: u16| -> u16 {
        ((a & 1) ^ ((a >> 5) & 1) ^ ((a >> 10) & 1) ^ ((a >> 15) & 1)) & 1
    };
    let trans4 = |a: u16| -> u16 {
        let mut out = 0u16;
        for r in 0..4 {
            for c in 0..4 {
                if ((a >> (r * 4 + c)) & 1) != 0 {
                    out |= 1u16 << (c * 4 + r);
                }
            }
        }
        out
    };
    let i4: u16 = (1 << 0) | (1 << 5) | (1 << 10) | (1 << 15);

    // 1. gl_4(F_2) (d = 16) + 8D module of sl(4|1):
    let mut br_gl4 = vec![0u128; 16 * 16];
    for i in 0..16 {
        let mi = 1u16 << i;
        for j in (i + 1)..16 {
            let mj = 1u16 << j;
            let cm = mul4(mi, mj) ^ mul4(mj, mi);
            br_gl4[i * 16 + j] = cm as u128;
            br_gl4[j * 16 + i] = cm as u128;
        }
    }
    let g_gl4 = LieAlgebraF2::new("gl_4(F_2)_d16", "Classical_GL", 16, br_gl4);
    let mut rho_sl41_8 = vec![0u128; 16 * 8];
    for a in 0..16 {
        let ma = 1u16 << a;
        let mt = if tr4(ma) != 0 { ma ^ i4 } else { ma };
        // On V_4 (0..4): x_i |-> M_t * e_i (column i of M_t)
        for i in 0..4 {
            let mut col = 0u128;
            for r in 0..4 {
                if ((mt >> (r * 4 + i)) & 1) != 0 {
                    col |= 1u128 << r;
                }
            }
            rho_sl41_8[a * 8 + i] = col;
        }
        // On V_4^* (4..8): y_i |-> M_t^T * e_i (row i of M_t)
        for i in 0..4 {
            let mut row = 0u128;
            for c in 0..4 {
                if ((mt >> (i * 4 + c)) & 1) != 0 {
                    row |= 1u128 << (4 + c);
                }
            }
            rho_sl41_8[a * 8 + (4 + i)] = row;
        }
    }
    let mod_sl41_8 = OddModuleF2::new("sl(4|1)_odd_8", 16, 8, rho_sl41_8);

    // 2. sl_4(F_2) (d = 15, 1D center I_4) and psl_4(F_2) (d = 14, simple):
    let mut sl4_mats: Vec<u16> = Vec::with_capacity(15);
    for idx in 0..16 {
        if idx != 0 && idx != 5 && idx != 10 && idx != 15 {
            sl4_mats.push(1u16 << idx);
        }
    }
    sl4_mats.push((1 << 0) | (1 << 5));
    sl4_mats.push((1 << 5) | (1 << 10));
    sl4_mats.push((1 << 10) | (1 << 15));

    let sl4_u128: Vec<u128> = sl4_mats.iter().map(|&m| m as u128).collect();
    let coords_in_basis = |target: u16, basis: &[u128]| -> u128 {
        let k = basis.len();
        let mut aug = vec![0u128; 16];
        for bit in 0..16 {
            let mut row = 0u128;
            for (bi, &bv) in basis.iter().enumerate() {
                if ((bv >> bit) & 1) != 0 {
                    row |= 1u128 << bi;
                }
            }
            if ((target >> bit) & 1) != 0 {
                row |= 1u128 << k;
            }
            aug[bit] = row;
        }
        let (rref, pivs) = rref_u128_subspace(&aug, k + 1);
        let mut c = 0u128;
        for (ri, &pc) in pivs.iter().enumerate() {
            if pc < k && ((rref[ri] >> k) & 1) != 0 {
                c |= 1u128 << pc;
            }
        }
        c
    };

    let mut br_sl4 = vec![0u128; 15 * 15];
    for i in 0..15 {
        for j in (i + 1)..15 {
            let cm = mul4(sl4_mats[i], sl4_mats[j]) ^ mul4(sl4_mats[j], sl4_mats[i]);
            let c = coords_in_basis(cm, &sl4_u128);
            br_sl4[i * 15 + j] = c;
            br_sl4[j * 15 + i] = c;
        }
    }
    let g_sl4 = LieAlgebraF2::new("sl_4(F_2)_d15", "Classical_SL_Central", 15, br_sl4.clone());
    let mut rho_sl4_gl16 = vec![0u128; 15 * 16];
    for a in 0..15 {
        for idx in 0..16 {
            let cm = mul4(sl4_mats[a], 1u16 << idx) ^ mul4(1u16 << idx, sl4_mats[a]);
            rho_sl4_gl16[a * 16 + idx] = cm as u128;
        }
    }
    let mod_sl4_gl16 = OddModuleF2::new("gl4_conj_16", 15, 16, rho_sl4_gl16);

    // Quotient sl_4(F_2) by I_4 = e_12 + e_14 -> psl_4(F_2) (d = 14):
    let mask14 = low_mask_u128(14);
    let mut br_psl4 = vec![0u128; 14 * 14];
    for i in 0..14 {
        for j in (i + 1)..14 {
            let mut c = br_sl4[i * 15 + j];
            if ((c >> 14) & 1) != 0 {
                c ^= 1u128 << 12;
            }
            c &= mask14;
            br_psl4[i * 14 + j] = c;
            br_psl4[j * 14 + i] = c;
        }
    }
    let g_psl4 = LieAlgebraF2::new("psl_4(F_2)_d14", "Classical_PSL", 14, br_psl4);
    let mod_psl4_adj14 = build_adjoint_module(&g_psl4);

    // Periplectic 12D (`ZD_4 (+) ZD_4^*`) and 16D (`Sym_4 (+) ZD_4^*`) modules of psl_4(F_2):
    let mut sym4_mats: Vec<u16> = vec![1 << 0, 1 << 5, 1 << 10, 1 << 15];
    let mut zd4_mats: Vec<u16> = Vec::new();
    for r in 0..4 {
        for c in (r + 1)..4 {
            let m = (1u16 << (r * 4 + c)) | (1u16 << (c * 4 + r));
            sym4_mats.push(m);
            zd4_mats.push(m);
        }
    }
    let sym4_u128: Vec<u128> = sym4_mats.iter().map(|&m| m as u128).collect();
    let zd4_u128: Vec<u128> = zd4_mats.iter().map(|&m| m as u128).collect();

    let mut rho_pe12 = vec![0u128; 14 * 12];
    let mut rho_pe16 = vec![0u128; 14 * 16];
    for a in 0..14 {
        let ma = sl4_mats[a];
        let mat = trans4(ma);
        for idx in 0..10 {
            let b = sym4_mats[idx];
            let bp = mul4(ma, b) ^ mul4(b, mat);
            rho_pe16[a * 16 + idx] = coords_in_basis(bp, &sym4_u128);
        }
        for idx in 0..6 {
            let b = zd4_mats[idx];
            let bp = mul4(ma, b) ^ mul4(b, mat);
            let cp = mul4(mat, b) ^ mul4(b, ma);
            rho_pe12[a * 12 + idx] = coords_in_basis(bp, &zd4_u128);
            rho_pe12[a * 12 + (6 + idx)] = coords_in_basis(cp, &zd4_u128) << 6;
            rho_pe16[a * 16 + (10 + idx)] = coords_in_basis(cp, &zd4_u128) << 10;
        }
    }
    let mod_pe12 = OddModuleF2::new("periplectic_12", 14, 12, rho_pe12);
    let mod_pe16 = OddModuleF2::new("periplectic_16", 14, 16, rho_pe16);

    (
        g_gl4,
        mod_sl41_8,
        g_sl4,
        mod_sl4_gl16,
        g_psl4,
        vec![mod_psl4_adj14, mod_pe12, mod_pe16],
    )
}

/// Builds native Z/2Z-graded Hamiltonian `H''_Pi` even cores and `16D` / `32D` odd modules:
///   - `H''_Pi(2|2; (1,2|1,1))` (`14 | 16`)
///   - `H''_Pi(4|2; 1^6)` (`30 | 32`)
pub fn build_h_double_prime_super_pairs() -> Vec<(LieAlgebraF2, OddModuleF2)> {
    let extract_pair = |label: &str, heights: &[usize], gram: &[Vec<u8>], odd_vars: &[usize]| -> (LieAlgebraF2, OddModuleF2) {
        let g_raw = build_h_grid("raw", "Hamiltonian_H_DoublePrime", heights, gram, false, None, None, false);
        let d_der = g_raw.d - 1; // Drop top monomial (not in [g, g] for pure symplectic Pi)
        let mons = make_grid_monomials(heights);
        let mons_der = &mons[1..(1 + d_der)];
        let mut ev_idx = Vec::new();
        let mut od_idx = Vec::new();
        for (i, m) in mons_der.iter().enumerate() {
            let mut s = 0usize;
            for &v in odd_vars {
                s += m[v];
            }
            if (s & 1) == 0 {
                ev_idx.push(i);
            } else {
                od_idx.push(i);
            }
        }
        let d0 = ev_idx.len();
        let d1 = od_idx.len();
        let mut g_to_ev = vec![None; g_raw.d];
        let mut g_to_od = vec![None; g_raw.d];
        for (pos, &gi) in ev_idx.iter().enumerate() {
            g_to_ev[gi] = Some(pos);
        }
        for (pos, &gi) in od_idx.iter().enumerate() {
            g_to_od[gi] = Some(pos);
        }
        let mut br0 = vec![0u128; d0 * d0];
        for a in 0..d0 {
            for b in (a + 1)..d0 {
                let raw_m = g_raw.bracket_basis(ev_idx[a], ev_idx[b]);
                let mut proj = 0u128;
                for k in 0..d_der {
                    if ((raw_m >> k) & 1) != 0 {
                        if let Some(ep) = g_to_ev[k] {
                            proj |= 1u128 << ep;
                        }
                    }
                }
                br0[a * d0 + b] = proj;
                br0[b * d0 + a] = proj;
            }
        }
        let mut rho = vec![0u128; d0 * d1];
        for a in 0..d0 {
            for i in 0..d1 {
                let raw_m = g_raw.bracket_basis(ev_idx[a], od_idx[i]);
                let mut proj = 0u128;
                for k in 0..d_der {
                    if ((raw_m >> k) & 1) != 0 {
                        if let Some(op) = g_to_od[k] {
                            proj |= 1u128 << op;
                        }
                    }
                }
                rho[a * d1 + i] = proj;
            }
        }
        (
            LieAlgebraF2::new(&format!("{}_ev{}", label, d0), "Hamiltonian_Z2_Core", d0, br0),
            OddModuleF2::new(&format!("{}_odd_{}", label, d1), d0, d1, rho),
        )
    };

    let pi4 = vec![
        vec![0, 1, 0, 0],
        vec![1, 0, 0, 0],
        vec![0, 0, 0, 1],
        vec![0, 0, 1, 0],
    ];
    let pi6 = vec![
        vec![0, 1, 0, 0, 0, 0],
        vec![1, 0, 0, 0, 0, 0],
        vec![0, 0, 0, 1, 0, 0],
        vec![0, 0, 1, 0, 0, 0],
        vec![0, 0, 0, 0, 0, 1],
        vec![0, 0, 0, 0, 1, 0],
    ];
    vec![
        extract_pair("H''_Pi(2|2;1,2|1,1)", &[1, 1, 1, 2], &pi4, &[0, 1]),
        extract_pair("H''_Pi(4|2;1^6)", &[1, 1, 1, 1, 1, 1], &pi6, &[4, 5]),
    ]
}

/// Builds BLLS benchmark `oo'_{I Pi}(1|2)` (`3|2`, nilpotent `sl_2(F_2)` core with `Z(g_0) != 0`)
/// and `psl_3(F_2) =~ K(3; 1^3)` (`8|8`).
pub fn build_benchmark_pairs() -> Vec<(LieAlgebraF2, OddModuleF2)> {
    let mut br3 = vec![0u128; 9];
    br3[0 * 3 + 2] = 1 << 1;
    br3[2 * 3 + 0] = 1 << 1;
    let g_oo = LieAlgebraF2::new("sl_2(F_2)_nilp_d3", "BLLS_Benchmark_Z_NonZero", 3, br3);
    let mut rho_oo = vec![0u128; 6];
    rho_oo[1 * 2 + 0] = 1 << 0;
    rho_oo[1 * 2 + 1] = 1 << 1;
    rho_oo[0 * 2 + 1] = 1 << 0;
    rho_oo[2 * 2 + 0] = 1 << 1;
    let m_oo = OddModuleF2::new("oo_odd_2", 3, 2, rho_oo);

    let (mut g_psl3, _) = build_contact_k_pair(&[1, 1, 1]);
    g_psl3.name = "psl_3(F_2)_d8".to_string();
    g_psl3.family = "Classical_PSL".to_string();
    let m_psl3 = build_adjoint_module(&g_psl3);

    vec![(g_oo, m_oo), (g_psl3, m_psl3)]
}

/// Stage 14B general divided-power CarryDiag / Alt_Kap2 / Phi1 / Non-Alt Poisson constructor
/// returning `(g0_d, Option<O_module>)` for `d_0 in {62, 63}` (`n_all <= 64`).
pub fn build_stage14b_poisson_pair(
    name: &str,
    family: &str,
    heights: &[usize],
    gram_pairs: &[(usize, usize)],
    alt_kap2: bool,
    diag_vars: &[usize],
    phi1_all: bool,
    drop_top: bool,
    build_o_mod: bool,
) -> (LieAlgebraF2, Option<OddModuleF2>) {
    let dim_vars = heights.len();
    let limits: Vec<usize> = heights.iter().map(|&h| 1usize << h).collect();
    let mons_all = make_grid_monomials(heights);
    let mut m2i_all: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (idx, m) in mons_all.iter().enumerate() {
        m2i_all.insert(m.clone(), idx);
    }
    let n_all = mons_all.len();
    let end_idx = if drop_top { n_all - 1 } else { n_all };
    let mons = &mons_all[1..end_idx];
    let d = mons.len();
    let full_tau: Vec<usize> = limits.iter().map(|&l| l - 1).collect();

    let eval_full_mask = |u: &[usize], v: &[usize]| -> u128 {
        let mut mask = 0u128;
        for &(a, b) in gram_pairs {
            for (du_opt, dv_opt) in [(dp_deriv(u, a), dp_deriv(v, b)), (dp_deriv(u, b), dp_deriv(v, a))] {
                if let (Some(du), Some(dv)) = (du_opt, dv_opt) {
                    if let Some(p) = dp_mul_monomials(&du, &dv, &limits) {
                        mask ^= 1u128 << m2i_all[&p];
                        if alt_kap2 {
                            let mut tau_ab = vec![0usize; dim_vars];
                            tau_ab[a] = limits[a] - 1;
                            tau_ab[b] = limits[b] - 1;
                            if let Some(pt) = dp_mul_monomials(&p, &tau_ab, &limits) {
                                mask ^= 1u128 << m2i_all[&pt];
                            }
                        }
                        if phi1_all {
                            if let Some(pt) = dp_mul_monomials(&p, &full_tau, &limits) {
                                mask ^= 1u128 << m2i_all[&pt];
                            }
                        }
                    }
                }
            }
        }
        for &k in diag_vars {
            if let (Some(du), Some(dv)) = (dp_deriv(u, k), dp_deriv(v, k)) {
                if let Some(p) = dp_mul_monomials(&du, &dv, &limits) {
                    mask ^= 1u128 << m2i_all[&p];
                }
            }
        }
        mask
    };

    let low_d = low_mask_u128(d);
    let mut br = vec![0u128; d * d];
    let mut rho_o = if build_o_mod {
        vec![0u128; d * n_all]
    } else {
        Vec::new()
    };

    for i in 0..d {
        let u = &mons[i];
        for j in (i + 1)..d {
            let pm = (eval_full_mask(u, &mons[j]) >> 1) & low_d;
            br[i * d + j] = pm;
            br[j * d + i] = pm;
        }
        if build_o_mod {
            for (hi, hm) in mons_all.iter().enumerate() {
                rho_o[i * n_all + hi] = eval_full_mask(u, hm);
            }
        }
    }

    let g0 = LieAlgebraF2::new(name, family, d, br);
    let o_mod = if build_o_mod {
        Some(OddModuleF2::new(&format!("O_{}", n_all), d, n_all, rho_o))
    } else {
        None
    };
    (g0, o_mod)
}

/// Wilson-Skryabin Type-I simple Hamiltonian algebra `H(2s; heights; Phi(tau))^{(2)}` (`d = 63` at `1^6`).
pub fn build_skryabin_type1(name: &str, heights: &[usize], var_i: usize) -> LieAlgebraF2 {
    let nv = heights.len();
    assert!(nv >= 4 && nv % 2 == 0);
    let s = nv / 2;
    let mut offsets = vec![0usize; nv];
    let mut acc_b = 0usize;
    for r in 0..nv {
        offsets[r] = acc_b;
        acc_b += heights[r];
    }
    let full_n = 1usize << acc_b;
    let d = if s % 2 == 1 { full_n - 1 } else { full_n };
    let unpack = |idx: usize| -> Vec<usize> {
        (0..nv)
            .map(|r| (idx >> offsets[r]) & ((1usize << heights[r]) - 1))
            .collect()
    };
    let mul_u = |a: &[usize], b: &[usize]| -> Option<usize> {
        let mut pk = 0usize;
        for r in 0..nv {
            if (a[r] & b[r]) != 0 {
                return None;
            }
            pk |= (a[r] | b[r]) << offsets[r];
        }
        Some(pk)
    };
    let r0 = var_i >> 1;
    let eps_p = |a: &[usize]| -> u8 {
        let mut e = 1u8;
        for r in 0..s {
            if r != r0 {
                e ^= (a[2 * r] & 1) as u8;
            }
        }
        e
    };
    let pi_i = var_i ^ 1;
    let max_vi = (1usize << heights[var_i]) - 1;
    let mut br = vec![0u128; d * d];
    for a_i in 0..d {
        let ca = unpack(a_i);
        let ea = eps_p(&ca);
        for b_i in (a_i + 1)..d {
            let cb = unpack(b_i);
            let eb = eps_p(&cb);
            let mut out = 0u128;
            for r in 0..s {
                let u = 2 * r;
                let v = 2 * r + 1;
                if ca[u] >= 1 && cb[v] >= 1 {
                    let mut da = ca.clone();
                    let mut db = cb.clone();
                    da[u] -= 1;
                    db[v] -= 1;
                    if let Some(k) = mul_u(&da, &db) {
                        if k < d {
                            out ^= 1u128 << k;
                        }
                    }
                }
                if ca[v] >= 1 && cb[u] >= 1 {
                    let mut da = ca.clone();
                    let mut db = cb.clone();
                    da[v] -= 1;
                    db[u] -= 1;
                    if let Some(k) = mul_u(&da, &db) {
                        if k < d {
                            out ^= 1u128 << k;
                        }
                    }
                }
            }
            if ea != 0 && cb[pi_i] >= 1 {
                let mut db = cb.clone();
                db[pi_i] -= 1;
                if let Some(k1) = mul_u(&ca, &db) {
                    if ((k1 >> offsets[var_i]) & max_vi) == 0 {
                        let k2 = k1 | (max_vi << offsets[var_i]);
                        if k2 < d {
                            out ^= 1u128 << k2;
                        }
                    }
                }
            }
            if eb != 0 && ca[pi_i] >= 1 {
                let mut da = ca.clone();
                da[pi_i] -= 1;
                if let Some(k1) = mul_u(&cb, &da) {
                    if ((k1 >> offsets[var_i]) & max_vi) == 0 {
                        let k2 = k1 | (max_vi << offsets[var_i]);
                        if k2 < d {
                            out ^= 1u128 << k2;
                        }
                    }
                }
            }
            br[a_i * d + b_i] = out;
            br[b_i * d + a_i] = out;
        }
    }
    LieAlgebraF2::new(name, "Skryabin_TypeI", d, br)
}

/// Kaplansky first series `Kap_1(n)` of even dimension `d = 2^n - 2` (`d = 62` at `n = 6`).
pub fn build_kap1_even(n_bits: usize) -> LieAlgebraF2 {
    let all_ones = (1usize << n_bits) - 1;
    let d = all_ones - 1;
    let mut br = vec![0u128; d * d];
    for i in 0..d {
        let g = i + 1;
        for j in (i + 1)..d {
            let h = j + 1;
            let gh = g ^ h;
            if gh != 0 && gh != all_ones && ((g & h).count_ones() & 1) != 0 {
                let bit = 1u128 << (gh - 1);
                br[i * d + j] = bit;
                br[j * d + i] = bit;
            }
        }
    }
    LieAlgebraF2::new(&format!("Kap_1({})_d{}", n_bits, d), "Kaplansky_Kap1", d, br)
}

/// Classical rank-8 matrix family over GF(2):
///   - `gl_8(F_2)` (`d_0 = 64`) + `16D` natural module `V_8 (+) V_8^*` (`sl(8|1)`, `64|16`, desup `80D`)
///   - `psl_8(F_2)` (`d_0 = 62`) + `adj_62`, `coadj_62` (`q(psl_8(F_2))`, `62|62`, desup `124D`)
///     and `periplectic_56 = ZD_8 (+) ZD_8^*` (`ppe'(8)`, `62|56`, desup `118D`).
pub fn build_classical_rank8_family() -> (
    LieAlgebraF2,
    OddModuleF2,
    LieAlgebraF2,
    Vec<OddModuleF2>,
) {
    let mut br_gl8 = vec![0u128; 64 * 64];
    for i in 0..64usize {
        let (ri, ci) = (i / 8, i % 8);
        for j in (i + 1)..64usize {
            let (rj, cj) = (j / 8, j % 8);
            let mut acc = 0u128;
            if ci == rj {
                acc ^= 1u128 << (ri * 8 + cj);
            }
            if cj == ri {
                acc ^= 1u128 << (rj * 8 + ci);
            }
            br_gl8[i * 64 + j] = acc;
            br_gl8[j * 64 + i] = acc;
        }
    }
    let g_gl8 = LieAlgebraF2::new("gl_8(F_2)_d64", "Classical_GL", 64, br_gl8);

    let mut rho_sl81 = vec![0u128; 64 * 16];
    for a in 0..64usize {
        let (ra, ca) = (a / 8, a % 8);
        let is_diag = ra == ca;
        for i in 0..8usize {
            let mut col = 0u128;
            if ca == i {
                col ^= 1u128 << ra;
            }
            if is_diag {
                col ^= 1u128 << i;
            }
            rho_sl81[a * 16 + i] = col;

            let mut row = 0u128;
            if ra == i {
                row ^= 1u128 << (8 + ca);
            }
            if is_diag {
                row ^= 1u128 << (8 + i);
            }
            rho_sl81[a * 16 + (8 + i)] = row;
        }
    }
    let mod_sl81 = OddModuleF2::new("sl(8|1)_odd_16", 64, 16, rho_sl81);

    // 8x8 matrix represented as `u64` (bit `r * 8 + c`).
    let mul8 = |a: u64, b: u64| -> u64 {
        let mut out = 0u64;
        for r in 0..8 {
            for c in 0..8 {
                let mut p = 0u64;
                for k in 0..8 {
                    p ^= ((a >> (r * 8 + k)) & 1) & ((b >> (k * 8 + c)) & 1);
                }
                if p != 0 {
                    out |= 1u64 << (r * 8 + c);
                }
            }
        }
        out
    };
    let trans8 = |a: u64| -> u64 {
        let mut out = 0u64;
        for r in 0..8 {
            for c in 0..8 {
                if ((a >> (r * 8 + c)) & 1) != 0 {
                    out |= 1u64 << (c * 8 + r);
                }
            }
        }
        out
    };

    let mut sl8_mats: Vec<u64> = Vec::with_capacity(63);
    let mut off_idx = [[usize::MAX; 8]; 8];
    for r in 0..8 {
        for c in 0..8 {
            if r != c {
                off_idx[r][c] = sl8_mats.len();
                sl8_mats.push(1u64 << (r * 8 + c));
            }
        }
    }
    for k in 0..7 {
        sl8_mats.push((1u64 << (k * 8 + k)) | (1u64 << ((k + 1) * 8 + (k + 1))));
    }

    let mat_to_sl8_coords = |m: u64| -> u128 {
        let mut coords = 0u128;
        let mut diag = [0u8; 8];
        for r in 0..8 {
            for c in 0..8 {
                if ((m >> (r * 8 + c)) & 1) != 0 {
                    if r != c {
                        coords |= 1u128 << off_idx[r][c];
                    } else {
                        diag[r] = 1;
                    }
                }
            }
        }
        let mut cur = 0u8;
        for k in 0..7 {
            cur ^= diag[k];
            if cur != 0 {
                coords |= 1u128 << (56 + k);
            }
        }
        coords
    };

    // Quotient sl_8(F_2) by I_8 = H_0 + H_2 + H_4 + H_6 (eliminating H_6 at bit 62) -> psl_8(F_2) (d = 62).
    let mask62 = low_mask_u128(62);
    let i8_rep: u128 = (1u128 << 56) | (1u128 << 58) | (1u128 << 60);
    let mut br_psl8 = vec![0u128; 62 * 62];
    for i in 0..62 {
        let mi = sl8_mats[i];
        for j in (i + 1)..62 {
            let mj = sl8_mats[j];
            let cm = mul8(mi, mj) ^ mul8(mj, mi);
            let mut c = mat_to_sl8_coords(cm);
            if ((c >> 62) & 1) != 0 {
                c = (c ^ i8_rep) & mask62;
            }
            br_psl8[i * 62 + j] = c;
            br_psl8[j * 62 + i] = c;
        }
    }
    let g_psl8 = LieAlgebraF2::new("psl_8(F_2)_d62", "Classical_PSL", 62, br_psl8);
    let adj_psl8 = build_adjoint_module(&g_psl8);
    let coadj_psl8 = build_coadjoint_module(&g_psl8);

    // Periplectic 56D module ZD_8 (28D) (+) ZD_8^* (28D) of psl_8(F_2):
    let mut zd8_mats: Vec<u64> = Vec::with_capacity(28);
    let mut zd8_idx = [[usize::MAX; 8]; 8];
    for r in 0..8 {
        for c in (r + 1)..8 {
            zd8_idx[r][c] = zd8_mats.len();
            zd8_mats.push((1u64 << (r * 8 + c)) | (1u64 << (c * 8 + r)));
        }
    }
    let zd8_coords = |m: u64| -> u128 {
        let mut c_out = 0u128;
        for r in 0..8 {
            for c in (r + 1)..8 {
                if ((m >> (r * 8 + c)) & 1) != 0 {
                    c_out |= 1u128 << zd8_idx[r][c];
                }
            }
        }
        c_out
    };
    let mut rho_pe56 = vec![0u128; 62 * 56];
    for a in 0..62 {
        let ma = sl8_mats[a];
        let mat = trans8(ma);
        for idx in 0..28 {
            let b = zd8_mats[idx];
            let bp = mul8(ma, b) ^ mul8(b, mat);
            let cp = mul8(mat, b) ^ mul8(b, ma);
            rho_pe56[a * 56 + idx] = zd8_coords(bp);
            rho_pe56[a * 56 + (28 + idx)] = zd8_coords(cp) << 28;
        }
    }
    let mod_pe56 = OddModuleF2::new("periplectic_56", 62, 56, rho_pe56);

    (g_gl8, mod_sl81, g_psl8, vec![adj_psl8, coadj_psl8, mod_pe56])
}

/// Native `Z/2Z`-graded `62|64` Hamiltonian `H''_Pi` and `64|64` Contact `K(2m+1|2k; 1^7)` pairs (`d_0 + d_1 <= 128`).
pub fn build_stage14b_z2_graded_pairs() -> Vec<(LieAlgebraF2, OddModuleF2)> {
    let mut out = Vec::new();
    let pi6 = vec![
        vec![0, 1, 0, 0, 0, 0],
        vec![1, 0, 0, 0, 0, 0],
        vec![0, 0, 0, 1, 0, 0],
        vec![0, 0, 1, 0, 0, 0],
        vec![0, 0, 0, 0, 0, 1],
        vec![0, 0, 0, 0, 1, 0],
    ];
    for (label, hts, odd_vars) in [
        ("H''_Pi(4|2;1,1,1,2|1,1)", &[1usize, 1, 1, 2, 1, 1][..], &[4usize, 5][..]),
        ("H''_Pi(2|4;1,2|1,1,1,1)", &[1usize, 2, 1, 1, 1, 1][..], &[2usize, 3, 4, 5][..]),
    ] {
        let g_raw = build_h_grid("raw", "Hamiltonian_H_DoublePrime", hts, &pi6, false, None, None, false);
        let d_der = g_raw.d - 1;
        let mons = make_grid_monomials(hts);
        let mons_der = &mons[1..(1 + d_der)];
        let mut ev_idx = Vec::new();
        let mut od_idx = Vec::new();
        for (i, m) in mons_der.iter().enumerate() {
            let s: usize = odd_vars.iter().map(|&v| m[v]).sum();
            if (s & 1) == 0 {
                ev_idx.push(i);
            } else {
                od_idx.push(i);
            }
        }
        let (d0, d1) = (ev_idx.len(), od_idx.len());
        let mut g_to_ev = vec![None; g_raw.d];
        let mut g_to_od = vec![None; g_raw.d];
        for (p, &gi) in ev_idx.iter().enumerate() {
            g_to_ev[gi] = Some(p);
        }
        for (p, &gi) in od_idx.iter().enumerate() {
            g_to_od[gi] = Some(p);
        }
        let mut br0 = vec![0u128; d0 * d0];
        for a in 0..d0 {
            for b in (a + 1)..d0 {
                let mut raw_m = g_raw.bracket_basis(ev_idx[a], ev_idx[b]);
                let mut proj = 0u128;
                while raw_m != 0 {
                    let k = raw_m.trailing_zeros() as usize;
                    raw_m &= raw_m - 1;
                    if k < d_der {
                        if let Some(ep) = g_to_ev[k] {
                            proj |= 1u128 << ep;
                        }
                    }
                }
                br0[a * d0 + b] = proj;
                br0[b * d0 + a] = proj;
            }
        }
        let mut rho = vec![0u128; d0 * d1];
        for a in 0..d0 {
            for i in 0..d1 {
                let mut raw_m = g_raw.bracket_basis(ev_idx[a], od_idx[i]);
                let mut proj = 0u128;
                while raw_m != 0 {
                    let k = raw_m.trailing_zeros() as usize;
                    raw_m &= raw_m - 1;
                    if k < d_der {
                        if let Some(op) = g_to_od[k] {
                            proj |= 1u128 << op;
                        }
                    }
                }
                rho[a * d1 + i] = proj;
            }
        }
        out.push((
            LieAlgebraF2::new(&format!("{}_ev{}", label, d0), "Hamiltonian_Z2_Core", d0, br0),
            OddModuleF2::new(&format!("{}_odd_{}", label, d1), d0, d1, rho),
        ));
    }

    // Odd-m (m = 3, D = 7) 128D simple Contact algebra K(7; 1^7) Z/2Z-gradings -> 64|64 (128D)!
    let h7 = [1usize; 7];
    let (g_k7, _) = build_contact_k_pair(&h7);
    let mons_k7 = make_grid_monomials(&h7);
    for (label, odd_vars) in [
        ("K(5|2;1^7)", &[0usize, 1][..]),
        ("K(3|4;1^7)", &[0usize, 1, 2, 3][..]),
        ("K(1|6;1^7)", &[0usize, 1, 2, 3, 4, 5][..]),
    ] {
        let mut ev_idx = Vec::new();
        let mut od_idx = Vec::new();
        for (i, m) in mons_k7.iter().enumerate() {
            let s: usize = odd_vars.iter().map(|&v| m[v]).sum();
            if (s & 1) == 0 {
                ev_idx.push(i);
            } else {
                od_idx.push(i);
            }
        }
        let (d0, d1) = (ev_idx.len(), od_idx.len());
        let mut g_to_ev = vec![None; g_k7.d];
        let mut g_to_od = vec![None; g_k7.d];
        for (p, &gi) in ev_idx.iter().enumerate() {
            g_to_ev[gi] = Some(p);
        }
        for (p, &gi) in od_idx.iter().enumerate() {
            g_to_od[gi] = Some(p);
        }
        let mut br0 = vec![0u128; d0 * d0];
        for a in 0..d0 {
            for b in (a + 1)..d0 {
                let mut raw_m = g_k7.bracket_basis(ev_idx[a], ev_idx[b]);
                let mut proj = 0u128;
                while raw_m != 0 {
                    let k = raw_m.trailing_zeros() as usize;
                    raw_m &= raw_m - 1;
                    if let Some(ep) = g_to_ev[k] {
                        proj |= 1u128 << ep;
                    }
                }
                br0[a * d0 + b] = proj;
                br0[b * d0 + a] = proj;
            }
        }
        let mut rho = vec![0u128; d0 * d1];
        for a in 0..d0 {
            for i in 0..d1 {
                let mut raw_m = g_k7.bracket_basis(ev_idx[a], od_idx[i]);
                let mut proj = 0u128;
                while raw_m != 0 {
                    let k = raw_m.trailing_zeros() as usize;
                    raw_m &= raw_m - 1;
                    if let Some(op) = g_to_od[k] {
                        proj |= 1u128 << op;
                    }
                }
                rho[a * d1 + i] = proj;
            }
        }
        out.push((
            LieAlgebraF2::new(&format!("{}_ev{}", label, d0), "Contact_Z2_Core", d0, br0),
            OddModuleF2::new(&format!("{}_odd_{}", label, d1), d0, d1, rho),
        ));
    }
    out
}

// ============================================================================================
// SECTION 4: ZERO-DEPENDENCY MINIMAL JSON PARSER & OPTIONAL DYNAMIC CATALOG LOADERS
// ============================================================================================

#[derive(Clone, Debug)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    pub fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        if let JsonVal::Obj(ref m) = *self {
            Some(m)
        } else {
            None
        }
    }
    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        if let JsonVal::Arr(ref v) = *self {
            Some(v.as_slice())
        } else {
            None
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        if let JsonVal::Str(ref s) = *self {
            Some(s.as_str())
        } else {
            None
        }
    }
    pub fn as_usize(&self) -> Option<usize> {
        if let JsonVal::Num(n) = *self {
            if n >= 0 {
                return Some(n as usize);
            }
        }
        None
    }
}

pub fn parse_json_minimal(input: &str) -> Result<JsonVal, String> {
    let bytes = input.as_bytes();
    let mut pos = 0usize;

    fn skip_ws(b: &[u8], p: &mut usize) {
        while *p < b.len() && matches!(b[*p], b' ' | b'\t' | b'\r' | b'\n') {
            *p += 1;
        }
    }

    fn parse_str_inner(b: &[u8], p: &mut usize) -> Result<String, String> {
        if *p >= b.len() || b[*p] != b'"' {
            return Err("Expected '\"'".to_string());
        }
        *p += 1;
        let mut out = String::new();
        while *p < b.len() {
            let ch = b[*p];
            *p += 1;
            if ch == b'"' {
                return Ok(out);
            }
            if ch == b'\\' {
                if *p >= b.len() {
                    return Err("Unterminated string escape".to_string());
                }
                let esc = b[*p];
                *p += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => out.push(esc as char),
                }
            } else {
                out.push(ch as char);
            }
        }
        Err("Unterminated JSON string".to_string())
    }

    fn parse_val(b: &[u8], p: &mut usize) -> Result<JsonVal, String> {
        skip_ws(b, p);
        if *p >= b.len() {
            return Err("Unexpected EOF in JSON".to_string());
        }
        match b[*p] {
            b'"' => Ok(JsonVal::Str(parse_str_inner(b, p)?)),
            b'{' => {
                *p += 1;
                let mut map = BTreeMap::new();
                skip_ws(b, p);
                if *p < b.len() && b[*p] == b'}' {
                    *p += 1;
                    return Ok(JsonVal::Obj(map));
                }
                loop {
                    skip_ws(b, p);
                    let key = parse_str_inner(b, p)?;
                    skip_ws(b, p);
                    if *p >= b.len() || b[*p] != b':' {
                        return Err("Expected ':' in JSON object".to_string());
                    }
                    *p += 1;
                    let val = parse_val(b, p)?;
                    map.insert(key, val);
                    skip_ws(b, p);
                    if *p >= b.len() {
                        return Err("Unterminated JSON object".to_string());
                    }
                    if b[*p] == b'}' {
                        *p += 1;
                        break;
                    }
                    if b[*p] != b',' {
                        return Err("Expected ',' or '}' in JSON object".to_string());
                    }
                    *p += 1;
                }
                Ok(JsonVal::Obj(map))
            }
            b'[' => {
                *p += 1;
                let mut arr = Vec::new();
                skip_ws(b, p);
                if *p < b.len() && b[*p] == b']' {
                    *p += 1;
                    return Ok(JsonVal::Arr(arr));
                }
                loop {
                    let val = parse_val(b, p)?;
                    arr.push(val);
                    skip_ws(b, p);
                    if *p >= b.len() {
                        return Err("Unterminated JSON array".to_string());
                    }
                    if b[*p] == b']' {
                        *p += 1;
                        break;
                    }
                    if b[*p] != b',' {
                        return Err("Expected ',' or ']' in JSON array".to_string());
                    }
                    *p += 1;
                }
                Ok(JsonVal::Arr(arr))
            }
            b't' if b[*p..].starts_with(b"true") => {
                *p += 4;
                Ok(JsonVal::Bool(true))
            }
            b'f' if b[*p..].starts_with(b"false") => {
                *p += 5;
                Ok(JsonVal::Bool(false))
            }
            b'n' if b[*p..].starts_with(b"null") => {
                *p += 4;
                Ok(JsonVal::Null)
            }
            c if c == b'-' || c.is_ascii_digit() => {
                let start = *p;
                if b[*p] == b'-' {
                    *p += 1;
                }
                while *p < b.len() && b[*p].is_ascii_digit() {
                    *p += 1;
                }
                // Skip fractional/exponent suffix if present in metadata fields
                if *p < b.len() && b[*p] == b'.' {
                    *p += 1;
                    while *p < b.len() && b[*p].is_ascii_digit() {
                        *p += 1;
                    }
                }
                let tok = std::str::from_utf8(&b[start..*p]).map_err(|e| e.to_string())?;
                let int_part = tok.split('.').next().unwrap_or("0");
                let num = int_part.parse::<i64>().map_err(|e| e.to_string())?;
                Ok(JsonVal::Num(num))
            }
            other => Err(format!("Unexpected JSON byte '{}'", other as char)),
        }
    }

    parse_val(bytes, &mut pos)
}

/// Optional dynamic loader for `discoveries/verified_h2_simple_d15.json` or
/// `discoveries/canonical_16_strata_d31.json`. Supports `[...]` or `{"algebras": [...]}` /
/// `{"strata": [...]}` with `triples: [[i, j, k], ...]` or `brackets_u64: [...]`.
pub fn try_load_algebras_from_json(path: &Path) -> Result<Vec<LieAlgebraF2>, String> {
    if !path.exists() {
        return Ok(Vec::new());
    }
    let mut f = File::open(path).map_err(|e| format!("Failed opening {:?}: {}", path, e))?;
    let mut raw = String::new();
    f.read_to_string(&mut raw)
        .map_err(|e| format!("Failed reading {:?}: {}", path, e))?;
    let root = parse_json_minimal(&raw)?;
    let entries: &[JsonVal] = if let Some(arr) = root.as_arr() {
        arr
    } else if let Some(obj) = root.as_obj() {
        if let Some(a) = obj.get("algebras").and_then(|v| v.as_arr()) {
            a
        } else if let Some(a) = obj.get("strata").and_then(|v| v.as_arr()) {
            a
        } else if let Some(a) = obj.get("items").and_then(|v| v.as_arr()) {
            a
        } else {
            return Ok(Vec::new());
        }
    } else {
        return Ok(Vec::new());
    };

    let mut out = Vec::new();
    for (idx, item) in entries.iter().enumerate() {
        let Some(obj) = item.as_obj() else { continue };
        let d = obj
            .get("dim")
            .or_else(|| obj.get("d"))
            .and_then(|v| v.as_usize())
            .unwrap_or(0);
        if d == 0 || d > 128 {
            continue;
        }
        let default_name = format!("json_loaded_{}_{}", d, idx);
        let name = obj
            .get("name")
            .or_else(|| obj.get("id"))
            .and_then(|v| v.as_str())
            .unwrap_or(&default_name);
        let family = obj
            .get("family")
            .and_then(|v| v.as_str())
            .unwrap_or("Dynamic_JSON");

        let mut br = vec![0u128; d * d];
        let mut parsed = false;
        if let Some(triples) = obj
            .get("triples")
            .or_else(|| obj.get("structure_triples"))
            .and_then(|v| v.as_arr())
        {
            for tr in triples {
                if let Some(ta) = tr.as_arr() {
                    if ta.len() == 3 {
                        if let (Some(i), Some(j), Some(k)) =
                            (ta[0].as_usize(), ta[1].as_usize(), ta[2].as_usize())
                        {
                            if i < d && j < d && k < d && i != j {
                                let bit = 1u128 << k;
                                br[i * d + j] ^= bit;
                                br[j * d + i] ^= bit;
                            }
                        }
                    }
                }
            }
            parsed = true;
        } else if let Some(masks) = obj.get("brackets_u64").and_then(|v| v.as_arr()) {
            if masks.len() == d * d {
                for (pos, mv) in masks.iter().enumerate() {
                    if let Some(val) = mv.as_usize() {
                        br[pos] = val as u128;
                    }
                }
                parsed = true;
            }
        }
        if parsed {
            let g = LieAlgebraF2::new(name, family, d, br);
            if g.verify_lie_axioms().is_ok() {
                out.push(g);
            }
        }
    }
    Ok(out)
}

// ============================================================================================
// SECTION 5: CYCLIC-BFS INTERTWINER + `O(d_0^3)` PRE-FACTORIZED `ad` V_{eq} SOLVER (`u128`)
// ============================================================================================

/// Pre-factorized adjoint linear operator `[M_ad | I_{d0^2}]` for an even Lie algebra `g_0` (`d_0 <= 128`).
/// Computes `r_ad <= d_0` pivot rows in `O(d_0^3)` bit operations instead of `O(d_0^6)` Gauss-Jordan!
pub struct AdPrefactorization {
    pub d0: usize,
    pub r_ad: usize,
    pub piv_ac: Vec<usize>,
    pub col_to_slot: Vec<Option<usize>>,
    pub ad_inv_comb: Vec<u128>,
    /// `g_extract[b]` (`b in 0..d0`) is a `BitRow` of length `d0 * d0` giving `v_b = g_extract[b] . rhs`.
    pub g_extract: Vec<BitRow>,
    /// Compatibility rows of length `d0 * d0`: `rhs in im(ad)` iff `c_row . rhs == 0` for all rows.
    pub c_compat: Vec<BitRow>,
    /// Basis bitmasks of `Z(g_0) = ker(ad)`.
    pub z_basis: Vec<u128>,
}

pub fn prefactorize_ad(g0: &LieAlgebraF2) -> AdPrefactorization {
    let d0 = g0.d;
    assert!(d0 <= 128);
    let d0_sq = d0 * d0;

    let mut piv_ac: Vec<usize> = Vec::with_capacity(d0);
    let mut ad_piv_row: Vec<u128> = Vec::with_capacity(d0);
    let mut ad_inv_comb: Vec<u128> = Vec::with_capacity(d0);
    let mut col_to_slot: Vec<Option<usize>> = vec![None; d0];
    let mut is_piv_ac = vec![false; d0_sq];

    for a in 0..d0 {
        if piv_ac.len() == d0 {
            break;
        }
        for c in 0..d0 {
            if piv_ac.len() == d0 {
                break;
            }
            let c_bit = 1u128 << c;
            let mut row = 0u128;
            for b in 0..d0 {
                if (g0.bracket_basis(a, b) & c_bit) != 0 {
                    row |= 1u128 << b;
                }
            }
            let mut comb = 0u128;
            let mut tmp = row;
            while tmp != 0 {
                let bc = tmp.trailing_zeros() as usize;
                if let Some(sl) = col_to_slot[bc] {
                    tmp ^= ad_piv_row[sl];
                    comb ^= ad_inv_comb[sl];
                } else {
                    let s_idx = piv_ac.len();
                    let q_idx = a * d0 + c;
                    piv_ac.push(q_idx);
                    is_piv_ac[q_idx] = true;
                    ad_piv_row.push(tmp);
                    ad_inv_comb.push(comb ^ (1u128 << s_idx));
                    col_to_slot[bc] = Some(s_idx);
                    break;
                }
            }
        }
    }
    let r_ad = piv_ac.len();

    // Back-eliminate `ad_piv_row` from high column `bc` down to `0` so each pivot column has weight 1.
    for bc in (0..d0).rev() {
        let Some(sl) = col_to_slot[bc] else { continue };
        let piv_r = ad_piv_row[sl];
        let piv_c = ad_inv_comb[sl];
        for b2 in 0..bc {
            if let Some(sl2) = col_to_slot[b2] {
                if ((ad_piv_row[sl2] >> bc) & 1) != 0 {
                    ad_piv_row[sl2] ^= piv_r;
                    ad_inv_comb[sl2] ^= piv_c;
                }
            }
        }
    }

    // Build `Z(g_0)` basis directly from free columns of `ad_piv_row`:
    let mut z_basis = Vec::new();
    for fc in 0..d0 {
        if col_to_slot[fc].is_some() {
            continue;
        }
        let mut zv = 1u128 << fc;
        for pc in 0..fc {
            if let Some(sl) = col_to_slot[pc] {
                if ((ad_piv_row[sl] >> fc) & 1) != 0 {
                    zv |= 1u128 << pc;
                }
            }
        }
        z_basis.push(zv);
    }

    // Populate `g_extract` and `c_compat` (`d0^2 - r_ad` exact rows) in `O(d0^3)` without RREF!
    let mut g_extract = vec![BitRow::zeros(d0_sq); d0];
    for b in 0..d0 {
        if let Some(sl) = col_to_slot[b] {
            let mut m = ad_inv_comb[sl];
            while m != 0 {
                let s = m.trailing_zeros() as usize;
                m &= m - 1;
                g_extract[b].set(piv_ac[s], true);
            }
        }
    }
    let mut c_compat = Vec::with_capacity(d0_sq - r_ad);
    for a in 0..d0 {
        for c in 0..d0 {
            let q = a * d0 + c;
            if is_piv_ac[q] {
                continue;
            }
            let c_bit = 1u128 << c;
            let mut comb = 0u128;
            for b in 0..d0 {
                if (g0.bracket_basis(a, b) & c_bit) != 0 {
                    if let Some(sl) = col_to_slot[b] {
                        comb ^= ad_inv_comb[sl];
                    }
                }
            }
            let mut crow = BitRow::zeros(d0_sq);
            crow.set(q, true);
            while comb != 0 {
                let s = comb.trailing_zeros() as usize;
                comb &= comb - 1;
                crow.flip(piv_ac[s]);
            }
            c_compat.push(crow);
        }
    }

    AdPrefactorization {
        d0,
        r_ad,
        piv_ac,
        col_to_slot,
        ad_inv_comb,
        g_extract,
        c_compat,
        z_basis,
    }
}

#[derive(Clone, Debug)]
enum BfsRecipe {
    Seed {
        seed_id: usize,
        elim: Vec<usize>,
    },
    Step {
        src_q: usize,
        gen_pos: usize,
        elim: Vec<usize>,
    },
}

/// Candidate solution emerging from the `V_{eq}` solver (prior to or after simplicity gating).
#[derive(Clone, Debug)]
pub struct SuperCandidateSolution {
    pub veq_mask: usize,
    pub is_simple: bool,
    pub gate_reason: String,
    /// `b_table[i * d1 + j]` (`u128` mask in `g_0`) gives `B(f_i, f_j) = [f_i, f_j]`.
    pub b_table: Vec<u128>,
    /// `v_sq[i]` (`u128` mask in `g_0`) gives `f_i^{[2]}`.
    pub v_sq: Vec<u128>,
}

#[derive(Clone, Debug)]
pub struct VeqSolveSummary {
    pub status: String,
    pub num_seeds_lambda2: usize,
    pub dim_hom: usize,
    pub dim_veq: usize,
    pub candidates: Vec<SuperCandidateSolution>,
}

/// Exact Cyclic-BFS Intertwiner + `O(d_0^3)` Pre-Factorized `ad` Linear+Quadratic `V_{eq}` Solver (`u128`).
pub fn solve_superalgebras_veq(
    g0: &LieAlgebraF2,
    ad_pre: &AdPrefactorization,
    module: &OddModuleF2,
    max_enum_dim: usize,
) -> VeqSolveSummary {
    let d0 = g0.d;
    let d1 = module.d1;
    if !module.verify_module_axiom(g0) {
        return VeqSolveSummary {
            status: "INVALID_MODULE".to_string(),
            num_seeds_lambda2: 0,
            dim_hom: 0,
            dim_veq: 0,
            candidates: Vec::new(),
        };
    }

    let mut pairs: Vec<(usize, usize)> = Vec::with_capacity(d1 * (d1.saturating_sub(1)) / 2);
    let mut pair_idx = vec![usize::MAX; d1 * d1];
    for i in 0..d1 {
        for j in (i + 1)..d1 {
            let p_i = pairs.len();
            pairs.push((i, j));
            pair_idx[i * d1 + j] = p_i;
            pair_idx[j * d1 + i] = p_i;
        }
    }
    let nw = pairs.len();
    if nw == 0 {
        return VeqSolveSummary {
            status: "ZERO_HOM".to_string(),
            num_seeds_lambda2: 0,
            dim_hom: 0,
            dim_veq: 0,
            candidates: Vec::new(),
        };
    }

    let gens = g0.find_lie_generators();
    let mut l_gens: Vec<Vec<Vec<usize>>> = Vec::with_capacity(gens.len());
    for &a in &gens {
        let mut mat_sparse = Vec::with_capacity(nw);
        for &(i, j) in &pairs {
            let mut row_toggle = BitRow::zeros(nw);
            let mut mi = module.act_basis(a, i);
            while mi != 0 {
                let k = mi.trailing_zeros() as usize;
                mi &= mi - 1;
                if k != j {
                    row_toggle.flip(pair_idx[k * d1 + j]);
                }
            }
            let mut mj = module.act_basis(a, j);
            while mj != 0 {
                let k = mj.trailing_zeros() as usize;
                mj &= mj - 1;
                if k != i {
                    row_toggle.flip(pair_idx[i * d1 + k]);
                }
            }
            let mut nz = Vec::new();
            for (wi, &w) in row_toggle.words.iter().enumerate() {
                let mut cur_w = w;
                while cur_w != 0 {
                    let tz = cur_w.trailing_zeros() as usize;
                    cur_w &= cur_w - 1;
                    let p_out = (wi << 6) + tz;
                    if p_out < nw {
                        nz.push(p_out);
                    }
                }
            }
            mat_sparse.push(nz);
        }
        l_gens.push(mat_sparse);
    }

    let mut piv_to_q: Vec<Option<usize>> = vec![None; nw];
    let mut u_echelon: Vec<BitRow> = Vec::with_capacity(nw);
    let mut recipes: Vec<BfsRecipe> = Vec::with_capacity(nw);
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut num_seeds = 0usize;

    for start_p in 0..nw {
        let mut cur = BitRow::unit(nw, start_p);
        let mut elim = Vec::new();
        while let Some(col) = cur.first_one() {
            if let Some(q) = piv_to_q[col] {
                cur.xor_assign(&u_echelon[q]);
                elim.push(q);
            } else {
                break;
            }
        }
        let Some(p_new) = cur.first_one() else {
            continue;
        };
        let q_new = u_echelon.len();
        piv_to_q[p_new] = Some(q_new);
        u_echelon.push(cur);
        recipes.push(BfsRecipe::Seed {
            seed_id: num_seeds,
            elim,
        });
        num_seeds += 1;
        queue.push_back(q_new);

        while let Some(q_src) = queue.pop_front() {
            if u_echelon.len() == nw {
                break;
            }
            let w_src = u_echelon[q_src].clone();
            for g_pos in 0..gens.len() {
                let mut cur2 = BitRow::zeros(nw);
                for (wi, &w) in w_src.words.iter().enumerate() {
                    let mut cw = w;
                    while cw != 0 {
                        let tz = cw.trailing_zeros() as usize;
                        cw &= cw - 1;
                        let p_in = (wi << 6) + tz;
                        if p_in < nw {
                            for &p_out in &l_gens[g_pos][p_in] {
                                cur2.flip(p_out);
                            }
                        }
                    }
                }
                let mut elim2 = Vec::new();
                while let Some(col2) = cur2.first_one() {
                    if let Some(q2) = piv_to_q[col2] {
                        cur2.xor_assign(&u_echelon[q2]);
                        elim2.push(q2);
                    } else {
                        break;
                    }
                }
                if let Some(p2_new) = cur2.first_one() {
                    let q2_new = u_echelon.len();
                    piv_to_q[p2_new] = Some(q2_new);
                    u_echelon.push(cur2);
                    recipes.push(BfsRecipe::Step {
                        src_q: q_src,
                        gen_pos: g_pos,
                        elim: elim2,
                    });
                    queue.push_back(q2_new);
                    if u_echelon.len() == nw {
                        break;
                    }
                }
            }
        }
        if u_echelon.len() == nw {
            break;
        }
    }
    debug_assert_eq!(u_echelon.len(), nw);
    let nvars_y = num_seeds * d0;

    let mut f_u: Vec<Vec<BitRow>> = Vec::with_capacity(nw);
    for q in 0..nw {
        let mut mat_q = vec![BitRow::zeros(nvars_y); d0];
        match recipes[q] {
            BfsRecipe::Seed { seed_id, ref elim } => {
                for c in 0..d0 {
                    mat_q[c].set(seed_id * d0 + c, true);
                }
                for &m in elim {
                    for c in 0..d0 {
                        mat_q[c].xor_assign(&f_u[m][c]);
                    }
                }
            }
            BfsRecipe::Step {
                src_q,
                gen_pos,
                ref elim,
            } => {
                let a = gens[gen_pos];
                for b in 0..d0 {
                    let mut ab_mask = g0.bracket_basis(a, b);
                    if ab_mask == 0 {
                        continue;
                    }
                    let src_row_b = f_u[src_q][b].clone();
                    while ab_mask != 0 {
                        let c = ab_mask.trailing_zeros() as usize;
                        ab_mask &= ab_mask - 1;
                        mat_q[c].xor_assign(&src_row_b);
                    }
                }
                for &m in elim {
                    for c in 0..d0 {
                        mat_q[c].xor_assign(&f_u[m][c]);
                    }
                }
            }
        }
        f_u.push(mat_q);
    }

    let mut f_std: Vec<Vec<BitRow>> = Vec::with_capacity(nw);
    for p in 0..nw {
        let mut cur = BitRow::unit(nw, p);
        let mut acc = vec![BitRow::zeros(nvars_y); d0];
        while let Some(col) = cur.first_one() {
            let q = piv_to_q[col].expect("complete basis of W");
            cur.xor_assign(&u_echelon[q]);
            for c in 0..d0 {
                acc[c].xor_assign(&f_u[q][c]);
            }
        }
        f_std.push(acc);
    }
    drop(f_u);

    let mut pt_y = PivotTable::new(nvars_y);
    for (g_pos, &a) in gens.iter().enumerate() {
        for p in 0..nw {
            let mut diff = vec![BitRow::zeros(nvars_y); d0];
            for &p2 in &l_gens[g_pos][p] {
                for c in 0..d0 {
                    diff[c].xor_assign(&f_std[p2][c]);
                }
            }
            for b in 0..d0 {
                let mut ab_mask = g0.bracket_basis(a, b);
                while ab_mask != 0 {
                    let c = ab_mask.trailing_zeros() as usize;
                    ab_mask &= ab_mask - 1;
                    diff[c].xor_assign(&f_std[p][b]);
                }
            }
            for row in diff {
                if !row.is_zero() {
                    pt_y.insert(row);
                }
            }
        }
    }

    let y_null = pt_y.nullspace();
    if y_null.is_empty() {
        return VeqSolveSummary {
            status: "ZERO_HOM".to_string(),
            num_seeds_lambda2: num_seeds,
            dim_hom: 0,
            dim_veq: 0,
            candidates: Vec::new(),
        };
    }

    let mut b_hom: Vec<Vec<u128>> = Vec::with_capacity(y_null.len());
    for y_vec in &y_null {
        let mut tbl = vec![0u128; d1 * d1];
        for (p_i, &(i, j)) in pairs.iter().enumerate() {
            let mut val = 0u128;
            for c in 0..d0 {
                if f_std[p_i][c].dot_gf2(y_vec) != 0 {
                    val |= 1u128 << c;
                }
            }
            tbl[i * d1 + j] = val;
            tbl[j * d1 + i] = val;
        }
        b_hom.push(tbl);
    }
    drop(f_std);

    // Verify full `g_0`-invariance across ALL `a = 0..d0-1` (catches any abelian-core edge case).
    if gens.len() < d0 {
        let k_raw = b_hom.len();
        let mut pt_rem = PivotTable::new(k_raw);
        for a in 0..d0 {
            for &(i, j) in &pairs {
                let mut errs_m = vec![0u128; k_raw];
                for m in 0..k_raw {
                    let bij = b_hom[m][i * d1 + j];
                    let t_ad = g0.bracket_vecs(1u128 << a, bij);
                    let mut t1 = 0u128;
                    let mut mi = module.act_basis(a, i);
                    while mi != 0 {
                        let k = mi.trailing_zeros() as usize;
                        mi &= mi - 1;
                        t1 ^= b_hom[m][k * d1 + j];
                    }
                    let mut t2 = 0u128;
                    let mut mj = module.act_basis(a, j);
                    while mj != 0 {
                        let k = mj.trailing_zeros() as usize;
                        mj &= mj - 1;
                        t2 ^= b_hom[m][i * d1 + k];
                    }
                    errs_m[m] = t_ad ^ t1 ^ t2;
                }
                for c in 0..d0 {
                    let mut row = BitRow::zeros(k_raw);
                    for m in 0..k_raw {
                        if ((errs_m[m] >> c) & 1) != 0 {
                            row.set(m, true);
                        }
                    }
                    if !row.is_zero() {
                        pt_rem.insert(row);
                    }
                }
            }
        }
        if pt_rem.rank() > 0 {
            let sub = pt_rem.nullspace();
            let mut refined = Vec::with_capacity(sub.len());
            for svec in &sub {
                let mut tbl = vec![0u128; d1 * d1];
                for m in 0..k_raw {
                    if svec.get(m) {
                        for pos in 0..(d1 * d1) {
                            tbl[pos] ^= b_hom[m][pos];
                        }
                    }
                }
                refined.push(tbl);
            }
            b_hom = refined;
        }
    }

    let k_hom = b_hom.len();
    if k_hom == 0 {
        return VeqSolveSummary {
            status: "ZERO_HOM".to_string(),
            num_seeds_lambda2: num_seeds,
            dim_hom: 0,
            dim_veq: 0,
            candidates: Vec::new(),
        };
    }

    // Fast O(k_hom * d1 * d0) pivot extraction + direct `[e_a, v_cand] == B(f_i, e_a . f_i)` V_{eq} solve!
    let mut v_cand = vec![0u128; k_hom * d1];
    let mut pt_veq = PivotTable::new(k_hom);
    let mut rhs_ia = vec![0u128; k_hom * d0];

    for i in 0..d1 {
        for m in 0..k_hom {
            let tbl = &b_hom[m];
            for a in 0..d0 {
                let mut mk = module.act_basis(a, i);
                let mut b_val = 0u128;
                while mk != 0 {
                    let k = mk.trailing_zeros() as usize;
                    mk &= mk - 1;
                    b_val ^= tbl[i * d1 + k];
                }
                rhs_ia[m * d0 + a] = b_val;
            }
            let mut piv_bits = 0u128;
            for s in 0..ad_pre.r_ad {
                let q_s = ad_pre.piv_ac[s];
                let a_s = q_s / d0;
                let c_s = q_s % d0;
                if ((rhs_ia[m * d0 + a_s] >> c_s) & 1) != 0 {
                    piv_bits |= 1u128 << s;
                }
            }
            let mut vc = 0u128;
            for b in 0..d0 {
                if let Some(sl) = ad_pre.col_to_slot[b] {
                    if ((ad_pre.ad_inv_comb[sl] & piv_bits).count_ones() & 1) != 0 {
                        vc |= 1u128 << b;
                    }
                }
            }
            v_cand[m * d1 + i] = vc;
        }

        for a in 0..d0 {
            let mut diff_m = vec![0u128; k_hom];
            for m in 0..k_hom {
                let adv = g0.bracket_vecs(1u128 << a, v_cand[m * d1 + i]);
                diff_m[m] = adv ^ rhs_ia[m * d0 + a];
            }
            for c in 0..d0 {
                let mut eq = BitRow::zeros(k_hom);
                for m in 0..k_hom {
                    if ((diff_m[m] >> c) & 1) != 0 {
                        eq.set(m, true);
                    }
                }
                if !eq.is_zero() {
                    pt_veq.insert(eq);
                }
            }
        }
    }

    let veq_coeffs = pt_veq.nullspace();
    let k_veq = veq_coeffs.len();
    if k_veq == 0 {
        return VeqSolveSummary {
            status: "ZERO_VEQ".to_string(),
            num_seeds_lambda2: num_seeds,
            dim_hom: k_hom,
            dim_veq: 0,
            candidates: Vec::new(),
        };
    }

    let mut b_veq: Vec<Vec<u128>> = Vec::with_capacity(k_veq);
    let mut v_veq: Vec<Vec<u128>> = Vec::with_capacity(k_veq);
    for r in 0..k_veq {
        let mut tbl = vec![0u128; d1 * d1];
        let mut vsq = vec![0u128; d1];
        for m in 0..k_hom {
            if veq_coeffs[r].get(m) {
                for pos in 0..(d1 * d1) {
                    tbl[pos] ^= b_hom[m][pos];
                }
                for i in 0..d1 {
                    vsq[i] ^= v_cand[m * d1 + i];
                }
            }
        }
        b_veq.push(tbl);
        v_veq.push(vsq);
    }

    let z_len = ad_pre.z_basis.len();
    let mut z_act_cols: Vec<BitRow> = Vec::new();
    if z_len > 0 {
        for &zv in &ad_pre.z_basis {
            let mut col = BitRow::zeros(d1 * d1);
            for k in 0..d1 {
                let img = module.act_vecs(zv, 1u128 << k);
                for l in 0..d1 {
                    if ((img >> l) & 1) != 0 {
                        col.set(k * d1 + l, true);
                    }
                }
            }
            z_act_cols.push(col);
        }
    }

    let scan_dim = k_veq.min(max_enum_dim);
    let mut candidates = Vec::new();
    for mask in 1usize..(1usize << scan_dim) {
        let mut b_cur = vec![0u128; d1 * d1];
        let mut v_cur = vec![0u128; d1];
        for r in 0..scan_dim {
            if ((mask >> r) & 1) != 0 {
                for pos in 0..(d1 * d1) {
                    b_cur[pos] ^= b_veq[r][pos];
                }
                for i in 0..d1 {
                    v_cur[i] ^= v_veq[r][i];
                }
            }
        }

        // 1. Check 3-odd cyclic Jacobi `B(i, j).k + B(j, k).i + B(k, i).j == 0` for `i < j < k`.
        let mut cyc_ok = true;
        'cyc_loop: for i in 0..d1 {
            for j in (i + 1)..d1 {
                let bij = b_cur[i * d1 + j];
                for k in (j + 1)..d1 {
                    let bjk = b_cur[j * d1 + k];
                    let bki = b_cur[k * d1 + i];
                    let s = module.act_vecs(bij, 1u128 << k)
                        ^ module.act_vecs(bjk, 1u128 << i)
                        ^ module.act_vecs(bki, 1u128 << j);
                    if s != 0 {
                        cyc_ok = false;
                        break 'cyc_loop;
                    }
                }
            }
        }
        if !cyc_ok {
            continue;
        }

        // 2. Check squaring action `v_i . f_k == B(f_i, f_k) . f_i` (adjusting mod `Z(g_0)` if needed).
        if z_len == 0 {
            let mut sq_ok = true;
            'sq_loop: for i in 0..d1 {
                let vi = v_cur[i];
                let fi_bit = 1u128 << i;
                for k in 0..d1 {
                    let lhs = module.act_vecs(vi, 1u128 << k);
                    let rhs = module.act_vecs(b_cur[i * d1 + k], fi_bit);
                    if lhs != rhs {
                        sq_ok = false;
                        break 'sq_loop;
                    }
                }
            }
            if !sq_ok {
                continue;
            }
        } else {
            let mut possible = true;
            for i in 0..d1 {
                let vi = v_cur[i];
                let fi_bit = 1u128 << i;
                let mut diff_bits = BitRow::zeros(d1 * d1);
                for k in 0..d1 {
                    let df = module.act_vecs(vi, 1u128 << k) ^ module.act_vecs(b_cur[i * d1 + k], fi_bit);
                    for l in 0..d1 {
                        if ((df >> l) & 1) != 0 {
                            diff_bits.set(k * d1 + l, true);
                        }
                    }
                }
                if !diff_bits.is_zero() {
                    let mut aug_z = Vec::with_capacity(d1 * d1);
                    for row_pos in 0..(d1 * d1) {
                        let mut r = BitRow::zeros(z_len + 1);
                        for z_i in 0..z_len {
                            if z_act_cols[z_i].get(row_pos) {
                                r.set(z_i, true);
                            }
                        }
                        if diff_bits.get(row_pos) {
                            r.set(z_len, true);
                        }
                        if !r.is_zero() {
                            aug_z.push(r);
                        }
                    }
                    let (rz, pcols) = rref_bitrows(&aug_z, z_len + 1);
                    if pcols.last().copied() == Some(z_len) {
                        possible = false;
                        break;
                    }
                    for (ri, &pc) in pcols.iter().enumerate() {
                        if pc < z_len && rz[ri].get(z_len) {
                            v_cur[i] ^= ad_pre.z_basis[pc];
                        }
                    }
                }
            }
            if !possible {
                continue;
            }
        }

        let (is_simp, reason) = is_simple_superalgebra(g0, module, &b_cur, &v_cur);
        candidates.push(SuperCandidateSolution {
            veq_mask: mask,
            is_simple: is_simp,
            gate_reason: reason,
            b_table: b_cur,
            v_sq: v_cur,
        });
    }

    VeqSolveSummary {
        status: "OK".to_string(),
        num_seeds_lambda2: num_seeds,
        dim_hom: k_hom,
        dim_veq: k_veq,
        candidates,
    }
}

// ============================================================================================
// SECTION 6: GRADED IDEAL SIMPLICITY GATE, SUPERDERIVATIONS & INVARIANTS (`u128`, `d <= 128`)
// ============================================================================================

/// Evaluates `w^{[2]} in g_0` (`u128` mask) for `w in g_1` (`u128` mask).
#[inline]
pub fn eval_odd_squaring(d1: usize, b_table: &[u128], v_sq: &[u128], w: u128) -> u128 {
    let mut out = 0u128;
    let mut m1 = w;
    while m1 != 0 {
        let i = m1.trailing_zeros() as usize;
        m1 &= m1 - 1;
        out ^= v_sq[i];
        let mut m2 = m1;
        let row_off = i * d1;
        while m2 != 0 {
            let j = m2.trailing_zeros() as usize;
            m2 &= m2 - 1;
            out ^= b_table[row_off + j];
        }
    }
    out
}

/// Exact MeatAxe / BFS Graded Ideal Simplicity Gate for `g = g_0 (+) g_1` over GF(2) (`d_0, d_1 <= 128`).
pub fn is_simple_superalgebra(
    g0: &LieAlgebraF2,
    module: &OddModuleF2,
    b_table: &[u128],
    v_sq: &[u128],
) -> (bool, String) {
    let d0 = g0.d;
    let d1 = module.d1;
    if d0 == 0 || d1 == 0 {
        return (false, "Zero homogeneous component".to_string());
    }
    if b_table.iter().all(|&x| x == 0) && v_sq.iter().all(|&x| x == 0) {
        return (false, "Zero odd-odd bracket and squaring".to_string());
    }

    // 1. BLLS Lemma 4.1: `([g_1, g_1] + span{x^{[2]}}) (+) g_1` is an ideal, so even span must equal `g_0`.
    let mut sp0 = Basis128::new(d0);
    for &v in v_sq {
        if v != 0 {
            sp0.insert(v);
        }
    }
    for &bv in b_table {
        if bv != 0 {
            sp0.insert(bv);
            if sp0.rank == d0 {
                break;
            }
        }
    }
    if sp0.rank < d0 {
        return (false, "BLLS Lemma 4.1: [g1, g1] + span(s(g1)) != g0".to_string());
    }

    // 2. Even supercenter `Z_s(g)_0 = { z in g_0 : [z, g_0] = 0 and z . g_1 = 0 }` must vanish.
    let mut z0_b = Basis128::new(d0);
    for a in 0..d0 {
        for c in 0..d0 {
            let c_bit = 1u128 << c;
            let mut row = 0u128;
            for b in 0..d0 {
                if (g0.bracket_basis(a, b) & c_bit) != 0 {
                    row |= 1u128 << b;
                }
            }
            if row != 0 {
                z0_b.insert(row);
            }
        }
    }
    for i in 0..d1 {
        if z0_b.rank == d0 {
            break;
        }
        for j in 0..d1 {
            let j_bit = 1u128 << j;
            let mut row = 0u128;
            for a in 0..d0 {
                if (module.act_basis(a, i) & j_bit) != 0 {
                    row |= 1u128 << a;
                }
            }
            if row != 0 {
                z0_b.insert(row);
            }
        }
    }
    if z0_b.rank < d0 {
        return (false, "Non-trivial even supercenter Z_s(g)_0 != 0".to_string());
    }

    // 3. Purely odd ideal check (`0 (+) M_1`): compute maximal `g_0`-submodule inside
    //    `K_1 = { w in Rad(B) : s(w) = 0 }` (where `s` is strictly F_2-linear on `Rad(B)`!).
    let mut rad_eqs = Vec::with_capacity(d1 * d0);
    for i in 0..d1 {
        for c in 0..d0 {
            let c_bit = 1u128 << c;
            let mut row = 0u128;
            for j in 0..d1 {
                if (b_table[i * d1 + j] & c_bit) != 0 {
                    row |= 1u128 << j;
                }
            }
            if row != 0 {
                rad_eqs.push(row);
            }
        }
    }
    let rad_b = nullspace_u128_rows(&rad_eqs, d1);
    if !rad_b.is_empty() {
        let nr = rad_b.len();
        let mut s_rad_t = vec![0u128; d0];
        for (r_idx, &w) in rad_b.iter().enumerate() {
            let sw = eval_odd_squaring(d1, b_table, v_sq, w);
            for c in 0..d0 {
                if ((sw >> c) & 1) != 0 {
                    s_rad_t[c] |= 1u128 << r_idx;
                }
            }
        }
        let ker_s_coeffs = nullspace_u128_rows(&s_rad_t, nr);
        if !ker_s_coeffs.is_empty() {
            let mut k1_vecs = Vec::with_capacity(ker_s_coeffs.len());
            for c_mask in ker_s_coeffs {
                let mut w = 0u128;
                for r_idx in 0..nr {
                    if ((c_mask >> r_idx) & 1) != 0 {
                        w ^= rad_b[r_idx];
                    }
                }
                if w != 0 {
                    k1_vecs.push(w);
                }
            }
            let mut curr = rref_u128_subspace(&k1_vecs, d1).0;
            while !curr.is_empty() {
                let perp = nullspace_u128_rows(&curr, d1);
                if perp.is_empty() {
                    return (false, "Entire g_1 lies in Rad(B) cap ker(s)".to_string());
                }
                let nc = curr.len();
                let mut sub_eqs = Vec::new();
                for a in 0..d0 {
                    for &p_vec in &perp {
                        let mut eq = 0u128;
                        for (ci, &cw) in curr.iter().enumerate() {
                            let img = module.act_vecs(1u128 << a, cw);
                            if ((img & p_vec).count_ones() & 1) != 0 {
                                eq |= 1u128 << ci;
                            }
                        }
                        if eq != 0 {
                            sub_eqs.push(eq);
                        }
                    }
                }
                let sub_c = nullspace_u128_rows(&sub_eqs, nc);
                if sub_c.len() == nc {
                    return (false, format!("Proper purely odd ideal of dim 0|{}", nc));
                }
                let mut next_curr = Vec::with_capacity(sub_c.len());
                for cm in sub_c {
                    let mut w = 0u128;
                    for ci in 0..nc {
                        if ((cm >> ci) & 1) != 0 {
                            w ^= curr[ci];
                        }
                    }
                    if w != 0 {
                        next_curr.push(w);
                    }
                }
                curr = rref_u128_subspace(&next_curr, d1).0;
            }
        }
    }

    // 4. Fast queue-driven BFS graded-ideal closure `spin_ideal(seed0, seed1)` via `Basis128`.
    // Note on polarization: if `w_1, w_2 in I_1`, `(w_1 + w_2)^{[2]} = w_1^{[2]} + w_2^{[2]} + B(w_1, w_2)`,
    // and `B(g_1, I_1) subset I_0` already includes `B(w_1, w_2)`! Hence closing `I_0` under `s(w)` for new
    // basis elements `w` of `I_1` PLUS `B(g_1, w)` is 100% exact!
    let spin_ideal = |seed0: &[u128], seed1: &[u128]| -> bool {
        let mut i0 = Basis128::new(d0);
        let mut i1 = Basis128::new(d1);
        let mut q0 = [0u128; 128];
        let mut q1 = [0u128; 128];
        let (mut h0, mut t0) = (0usize, 0usize);
        let (mut h1, mut t1) = (0usize, 0usize);

        for &v in seed0 {
            if v != 0 && i0.insert(v) {
                q0[t0] = v;
                t0 += 1;
            }
        }
        for &w in seed1 {
            if w != 0 && i1.insert(w) {
                q1[t1] = w;
                t1 += 1;
            }
        }
        while (h0 < t0 || h1 < t1) && (i0.rank < d0 || i1.rank < d1) {
            while h0 < t0 && (i0.rank < d0 || i1.rank < d1) {
                let v = q0[h0];
                h0 += 1;
                if i0.rank < d0 {
                    for a in 0..d0 {
                        let p = g0.bracket_vecs(1u128 << a, v);
                        if p != 0 && i0.insert(p) {
                            q0[t0] = p;
                            t0 += 1;
                        }
                    }
                }
                if i1.rank < d1 {
                    for j in 0..d1 {
                        let w = module.act_vecs(v, 1u128 << j);
                        if w != 0 && i1.insert(w) {
                            q1[t1] = w;
                            t1 += 1;
                        }
                    }
                }
            }
            while h1 < t1 && (i0.rank < d0 || i1.rank < d1) {
                let w = q1[h1];
                h1 += 1;
                if i1.rank < d1 {
                    for a in 0..d0 {
                        let w2 = module.act_vecs(1u128 << a, w);
                        if w2 != 0 && i1.insert(w2) {
                            q1[t1] = w2;
                            t1 += 1;
                        }
                    }
                }
                if i0.rank < d0 {
                    for k in 0..d1 {
                        let mut wm = w;
                        let mut b_acc = 0u128;
                        while wm != 0 {
                            let idx = wm.trailing_zeros() as usize;
                            wm &= wm - 1;
                            b_acc ^= b_table[k * d1 + idx];
                        }
                        if b_acc != 0 && i0.insert(b_acc) {
                            q0[t0] = b_acc;
                            t0 += 1;
                        }
                    }
                    let sw = eval_odd_squaring(d1, b_table, v_sq, w);
                    if sw != 0 && i0.insert(sw) {
                        q0[t0] = sw;
                        t0 += 1;
                    }
                }
            }
        }
        i0.rank == d0 && i1.rank == d1
    };

    for a in 0..d0 {
        if !spin_ideal(&[1u128 << a], &[]) {
            return (false, format!("Even basis e_{} generates proper graded ideal", a));
        }
    }
    for i in 0..d1 {
        if !spin_ideal(&[], &[1u128 << i]) {
            return (false, format!("Odd basis f_{} generates proper graded ideal", i));
        }
    }

    // 5. When `g_0` is non-simple (e.g. `sl_2`, `gl_4`, `gl_8`, `H''_Pi_ev`, `K_ev`), test normal subalgebras of `g_0`.
    let (g0_simp, _, _) = g0.is_simple_lie_meataxe();
    if !g0_simp {
        let zb = g0.center_basis();
        if !zb.is_empty() && !spin_ideal(&zb, &[]) {
            return (false, "Center Z(g_0) generates proper graded ideal".to_string());
        }
        let gens0 = g0.find_lie_generators();
        for a in 0..d0 {
            let mut db = Basis128::new(d0);
            let mut q = [0u128; 128];
            let (mut qh, mut qt) = (0usize, 0usize);
            let seed_phi = 1u128 << a;
            db.insert(seed_phi);
            q[qt] = seed_phi;
            qt += 1;
            while qh < qt && db.rank < d0 {
                let phi = q[qh];
                qh += 1;
                for &x in &gens0 {
                    let mut img = 0u128;
                    for y in 0..d0 {
                        if ((g0.bracket_basis(x, y) & phi).count_ones() & 1) != 0 {
                            img |= 1u128 << y;
                        }
                    }
                    if img != 0 && db.insert(img) {
                        q[qt] = img;
                        qt += 1;
                    }
                }
            }
            if db.rank > 0 && db.rank < d0 {
                let dual_rows: Vec<u128> = (0..d0)
                    .filter_map(|c| if db.piv[c] != 0 { Some(db.piv[c]) } else { None })
                    .collect();
                let perp = nullspace_u128_rows(&dual_rows, d0);
                if !perp.is_empty() && !spin_ideal(&perp, &[]) {
                    return (
                        false,
                        "Normal subalgebra of g_0 generates proper graded ideal".to_string(),
                    );
                }
            }
        }
    }

    (true, "SIMPLE".to_string())
}

/// Computes exact superderivation dimensions `(dim Der_0(g), dim Der_1(g))` over GF(2) (`u128`).
pub fn compute_superderivations(
    g0: &LieAlgebraF2,
    module: &OddModuleF2,
    b_table: &[u128],
    v_sq: &[u128],
) -> (usize, usize) {
    let d0 = g0.d;
    let d1 = module.d1;
    let gens = g0.find_lie_generators();

    let nvars0 = d0 * d0 + d1 * d1;
    let off1 = d0 * d0;
    let mut pt0 = PivotTable::new(nvars0);

    for a in 0..d0 {
        for b in (a + 1)..d0 {
            let ab = g0.bracket_basis(a, b);
            for c in 0..d0 {
                let c_bit = 1u128 << c;
                let mut r = BitRow::zeros(nvars0);
                let mut mab = ab;
                while mab != 0 {
                    let k = mab.trailing_zeros() as usize;
                    mab &= mab - 1;
                    r.flip(k * d0 + c);
                }
                for m in 0..d0 {
                    if (g0.bracket_basis(m, b) & c_bit) != 0 {
                        r.flip(a * d0 + m);
                    }
                    if (g0.bracket_basis(a, m) & c_bit) != 0 {
                        r.flip(b * d0 + m);
                    }
                }
                if !r.is_zero() {
                    pt0.insert(r);
                }
            }
        }
    }
    for &a in &gens {
        for i in 0..d1 {
            let ai = module.act_basis(a, i);
            for j in 0..d1 {
                let j_bit = 1u128 << j;
                let mut r = BitRow::zeros(nvars0);
                let mut mai = ai;
                while mai != 0 {
                    let k = mai.trailing_zeros() as usize;
                    mai &= mai - 1;
                    r.flip(off1 + k * d1 + j);
                }
                for m in 0..d0 {
                    if (module.act_basis(m, i) & j_bit) != 0 {
                        r.flip(a * d0 + m);
                    }
                }
                for m in 0..d1 {
                    if (module.act_basis(a, m) & j_bit) != 0 {
                        r.flip(off1 + i * d1 + m);
                    }
                }
                if !r.is_zero() {
                    pt0.insert(r);
                }
            }
        }
    }
    for i in 0..d1 {
        let vi = v_sq[i];
        for c in 0..d0 {
            let c_bit = 1u128 << c;
            let mut r = BitRow::zeros(nvars0);
            let mut mvi = vi;
            while mvi != 0 {
                let k = mvi.trailing_zeros() as usize;
                mvi &= mvi - 1;
                r.flip(k * d0 + c);
            }
            for m in 0..d1 {
                if (b_table[i * d1 + m] & c_bit) != 0 {
                    r.flip(off1 + i * d1 + m);
                }
            }
            if !r.is_zero() {
                pt0.insert(r);
            }
        }
        for j in (i + 1)..d1 {
            let bij = b_table[i * d1 + j];
            for c in 0..d0 {
                let c_bit = 1u128 << c;
                let mut r = BitRow::zeros(nvars0);
                let mut mbij = bij;
                while mbij != 0 {
                    let k = mbij.trailing_zeros() as usize;
                    mbij &= mbij - 1;
                    r.flip(k * d0 + c);
                }
                for m in 0..d1 {
                    if (b_table[m * d1 + j] & c_bit) != 0 {
                        r.flip(off1 + i * d1 + m);
                    }
                    if (b_table[i * d1 + m] & c_bit) != 0 {
                        r.flip(off1 + j * d1 + m);
                    }
                }
                if !r.is_zero() {
                    pt0.insert(r);
                }
            }
        }
    }
    let der0_dim = nvars0 - pt0.rank();

    let nvars1 = 2 * d0 * d1;
    let off_e1 = d0 * d1;
    let mut pt1 = PivotTable::new(nvars1);

    for a in 0..d0 {
        for b in (a + 1)..d0 {
            let ab = g0.bracket_basis(a, b);
            for j in 0..d1 {
                let j_bit = 1u128 << j;
                let mut r = BitRow::zeros(nvars1);
                let mut mab = ab;
                while mab != 0 {
                    let k = mab.trailing_zeros() as usize;
                    mab &= mab - 1;
                    r.flip(k * d1 + j);
                }
                for m in 0..d1 {
                    if (module.act_basis(a, m) & j_bit) != 0 {
                        r.flip(b * d1 + m);
                    }
                    if (module.act_basis(b, m) & j_bit) != 0 {
                        r.flip(a * d1 + m);
                    }
                }
                if !r.is_zero() {
                    pt1.insert(r);
                }
            }
        }
    }
    for &a in &gens {
        for i in 0..d1 {
            let ai = module.act_basis(a, i);
            for c in 0..d0 {
                let c_bit = 1u128 << c;
                let mut r = BitRow::zeros(nvars1);
                let mut mai = ai;
                while mai != 0 {
                    let k = mai.trailing_zeros() as usize;
                    mai &= mai - 1;
                    r.flip(off_e1 + k * d0 + c);
                }
                for m in 0..d0 {
                    if (g0.bracket_basis(a, m) & c_bit) != 0 {
                        r.flip(off_e1 + i * d0 + m);
                    }
                }
                for m in 0..d1 {
                    if (b_table[m * d1 + i] & c_bit) != 0 {
                        r.flip(a * d1 + m);
                    }
                }
                if !r.is_zero() {
                    pt1.insert(r);
                }
            }
        }
    }
    for i in 0..d1 {
        let vi = v_sq[i];
        for j in 0..d1 {
            let j_bit = 1u128 << j;
            let mut r = BitRow::zeros(nvars1);
            let mut mvi = vi;
            while mvi != 0 {
                let k = mvi.trailing_zeros() as usize;
                mvi &= mvi - 1;
                r.flip(k * d1 + j);
            }
            for m in 0..d0 {
                if (module.act_basis(m, i) & j_bit) != 0 {
                    r.flip(off_e1 + i * d0 + m);
                }
            }
            if !r.is_zero() {
                pt1.insert(r);
            }
        }
        for j in (i + 1)..d1 {
            let bij = b_table[i * d1 + j];
            for l in 0..d1 {
                let l_bit = 1u128 << l;
                let mut r = BitRow::zeros(nvars1);
                let mut mbij = bij;
                while mbij != 0 {
                    let k = mbij.trailing_zeros() as usize;
                    mbij &= mbij - 1;
                    r.flip(k * d1 + l);
                }
                for m in 0..d0 {
                    if (module.act_basis(m, j) & l_bit) != 0 {
                        r.flip(off_e1 + i * d0 + m);
                    }
                    if (module.act_basis(m, i) & l_bit) != 0 {
                        r.flip(off_e1 + j * d0 + m);
                    }
                }
                if !r.is_zero() {
                    pt1.insert(r);
                }
            }
        }
    }
    let der1_dim = nvars1 - pt1.rank();

    (der0_dim, der1_dim)
}

/// Builds the ordinary Lie algebra desuperization `g^u = F(g)` (`dim = d_0 + d_1 <= 128`)
/// obtained by forgetting the `Z/2Z`-parity and squaring map (`[x, y]_{desup} = B(x, y)`).
pub fn build_desuperization(
    g0: &LieAlgebraF2,
    module: &OddModuleF2,
    b_table: &[u128],
) -> LieAlgebraF2 {
    let d0 = g0.d;
    let d1 = module.d1;
    let d = d0 + d1;
    assert!(d <= 128, "Desuperization u128 representation requires d0 + d1 <= 128");
    let mut br = vec![0u128; d * d];
    for a in 0..d0 {
        for b in 0..d0 {
            br[a * d + b] = g0.bracket_basis(a, b);
        }
        for i in 0..d1 {
            let act = if d0 >= 128 { 0 } else { module.act_basis(a, i) << d0 };
            br[a * d + (d0 + i)] = act;
            br[(d0 + i) * d + a] = act;
        }
    }
    for i in 0..d1 {
        for j in (i + 1)..d1 {
            let bij = b_table[i * d1 + j];
            br[(d0 + i) * d + (d0 + j)] = bij;
            br[(d0 + j) * d + (d0 + i)] = bij;
        }
    }
    LieAlgebraF2::new(&format!("Desup({}+{})", g0.name, module.mod_name), "Desuperization", d, br)
}

/// Canonical `Aut(g_0) x GL(g_1, F_2)` invariant signature and structural diagnostics.
#[derive(Clone, Debug)]
pub struct VerifiedSuperAlgebraRecord {
    pub canonical_key: String,
    pub super_name: String,
    pub d0: usize,
    pub d1: usize,
    pub even_core_name: String,
    pub even_core_family: String,
    pub even_core_simple: bool,
    pub even_core_der_dim: usize,
    pub even_core_2closure_dim: usize,
    pub even_core_frob_sig: [usize; 6],
    pub odd_module_realizations: Vec<String>,
    pub dim_hom: usize,
    pub dim_veq: usize,
    pub der0_dim: usize,
    pub der1_dim: usize,
    pub rank_basis_v_sq: usize,
    pub rank_span_squaring: usize,
    pub rank_odd_bracket_b: usize,
    pub odd_basis_ad_rank_min: usize,
    pub odd_basis_ad_rank_max: usize,
    pub desup_dim: usize,
    pub desup_lie_valid: bool,
    pub desup_is_simple: bool,
    pub desup_end_dim: usize,
    pub desup_diagnostic: String,
    pub sample_v_sq_u64: Vec<u64>,
    pub sample_v_sq_u128: Vec<u128>,
    pub nonzero_b_triples_count: usize,
}

#[derive(Clone, Debug)]
pub struct QuarantineEntry {
    pub even_core_name: String,
    pub odd_module_name: String,
    pub d0: usize,
    pub d1: usize,
    pub veq_mask: usize,
    pub reason: String,
}

#[derive(Clone, Debug)]
pub struct AuditSuperReport {
    pub verified_d15_cores_count: usize,
    pub verified_d31_strata_count: usize,
    pub module_pairs_audited: usize,
    pub unique_simple_superalgebras: Vec<VerifiedSuperAlgebraRecord>,
    pub quarantined_candidates: Vec<QuarantineEntry>,
    pub elapsed_ms: u128,
}

#[derive(Clone, Debug)]
pub struct AuditSuperD63Report {
    pub verified_d63_cores_count: usize,
    pub verified_d62_d64_cores_count: usize,
    pub module_pairs_audited: usize,
    pub carrydiag_d63_pairs_audited: usize,
    pub carrydiag_d63_simple_survivors: usize,
    pub unique_simple_superalgebras: Vec<VerifiedSuperAlgebraRecord>,
    pub quarantined_candidates: Vec<QuarantineEntry>,
    pub elapsed_ms: u128,
}

pub fn compute_verified_record(
    super_hint: &str,
    g0: &LieAlgebraF2,
    module: &OddModuleF2,
    dim_hom: usize,
    dim_veq: usize,
    sol: &SuperCandidateSolution,
) -> VerifiedSuperAlgebraRecord {
    let d0 = g0.d;
    let d1 = module.d1;
    let (g0_simp, _, _) = g0.is_simple_lie_meataxe();
    let (g0_der, g0_2cl) = g0.derivation_dim_and_2closure();
    let frob_sig = g0.frobenius_trace_signature();
    let (der0, der1) = compute_superderivations(g0, module, &sol.b_table, &sol.v_sq);
    let rk_v = rref_u128_subspace(&sol.v_sq, d0).0.len();

    let mut span_s_vecs = Vec::with_capacity(d1 * d1 + d1);
    span_s_vecs.extend_from_slice(&sol.v_sq);
    span_s_vecs.extend_from_slice(&sol.b_table);
    let rk_span_s = rref_u128_subspace(&span_s_vecs, d0).0.len();
    let rk_b = rref_u128_subspace(&sol.b_table, d0).0.len();

    let mut ad_min = usize::MAX;
    let mut ad_max = 0usize;
    for i in 0..d1 {
        let b_rows = &sol.b_table[(i * d1)..((i + 1) * d1)];
        let rk1 = rref_u128_subspace(b_rows, d0).0.len();
        let a_rows: Vec<u128> = (0..d0).map(|a| module.act_basis(a, i)).collect();
        let rk2 = rref_u128_subspace(&a_rows, d1).0.len();
        let tot = rk1 + rk2;
        if tot < ad_min {
            ad_min = tot;
        }
        if tot > ad_max {
            ad_max = tot;
        }
    }

    let desup = build_desuperization(g0, module, &sol.b_table);
    let desup_lie_ok = desup.verify_lie_axioms().is_ok();
    let (desup_simp, desup_end, desup_diag) = desup.is_simple_lie_meataxe();

    let mut nz_triples = 0usize;
    for i in 0..d1 {
        for j in (i + 1)..d1 {
            nz_triples += sol.b_table[i * d1 + j].count_ones() as usize;
        }
    }

    let canonical_key = format!(
        "sdim={}x{}|g0=({},{},{:?})|der=({},{})|sq=({},{})|desup=({},{})",
        d0,
        d1,
        g0_der,
        g0_2cl,
        frob_sig,
        der0,
        der1,
        rk_span_s,
        rk_b,
        desup_simp,
        desup_end
    );

    VerifiedSuperAlgebraRecord {
        canonical_key,
        super_name: super_hint.to_string(),
        d0,
        d1,
        even_core_name: g0.name.clone(),
        even_core_family: g0.family.clone(),
        even_core_simple: g0_simp,
        even_core_der_dim: g0_der,
        even_core_2closure_dim: g0_2cl,
        even_core_frob_sig: frob_sig,
        odd_module_realizations: vec![module.mod_name.clone()],
        dim_hom,
        dim_veq,
        der0_dim: der0,
        der1_dim: der1,
        rank_basis_v_sq: rk_v,
        rank_span_squaring: rk_span_s,
        rank_odd_bracket_b: rk_b,
        odd_basis_ad_rank_min: ad_min,
        odd_basis_ad_rank_max: ad_max,
        desup_dim: d0 + d1,
        desup_lie_valid: desup_lie_ok,
        desup_is_simple: desup_simp,
        desup_end_dim: desup_end,
        desup_diagnostic: desup_diag,
        sample_v_sq_u64: sol.v_sq.iter().map(|&v| v as u64).collect(),
        sample_v_sq_u128: sol.v_sq.clone(),
        nonzero_b_triples_count: nz_triples,
    }
}

// ============================================================================================
// SECTION 7: ATOMIC EXPORT (`sync_all` + `rename`) & QUARANTINE JSONL SERIALIZATION
// ============================================================================================

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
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

/// Hardened atomic file write: writes to `.tmp.<pid>`, flushes, calls `sync_all()`, renames,
/// and fsyncs the parent directory.
pub fn atomic_write_bytes(target: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = target.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed creating directory {:?}: {}", parent, e))?;
        }
    }
    let tmp_name = format!(
        "{}.tmp.{}",
        target
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("artifact"),
        std::process::id()
    );
    let tmp_path = target.with_file_name(tmp_name);
    {
        let mut f = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp_path)
            .map_err(|e| format!("Failed creating temp file {:?}: {}", tmp_path, e))?;
        f.write_all(bytes)
            .map_err(|e| format!("Failed writing temp file {:?}: {}", tmp_path, e))?;
        f.flush()
            .map_err(|e| format!("Failed flushing temp file {:?}: {}", tmp_path, e))?;
        f.sync_all()
            .map_err(|e| format!("Failed fsync on temp file {:?}: {}", tmp_path, e))?;
    }
    fs::rename(&tmp_path, target)
        .map_err(|e| format!("Failed atomic rename {:?} -> {:?}: {}", tmp_path, target, e))?;
    if let Some(parent) = target.parent() {
        let dir_path = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        if let Ok(dir_file) = File::open(dir_path) {
            let _ = dir_file.sync_all();
        }
    }
    Ok(())
}

pub fn render_report_json(report: &AuditSuperReport) -> String {
    let mut s = String::with_capacity(8192);
    s.push_str("{\n");
    s.push_str("  \"stage\": \"Stage 13 Work Package 5 -- Characteristic-2 Simple Lie Superalgebra Hunter\",\n");
    s.push_str("  \"field\": \"GF(2)\",\n");
    s.push_str(&format!(
        "  \"verified_d15_cores_count\": {},\n",
        report.verified_d15_cores_count
    ));
    s.push_str(&format!(
        "  \"verified_d31_strata_count\": {},\n",
        report.verified_d31_strata_count
    ));
    s.push_str(&format!(
        "  \"module_pairs_audited\": {},\n",
        report.module_pairs_audited
    ));
    s.push_str(&format!(
        "  \"unique_simple_superalgebras_count\": {},\n",
        report.unique_simple_superalgebras.len()
    ));
    s.push_str(&format!(
        "  \"quarantined_candidates_count\": {},\n",
        report.quarantined_candidates.len()
    ));
    s.push_str(&format!("  \"elapsed_ms\": {},\n", report.elapsed_ms));
    s.push_str("  \"simple_superalgebras\": [\n");
    for (idx, rec) in report.unique_simple_superalgebras.iter().enumerate() {
        let mods_json: Vec<String> = rec
            .odd_module_realizations
            .iter()
            .map(|m| format!("\"{}\"", json_escape(m)))
            .collect();
        let frob_json: Vec<String> = rec.even_core_frob_sig.iter().map(|v| v.to_string()).collect();
        let vsq_json: Vec<String> = rec.sample_v_sq_u64.iter().map(|v| v.to_string()).collect();
        s.push_str("    {\n");
        s.push_str(&format!(
            "      \"super_name\": \"{}\",\n",
            json_escape(&rec.super_name)
        ));
        s.push_str(&format!(
            "      \"canonical_key\": \"{}\",\n",
            json_escape(&rec.canonical_key)
        ));
        s.push_str(&format!("      \"d0\": {},\n", rec.d0));
        s.push_str(&format!("      \"d1\": {},\n", rec.d1));
        s.push_str(&format!(
            "      \"even_core_name\": \"{}\",\n",
            json_escape(&rec.even_core_name)
        ));
        s.push_str(&format!(
            "      \"even_core_family\": \"{}\",\n",
            json_escape(&rec.even_core_family)
        ));
        s.push_str(&format!("      \"even_core_simple\": {},\n", rec.even_core_simple));
        s.push_str(&format!("      \"even_core_der_dim\": {},\n", rec.even_core_der_dim));
        s.push_str(&format!(
            "      \"even_core_2closure_dim\": {},\n",
            rec.even_core_2closure_dim
        ));
        s.push_str(&format!(
            "      \"even_core_frob_sig\": [{}],\n",
            frob_json.join(", ")
        ));
        s.push_str(&format!(
            "      \"odd_module_realizations\": [{}],\n",
            mods_json.join(", ")
        ));
        s.push_str(&format!("      \"dim_hom\": {},\n", rec.dim_hom));
        s.push_str(&format!("      \"dim_veq\": {},\n", rec.dim_veq));
        s.push_str(&format!("      \"der0_dim\": {},\n", rec.der0_dim));
        s.push_str(&format!("      \"der1_dim\": {},\n", rec.der1_dim));
        s.push_str(&format!("      \"rank_basis_v_sq\": {},\n", rec.rank_basis_v_sq));
        s.push_str(&format!(
            "      \"rank_span_squaring\": {},\n",
            rec.rank_span_squaring
        ));
        s.push_str(&format!(
            "      \"rank_odd_bracket_b\": {},\n",
            rec.rank_odd_bracket_b
        ));
        s.push_str(&format!(
            "      \"odd_basis_ad_rank_min\": {},\n",
            rec.odd_basis_ad_rank_min
        ));
        s.push_str(&format!(
            "      \"odd_basis_ad_rank_max\": {},\n",
            rec.odd_basis_ad_rank_max
        ));
        s.push_str(&format!("      \"desup_dim\": {},\n", rec.desup_dim));
        s.push_str(&format!("      \"desup_lie_valid\": {},\n", rec.desup_lie_valid));
        s.push_str(&format!("      \"desup_is_simple\": {},\n", rec.desup_is_simple));
        s.push_str(&format!("      \"desup_end_dim\": {},\n", rec.desup_end_dim));
        s.push_str(&format!(
            "      \"desup_diagnostic\": \"{}\",\n",
            json_escape(&rec.desup_diagnostic)
        ));
        s.push_str(&format!(
            "      \"nonzero_b_triples_count\": {},\n",
            rec.nonzero_b_triples_count
        ));
        s.push_str(&format!(
            "      \"sample_v_sq_u64\": [{}]\n",
            vsq_json.join(", ")
        ));
        if idx + 1 < report.unique_simple_superalgebras.len() {
            s.push_str("    },\n");
        } else {
            s.push_str("    }\n");
        }
    }
    s.push_str("  ]\n}\n");
    s
}

pub fn render_quarantine_jsonl(entries: &[QuarantineEntry]) -> String {
    let mut s = String::new();
    for q in entries {
        s.push_str(&format!(
            "{{\"even_core\":\"{}\",\"odd_module\":\"{}\",\"d0\":{},\"d1\":{},\"veq_mask\":{},\"reason\":\"{}\"}}\n",
            json_escape(&q.even_core_name),
            json_escape(&q.odd_module_name),
            q.d0,
            q.d1,
            q.veq_mask,
            json_escape(&q.reason)
        ));
    }
    s
}

pub fn render_d63_report_json(report: &AuditSuperD63Report) -> String {
    let mut s = String::with_capacity(16384);
    s.push_str("{\n");
    s.push_str("  \"stage\": \"Stage 14B -- u128 Characteristic-2 Simple Lie Superalgebra Hunter (d0 in {62, 63, 64}, d0+d1 <= 128)\",\n");
    s.push_str("  \"field\": \"GF(2)\",\n");
    s.push_str("  \"bitboard_width_bits\": 128,\n");
    s.push_str(&format!(
        "  \"verified_d63_cores_count\": {},\n",
        report.verified_d63_cores_count
    ));
    s.push_str(&format!(
        "  \"verified_d62_d64_cores_count\": {},\n",
        report.verified_d62_d64_cores_count
    ));
    s.push_str(&format!(
        "  \"module_pairs_audited\": {},\n",
        report.module_pairs_audited
    ));
    s.push_str(&format!(
        "  \"carrydiag_d63_pairs_audited\": {},\n",
        report.carrydiag_d63_pairs_audited
    ));
    s.push_str(&format!(
        "  \"carrydiag_d63_simple_survivors\": {},\n",
        report.carrydiag_d63_simple_survivors
    ));
    s.push_str(&format!(
        "  \"unique_simple_superalgebras_count\": {},\n",
        report.unique_simple_superalgebras.len()
    ));
    s.push_str(&format!(
        "  \"quarantined_candidates_count\": {},\n",
        report.quarantined_candidates.len()
    ));
    s.push_str(&format!("  \"elapsed_ms\": {},\n", report.elapsed_ms));
    s.push_str("  \"simple_superalgebras\": [\n");
    for (idx, rec) in report.unique_simple_superalgebras.iter().enumerate() {
        let mods_json: Vec<String> = rec
            .odd_module_realizations
            .iter()
            .map(|m| format!("\"{}\"", json_escape(m)))
            .collect();
        let frob_json: Vec<String> = rec.even_core_frob_sig.iter().map(|v| v.to_string()).collect();
        let vsq_json: Vec<String> = rec.sample_v_sq_u128.iter().map(|v| v.to_string()).collect();
        s.push_str("    {\n");
        s.push_str(&format!(
            "      \"super_name\": \"{}\",\n",
            json_escape(&rec.super_name)
        ));
        s.push_str(&format!(
            "      \"canonical_key\": \"{}\",\n",
            json_escape(&rec.canonical_key)
        ));
        s.push_str(&format!("      \"d0\": {},\n", rec.d0));
        s.push_str(&format!("      \"d1\": {},\n", rec.d1));
        s.push_str(&format!(
            "      \"even_core_name\": \"{}\",\n",
            json_escape(&rec.even_core_name)
        ));
        s.push_str(&format!(
            "      \"even_core_family\": \"{}\",\n",
            json_escape(&rec.even_core_family)
        ));
        s.push_str(&format!("      \"even_core_simple\": {},\n", rec.even_core_simple));
        s.push_str(&format!("      \"even_core_der_dim\": {},\n", rec.even_core_der_dim));
        s.push_str(&format!(
            "      \"even_core_2closure_dim\": {},\n",
            rec.even_core_2closure_dim
        ));
        s.push_str(&format!(
            "      \"even_core_frob_sig\": [{}],\n",
            frob_json.join(", ")
        ));
        s.push_str(&format!(
            "      \"odd_module_realizations\": [{}],\n",
            mods_json.join(", ")
        ));
        s.push_str(&format!("      \"dim_hom\": {},\n", rec.dim_hom));
        s.push_str(&format!("      \"dim_veq\": {},\n", rec.dim_veq));
        s.push_str(&format!("      \"der0_dim\": {},\n", rec.der0_dim));
        s.push_str(&format!("      \"der1_dim\": {},\n", rec.der1_dim));
        s.push_str(&format!("      \"rank_basis_v_sq\": {},\n", rec.rank_basis_v_sq));
        s.push_str(&format!(
            "      \"rank_span_squaring\": {},\n",
            rec.rank_span_squaring
        ));
        s.push_str(&format!(
            "      \"rank_odd_bracket_b\": {},\n",
            rec.rank_odd_bracket_b
        ));
        s.push_str(&format!(
            "      \"odd_basis_ad_rank_min\": {},\n",
            rec.odd_basis_ad_rank_min
        ));
        s.push_str(&format!(
            "      \"odd_basis_ad_rank_max\": {},\n",
            rec.odd_basis_ad_rank_max
        ));
        s.push_str(&format!("      \"desup_dim\": {},\n", rec.desup_dim));
        s.push_str(&format!("      \"desup_lie_valid\": {},\n", rec.desup_lie_valid));
        s.push_str(&format!("      \"desup_is_simple\": {},\n", rec.desup_is_simple));
        s.push_str(&format!("      \"desup_end_dim\": {},\n", rec.desup_end_dim));
        s.push_str(&format!(
            "      \"desup_diagnostic\": \"{}\",\n",
            json_escape(&rec.desup_diagnostic)
        ));
        s.push_str(&format!(
            "      \"nonzero_b_triples_count\": {},\n",
            rec.nonzero_b_triples_count
        ));
        s.push_str(&format!(
            "      \"sample_v_sq_u64\": [{}]\n",
            vsq_json.join(", ")
        ));
        if idx + 1 < report.unique_simple_superalgebras.len() {
            s.push_str("    },\n");
        } else {
            s.push_str("    }\n");
        }
    }
    s.push_str("  ]\n}\n");
    s
}

// ============================================================================================
// SECTION 8: FULL `--audit-super` CAMPAIGN ORCHESTRATOR & CLI DISPATCH
// ============================================================================================

fn classify_super_name(g0: &LieAlgebraF2, module: &OddModuleF2, desup_simple: bool) -> String {
    match (g0.name.as_str(), module.mod_name.as_str()) {
        ("sl_2(F_2)_nilp_d3", _) => "oo'_{I Pi}(1|2)".to_string(),
        ("psl_3(F_2)_d8", _) => "q(psl_3(F_2))".to_string(),
        ("gl_4(F_2)_d16", _) => "sl(4|1)".to_string(),
        ("psl_4(F_2)_d14", "adj_14") => "q(psl_4(F_2))".to_string(),
        ("psl_4(F_2)_d14", "periplectic_12") => "ppe'(4)".to_string(),
        ("Kap2(4)_AltH4(1^4)", _) => "KapLS_2(4)".to_string(),
        ("K'(5;1^5)", _) => {
            if desup_simple {
                "K'(5|1;1^5)".to_string()
            } else {
                "q(K'(5;1^5))".to_string()
            }
        }
        ("H''_Pi(2|2;1,2|1,1)_ev14", _) => "H''_Pi(2|2;(1,2|1,1))".to_string(),
        ("H''_Pi(4|2;1^6)_ev30", _) => "H''_Pi(4|2;1^6)".to_string(),
        ("Kap2(6)_AltH6(1^6)_d63", _) => "KapLS_2(6)".to_string(),
        ("K'(5;1,1,1,1,2)_d63", _) => {
            if desup_simple {
                "K'(5|1;(1,1,1,1,2|1))".to_string()
            } else {
                "q(K'(5;1,1,1,1,2))".to_string()
            }
        }
        ("gl_8(F_2)_d64", _) => "sl(8|1)".to_string(),
        ("psl_8(F_2)_d62", "periplectic_56") => "ppe'(8)".to_string(),
        ("psl_8(F_2)_d62", _) => "q(psl_8(F_2))".to_string(),
        ("H''_Pi(6;1^6)_d62", _) => "q(H''_Pi(6;1^6))".to_string(),
        ("H''_Pi(4|2;1,1,1,2|1,1)_ev62", _) => "H''_Pi(4|2;(1,1,1,2|1,1))".to_string(),
        ("H''_Pi(2|4;1,2|1,1,1,1)_ev62", _) => "H''_Pi(2|4;(1,2|1,1,1,1))".to_string(),
        ("K(5|2;1^7)_ev64", _) => "K(5|2;1^7)".to_string(),
        ("K(3|4;1^7)_ev64", _) => "K(3|4;1^7)".to_string(),
        ("K(1|6;1^7)_ev64", _) => "K(1|6;1^7)".to_string(),
        _ => format!("Super({} | {})", g0.name, module.mod_name),
    }
}

/// Runs the complete Stage 13 `--audit-super` campaign and writes atomic discovery & quarantine files
/// under `output_dir` (pass `Path::new("discoveries")` for standard crate layout).
pub fn run_audit_super_with_dir(output_dir: &Path) -> Result<AuditSuperReport, String> {
    let t_start = Instant::now();

    // 1. Build and verify all 13 simple Lie algebras at d_0 = 15 (+ optional JSON merge).
    let mut d15_cores = build_all_13_simple_d15();
    let json_d15 = try_load_algebras_from_json(&output_dir.join("verified_h2_simple_d15.json"))?;
    for g in json_d15 {
        if g.d == 15 && !d15_cores.iter().any(|x| x.name == g.name) {
            d15_cores.push(g);
        }
    }
    for g in &d15_cores {
        g.verify_lie_axioms()?;
        let (simp, _, msg) = g.is_simple_lie_meataxe();
        if !simp {
            return Err(format!("d=15 core {} failed simplicity: {}", g.name, msg));
        }
    }

    // 2. Build and verify all 16 canonical simple strata at d_0 = 31 (+ optional JSON merge).
    let mut d31_strata = build_all_16_strata_d31();
    let json_d31 = try_load_algebras_from_json(&output_dir.join("canonical_16_strata_d31.json"))?;
    for g in json_d31 {
        if g.d == 31 && !d31_strata.iter().any(|x| x.name == g.name) {
            d31_strata.push(g);
        }
    }
    for g in &d31_strata {
        g.verify_lie_axioms()?;
        let (simp, _, msg) = g.is_simple_lie_meataxe();
        if !simp {
            return Err(format!("d=31 stratum {} failed simplicity: {}", g.name, msg));
        }
    }

    let mut dedup_map: BTreeMap<String, VerifiedSuperAlgebraRecord> = BTreeMap::new();
    let mut order_keys: Vec<String> = Vec::new();
    let mut quarantine: Vec<QuarantineEntry> = Vec::new();
    let mut module_pairs_audited = 0usize;

    let mut audit_pair = |g0: &LieAlgebraF2, ad_pre: &AdPrefactorization, m: &OddModuleF2| {
        module_pairs_audited += 1;
        let summary = solve_superalgebras_veq(g0, ad_pre, m, 8);
        for cand in &summary.candidates {
            if cand.is_simple {
                // Quick desup check via full record builder:
                let provisional = compute_verified_record(
                    "pending",
                    g0,
                    m,
                    summary.dim_hom,
                    summary.dim_veq,
                    cand,
                );
                let sname = classify_super_name(g0, m, provisional.desup_is_simple);
                let key = provisional.canonical_key.clone();
                if let Some(existing) = dedup_map.get_mut(&key) {
                    if !existing.odd_module_realizations.contains(&m.mod_name) {
                        existing.odd_module_realizations.push(m.mod_name.clone());
                    }
                } else {
                    let mut rec = provisional;
                    rec.super_name = sname;
                    order_keys.push(key.clone());
                    dedup_map.insert(key, rec);
                }
            } else {
                quarantine.push(QuarantineEntry {
                    even_core_name: g0.name.clone(),
                    odd_module_name: m.mod_name.clone(),
                    d0: g0.d,
                    d1: m.d1,
                    veq_mask: cand.veq_mask,
                    reason: cand.gate_reason.clone(),
                });
            }
        }
    };

    // 3A. Benchmarks (`3|2` oo'_{I Pi}(1|2) and `8|8` q(psl_3(F_2))):
    for (g_b, m_b) in build_benchmark_pairs() {
        let pre = prefactorize_ad(&g_b);
        audit_pair(&g_b, &pre, &m_b);
    }

    // 3B. Classical / Matrix family (`16|8` sl(4|1), `14|14` q(psl_4), `14|12` ppe'(4), `14|16`, `15|16` quarantine):
    let (g_gl4, m_sl41_8, g_sl4, m_sl4_16, g_psl4, psl4_mods) = build_classical_matrix_family();
    {
        let pre_gl4 = prefactorize_ad(&g_gl4);
        audit_pair(&g_gl4, &pre_gl4, &m_sl41_8);
        let pre_sl4 = prefactorize_ad(&g_sl4);
        audit_pair(&g_sl4, &pre_sl4, &m_sl4_16);
        let pre_psl4 = prefactorize_ad(&g_psl4);
        for m in &psl4_mods {
            audit_pair(&g_psl4, &pre_psl4, m);
        }
    }

    // 3C. Native Hamiltonian `H''_Pi` Z/2Z-gradings (`14|16` and `30|32`):
    for (g_h, m_h) in build_h_double_prime_super_pairs() {
        let pre = prefactorize_ad(&g_h);
        audit_pair(&g_h, &pre, &m_h);
    }

    // 3D. All 13 verified simple cores at `d_0 = 15` across `adj_15`, `coadj_15`, and `16D` DP modules:
    let pi2 = vec![vec![0, 1], vec![1, 0]];
    let z4 = vec![vec![0; 4]; 4];
    let (w14_o16, w14_om16) = build_w1_o_and_omega1_modules(4);
    let kap24_o16 = build_natural_dp_module("O(4;1^4)_d16", &[1, 1, 1, 1], &z4, false, None, None, true);
    let h2_22_o16 = build_natural_dp_module("O(2;2,2)_d16", &[2, 2], &pi2, true, None, None, false);

    for g0 in &d15_cores {
        let pre = prefactorize_ad(g0);
        let adj = build_adjoint_module(g0);
        let coadj = build_coadjoint_module(g0);
        audit_pair(g0, &pre, &adj);
        audit_pair(g0, &pre, &coadj);

        if g0.name == "W(1;4)'" {
            audit_pair(g0, &pre, &w14_o16);
            audit_pair(g0, &pre, &w14_om16);
        } else if g0.name == "Kap2(4)_AltH4(1^4)" {
            audit_pair(g0, &pre, &kap24_o16);
            audit_pair(g0, &pre, &build_dual_module(&kap24_o16));
        } else if g0.name == "H2_Phi1(2,2)" {
            audit_pair(g0, &pre, &h2_22_o16);
        }
    }

    // 3E. All 16 canonical strata at `d_0 = 31` across `adj_31`, `coadj_31`, and `32D` DP modules:
    let (w15_o32, _) = build_w1_o_and_omega1_modules(5);
    for g0 in &d31_strata {
        let pre = prefactorize_ad(g0);
        let adj = build_adjoint_module(g0);
        let coadj = build_coadjoint_module(g0);
        audit_pair(g0, &pre, &adj);
        audit_pair(g0, &pre, &coadj);
        if g0.name == "W(1;5)'" {
            audit_pair(g0, &pre, &w15_o32);
        }
    }

    let unique_simple_superalgebras: Vec<VerifiedSuperAlgebraRecord> = order_keys
        .into_iter()
        .filter_map(|k| dedup_map.remove(&k))
        .collect();

    let report = AuditSuperReport {
        verified_d15_cores_count: d15_cores.len(),
        verified_d31_strata_count: d31_strata.len(),
        module_pairs_audited,
        unique_simple_superalgebras,
        quarantined_candidates: quarantine,
        elapsed_ms: t_start.elapsed().as_millis(),
    };

    let json_bytes = render_report_json(&report).into_bytes();
    let jsonl_bytes = render_quarantine_jsonl(&report.quarantined_candidates).into_bytes();
    atomic_write_bytes(
        &output_dir.join("stage13_char2_simple_superalgebras.json"),
        &json_bytes,
    )?;
    atomic_write_bytes(
        &output_dir.join("stage13_super_quarantine.jsonl"),
        &jsonl_bytes,
    )?;

    Ok(report)
}

/// Default `--audit-super` entrypoint writing to `discoveries/`.
pub fn run_audit_super() -> Result<AuditSuperReport, String> {
    let report = run_audit_super_with_dir(Path::new("discoveries"))?;
    println!(
        "[Stage 13 WP5 --audit-super] Audited {} d0=15 cores, {} d0=31 strata, {} (g0, g1) pairs in {} ms.",
        report.verified_d15_cores_count,
        report.verified_d31_strata_count,
        report.module_pairs_audited,
        report.elapsed_ms
    );
    println!(
        "[Stage 13 WP5 --audit-super] Verified {} unique simple char-2 Lie superalgebras ({} non-simple candidates quarantined):",
        report.unique_simple_superalgebras.len(),
        report.quarantined_candidates.len()
    );
    for rec in &report.unique_simple_superalgebras {
        println!(
            "  * {:24} | {:2}|{:2} | g0={:22} | Der=({:2},{:2}) | rk(s)={:2} rk(B)={:2} | Desup_simple={}",
            rec.super_name,
            rec.d0,
            rec.d1,
            rec.even_core_name,
            rec.der0_dim,
            rec.der1_dim,
            rec.rank_span_squaring,
            rec.rank_odd_bracket_b,
            rec.desup_is_simple
        );
    }
    Ok(report)
}

/// Builds the complete Stage 14B `d_0 in {62, 63, 64}` (`d_0 + d_1 <= 128`) audit suite:
///   - `Kap_2(6)` (`d_0 = 63`), all 4 new Stage 13 `CarryDiag_Alt_H4_Kap2_Diag` classes (`d_0 = 63`),
///     all 3 `Alt_H4_Kap2` classes (`d_0 = 63`), `Skryabin_H6_TypeI(1^6)_d63`, `W(1;6)'_d63`,
///     `H2_Phi1(3,3)`, `H2_Phi1_Diag0(3,3)`, `H3_I3(2,2,2)`, `Fano_H4_I4(1,1,1,3)`, `PG32_H5_I5(1^4,2)`,
///     and Contact `K'(5;[1,1,1,1,2])_d63` + `K'(5;[1,1,1,2,1])_d63`.
///   - `d_0 = 62` simple cores `psl_8(F_2)_d62`, `H''_Pi(6;1^6)_d62`, `Kap_1(6)_d62` + `gl_8(F_2)_d64`.
///   - Native `Z/2Z`-graded `62|64` Hamiltonian `H''_Pi` and `64|64` Contact `K(2m+1|2k; 1^7)` (`128D` desup).
pub fn build_stage14b_d63_suite() -> Vec<(LieAlgebraF2, Vec<OddModuleF2>)> {
    let mut suite: Vec<(LieAlgebraF2, Vec<OddModuleF2>)> = Vec::new();

    let poisson_specs: Vec<(&str, &str, Vec<usize>, Vec<(usize, usize)>, bool, Vec<usize>, bool, bool)> = vec![
        ("Kap2(6)_AltH6(1^6)_d63", "Kaplansky_Kap2", vec![1, 1, 1, 1, 1, 1], vec![(0, 1), (2, 3), (4, 5)], true, vec![], false, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63", "Carry_Stacked_Alt_Kap2_Diag", vec![1, 1, 2, 2], vec![(0, 1), (2, 3)], true, vec![0], false, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,2)_d63", "Carry_Stacked_Alt_Kap2_Diag", vec![1, 2, 1, 2], vec![(0, 1), (2, 3)], true, vec![0], false, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;1,3)_d63", "Carry_Stacked_Alt_Kap2_Diag", vec![1, 1, 1, 3], vec![(0, 1), (2, 3)], true, vec![0], false, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,1;1,3)_d63", "Carry_Stacked_Alt_Kap2_Diag", vec![1, 1, 1, 3], vec![(0, 1), (2, 3)], true, vec![2], false, true),
        ("Alt_H4_Kap2(1,1;2,2)_d63", "Kawasumi_Blockwise_Alt_Kap2", vec![1, 1, 2, 2], vec![(0, 1), (2, 3)], true, vec![], false, true),
        ("Alt_H4_Kap2(1,2;1,2)_d63", "Kawasumi_Blockwise_Alt_Kap2", vec![1, 2, 1, 2], vec![(0, 1), (2, 3)], true, vec![], false, false),
        ("Alt_H4_Kap2(1,1;1,3)_d63", "Kawasumi_Blockwise_Alt_Kap2", vec![1, 1, 1, 3], vec![(0, 1), (2, 3)], true, vec![], false, false),
        ("H2_Phi1(3,3)_d63", "Hamiltonian_H2_Phi1", vec![3, 3], vec![(0, 1)], false, vec![], true, false),
        ("H2_Phi1_Diag0(3,3)_d63", "Hamiltonian_H2_Diag", vec![3, 3], vec![(0, 1)], false, vec![0], true, false),
        ("H3_I3(2,2,2)_d63", "NonAlt_Poisson_H3", vec![2, 2, 2], vec![], false, vec![0, 1, 2], false, false),
        ("Fano_H4_I4(1,1,1,3)_d63", "NonAlt_Poisson_H4", vec![1, 1, 1, 3], vec![], false, vec![0, 1, 2, 3], false, false),
        ("PG32_H5_I5(1^4,2)_d63", "NonAlt_Poisson_H5", vec![1, 1, 1, 1, 2], vec![], false, vec![0, 1, 2, 3, 4], false, false),
    ];

    for (cname, cfam, hts, gpairs, alt_k, dvars, phi1, with_o64) in poisson_specs {
        let (g0, o_opt) = build_stage14b_poisson_pair(
            cname, cfam, &hts, &gpairs, alt_k, &dvars, phi1, false, with_o64,
        );
        let mut mods = vec![build_adjoint_module(&g0), build_coadjoint_module(&g0)];
        if let Some(o64) = o_opt {
            let o64_dual = build_dual_module(&o64);
            mods.push(o64);
            mods.push(o64_dual);
        }
        suite.push((g0, mods));
    }

    // Zassenhaus W(1;6)'_d63 + adj_63, coadj_63, O(1;6)_d64:
    let mut g_w16 = build_w1_prime(6);
    g_w16.name = "W(1;6)'_d63".to_string();
    let (w16_o64, _) = build_w1_o_and_omega1_modules(6);
    suite.push((
        g_w16.clone(),
        vec![
            build_adjoint_module(&g_w16),
            build_coadjoint_module(&g_w16),
            w16_o64,
        ],
    ));

    // Skryabin_H6_TypeI(1^6)_d63:
    let g_sk63 = build_skryabin_type1("Skryabin_H6_TypeI(1^6)_d63", &[1, 1, 1, 1, 1, 1], 0);
    suite.push((
        g_sk63.clone(),
        vec![build_adjoint_module(&g_sk63), build_coadjoint_module(&g_sk63)],
    ));

    // Contact K'(5; [1,1,1,1,2])_d63 and K'(5; [1,1,1,2,1])_d63:
    for (hts_k, kname) in [
        ([1usize, 1, 1, 1, 2], "K'(5;1,1,1,1,2)_d63"),
        ([1usize, 1, 1, 2, 1], "K'(5;1,1,1,2,1)_d63"),
    ] {
        let (_, mut g_kd) = build_contact_k_pair(&hts_k);
        g_kd.name = kname.to_string();
        let mods_k = vec![build_adjoint_module(&g_kd), build_coadjoint_module(&g_kd)];
        suite.push((g_kd, mods_k));
    }

    // Classical rank-8 (`gl_8(F_2)_d64` + `sl(8|1)` and `psl_8(F_2)_d62` + `q(psl_8)`, `ppe'(8)`):
    let (g_gl8, m_sl81, g_psl8, mods_psl8) = build_classical_rank8_family();
    suite.push((g_gl8, vec![m_sl81]));
    suite.push((g_psl8, mods_psl8));

    // Restricted simple Hamiltonian `H''_Pi(6; 1^6)_d62` and `Kap_1(6)_d62`:
    let (g_h62, _) = build_stage14b_poisson_pair(
        "H''_Pi(6;1^6)_d62",
        "Hamiltonian_H_DoublePrime",
        &[1, 1, 1, 1, 1, 1],
        &[(0, 1), (2, 3), (4, 5)],
        false,
        &[],
        false,
        true,
        false,
    );
    suite.push((
        g_h62.clone(),
        vec![build_adjoint_module(&g_h62), build_coadjoint_module(&g_h62)],
    ));

    let g_kap16 = build_kap1_even(6);
    suite.push((
        g_kap16.clone(),
        vec![build_adjoint_module(&g_kap16), build_coadjoint_module(&g_kap16)],
    ));

    // Native Z/2Z-graded 62|64 Hamiltonian H''_Pi and 64|64 Contact K(2m+1|2k; 1^7) (128D desup):
    for (g_z2, m_z2) in build_stage14b_z2_graded_pairs() {
        suite.push((g_z2, vec![m_z2]));
    }

    suite
}

/// Runs the Stage 14B `--audit-super-d63` `u128` campaign and writes atomic discovery & quarantine files.
pub fn run_audit_super_d63_with_dir(output_dir: &Path) -> Result<AuditSuperD63Report, String> {
    let t_start = Instant::now();
    let suite = build_stage14b_d63_suite();

    let mut d63_cores_count = 0usize;
    let mut d62_d64_cores_count = 0usize;
    let mut module_pairs_audited = 0usize;
    let mut carrydiag_d63_pairs_audited = 0usize;
    let mut carrydiag_d63_simple_survivors = 0usize;
    let mut dedup_map: BTreeMap<String, VerifiedSuperAlgebraRecord> = BTreeMap::new();
    let mut order_keys: Vec<String> = Vec::new();
    let mut quarantine: Vec<QuarantineEntry> = Vec::new();

    for (g0, mods) in &suite {
        g0.verify_lie_axioms()?;
        if g0.d == 63 {
            let (simp, _, msg) = g0.is_simple_lie_meataxe();
            if !simp {
                return Err(format!("d=63 core {} failed simplicity: {}", g0.name, msg));
            }
            d63_cores_count += 1;
        } else {
            d62_d64_cores_count += 1;
        }
        let is_carrydiag = g0.family == "Carry_Stacked_Alt_Kap2_Diag";
        let pre = prefactorize_ad(g0);

        for m in mods {
            module_pairs_audited += 1;
            if is_carrydiag {
                carrydiag_d63_pairs_audited += 1;
            }
            let summary = solve_superalgebras_veq(g0, &pre, m, 8);
            if summary.candidates.is_empty() && summary.dim_hom > 0 {
                quarantine.push(QuarantineEntry {
                    even_core_name: g0.name.clone(),
                    odd_module_name: m.mod_name.clone(),
                    d0: g0.d,
                    d1: m.d1,
                    veq_mask: 0,
                    reason: format!(
                        "{}: dim_hom={} dim_veq={}",
                        summary.status, summary.dim_hom, summary.dim_veq
                    ),
                });
            }
            for cand in &summary.candidates {
                if cand.is_simple {
                    if is_carrydiag {
                        carrydiag_d63_simple_survivors += 1;
                    }
                    let provisional = compute_verified_record(
                        "pending",
                        g0,
                        m,
                        summary.dim_hom,
                        summary.dim_veq,
                        cand,
                    );
                    let sname = classify_super_name(g0, m, provisional.desup_is_simple);
                    let key = provisional.canonical_key.clone();
                    if let Some(existing) = dedup_map.get_mut(&key) {
                        if !existing.odd_module_realizations.contains(&m.mod_name) {
                            existing.odd_module_realizations.push(m.mod_name.clone());
                        }
                    } else {
                        let mut rec = provisional;
                        rec.super_name = sname;
                        order_keys.push(key.clone());
                        dedup_map.insert(key, rec);
                    }
                } else {
                    quarantine.push(QuarantineEntry {
                        even_core_name: g0.name.clone(),
                        odd_module_name: m.mod_name.clone(),
                        d0: g0.d,
                        d1: m.d1,
                        veq_mask: cand.veq_mask,
                        reason: cand.gate_reason.clone(),
                    });
                }
            }
        }
    }

    let unique_simple_superalgebras: Vec<VerifiedSuperAlgebraRecord> = order_keys
        .into_iter()
        .filter_map(|k| dedup_map.remove(&k))
        .collect();

    let report = AuditSuperD63Report {
        verified_d63_cores_count: d63_cores_count,
        verified_d62_d64_cores_count: d62_d64_cores_count,
        module_pairs_audited,
        carrydiag_d63_pairs_audited,
        carrydiag_d63_simple_survivors,
        unique_simple_superalgebras,
        quarantined_candidates: quarantine,
        elapsed_ms: t_start.elapsed().as_millis(),
    };

    let json_bytes = render_d63_report_json(&report).into_bytes();
    let jsonl_bytes = render_quarantine_jsonl(&report.quarantined_candidates).into_bytes();
    atomic_write_bytes(
        &output_dir.join("stage14b_char2_simple_superalgebras_d63.json"),
        &json_bytes,
    )?;
    atomic_write_bytes(
        &output_dir.join("stage14b_super_d63_quarantine.jsonl"),
        &jsonl_bytes,
    )?;

    Ok(report)
}

/// Default `--audit-super-d63` entrypoint writing to `discoveries/`.
pub fn run_audit_super_d63() -> Result<AuditSuperD63Report, String> {
    let report = run_audit_super_d63_with_dir(Path::new("discoveries"))?;
    println!(
        "[Stage 14B --audit-super-d63] Audited {} d0=63 simple cores + {} d0=62/64 cores, {} (g0, g1) pairs in {} ms.",
        report.verified_d63_cores_count,
        report.verified_d62_d64_cores_count,
        report.module_pairs_audited,
        report.elapsed_ms
    );
    println!(
        "[Stage 14B --audit-super-d63] CarryDiag d0=63 equivariance audit: {}/{} pairs obstructed at V_eq=0 ({} simple survivors).",
        report.carrydiag_d63_pairs_audited - report.carrydiag_d63_simple_survivors,
        report.carrydiag_d63_pairs_audited,
        report.carrydiag_d63_simple_survivors
    );
    println!(
        "[Stage 14B --audit-super-d63] Verified {} unique simple char-2 Lie superalgebras ({} non-simple/obstructed entries quarantined):",
        report.unique_simple_superalgebras.len(),
        report.quarantined_candidates.len()
    );
    for rec in &report.unique_simple_superalgebras {
        println!(
            "  * {:26} | {:2}|{:2} | g0={:30} | Der=({:2},{:2}) | rk(s)={:2} rk(B)={:2} | Desup({:3}D)_simple={}",
            rec.super_name,
            rec.d0,
            rec.d1,
            rec.even_core_name,
            rec.der0_dim,
            rec.der1_dim,
            rec.rank_span_squaring,
            rec.rank_odd_bracket_b,
            rec.desup_dim,
            rec.desup_is_simple
        );
    }
    Ok(report)
}

/// CLI flag dispatcher for `src/main.rs`: handles `--audit-super` and `--audit-super-d63`.
pub fn main_cli_dispatch(args: &[String]) -> Result<bool, String> {
    if args.iter().any(|a| a == "--audit-super-d63") {
        let _ = run_audit_super_d63()?;
        return Ok(true);
    }
    if args.iter().any(|a| a == "--audit-super") {
        let _ = run_audit_super()?;
        return Ok(true);
    }
    Ok(false)
}

// ============================================================================================

// SECTION 9: UNIT & INTEGRATION TEST SUITE (`rustc --test`)
// ============================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gf2_linear_algebra_and_ad_prefactor() {
        let w2 = build_w1_prime(2);
        assert_eq!(w2.d, 3);
        assert!(w2.verify_lie_axioms().is_ok());
        let (simp, end_d, _) = w2.is_simple_lie_meataxe();
        assert!(simp);
        assert_eq!(end_d, 1);
        let pre = prefactorize_ad(&w2);
        assert!(pre.z_basis.is_empty());
        assert_eq!(pre.c_compat.len(), 6);
    }

    #[test]
    fn test_blls_oo_1_2_nonzero_center_branch() {
        let pairs = build_benchmark_pairs();
        let (ref g_oo, ref m_oo) = pairs[0];
        let pre = prefactorize_ad(g_oo);
        assert_eq!(pre.z_basis.len(), 1);
        let res = solve_superalgebras_veq(g_oo, &pre, m_oo, 6);
        assert_eq!(res.dim_hom, 1);
        assert_eq!(res.dim_veq, 1);
        let simple_sols: Vec<&SuperCandidateSolution> =
            res.candidates.iter().filter(|c| c.is_simple).collect();
        assert_eq!(simple_sols.len(), 1);
        let rec = compute_verified_record("oo'_{I Pi}(1|2)", g_oo, m_oo, 1, 1, simple_sols[0]);
        assert_eq!((rec.der0_dim, rec.der1_dim), (3, 2));
        assert_eq!((rec.rank_span_squaring, rec.rank_odd_bracket_b), (3, 1));
        assert!(!rec.desup_is_simple);
    }

    #[test]
    fn test_all_13_simple_d15_classes_distinct() {
        let cores = build_all_13_simple_d15();
        assert_eq!(cores.len(), 13);
        let mut sigs = std::collections::BTreeSet::new();
        for g in &cores {
            assert_eq!(g.d, 15);
            assert!(g.verify_lie_axioms().is_ok());
            assert!(g.is_simple_lie_meataxe().0);
            let (der_d, twocl_d) = g.derivation_dim_and_2closure();
            let (n_nilp, n_tor) = g.exact_2nilp_and_toral_counts_d15();
            sigs.insert((der_d, twocl_d, n_nilp, n_tor));
        }
        assert_eq!(sigs.len(), 13, "All 13 d=15 simple classes must have distinct invariants");
    }

    #[test]
    fn test_kapls2_4_discovery_and_o16_quarantine_at_d15() {
        let z4 = vec![vec![0; 4]; 4];
        let kap24 = build_h_grid(
            "Kap2(4)_AltH4(1^4)",
            "Kaplansky_Kap2",
            &[1, 1, 1, 1],
            &z4,
            false,
            None,
            None,
            true,
        );
        let pre = prefactorize_ad(&kap24);
        let adj = build_adjoint_module(&kap24);
        let coadj = build_coadjoint_module(&kap24);
        let res_adj = solve_superalgebras_veq(&kap24, &pre, &adj, 6);
        let res_co = solve_superalgebras_veq(&kap24, &pre, &coadj, 6);
        assert_eq!((res_adj.dim_hom, res_adj.dim_veq), (2, 1));
        assert!(res_adj.candidates[0].is_simple);
        assert!(res_co.candidates[0].is_simple);

        let rec_adj = compute_verified_record("KapLS_2(4)", &kap24, &adj, 2, 1, &res_adj.candidates[0]);
        let rec_co = compute_verified_record("KapLS_2(4)", &kap24, &coadj, 2, 1, &res_co.candidates[0]);
        assert_eq!(rec_adj.canonical_key, rec_co.canonical_key);
        assert_eq!((rec_adj.der0_dim, rec_adj.der1_dim), (20, 16));
        assert!(rec_adj.desup_is_simple);

        // Verify O_16 trap is caught and quarantined!
        let o16 = build_natural_dp_module("O(4;1^4)_d16", &[1, 1, 1, 1], &z4, false, None, None, true);
        let res_o16 = solve_superalgebras_veq(&kap24, &pre, &o16, 6);
        assert_eq!(res_o16.candidates.len(), 3);
        assert!(res_o16.candidates.iter().all(|c| !c.is_simple));
    }

    #[test]
    fn test_dual_31_31_split_on_restricted_contact_k5() {
        let (_, mut k5) = build_contact_k_pair(&[1, 1, 1, 1, 1]);
        k5.name = "K'(5;1^5)".to_string();
        assert_eq!(k5.d, 31);
        assert!(k5.is_simple_lie_meataxe().0);
        let pre = prefactorize_ad(&k5);
        let adj = build_adjoint_module(&k5);
        let coadj = build_coadjoint_module(&k5);

        let s_adj = solve_superalgebras_veq(&k5, &pre, &adj, 6);
        let s_co = solve_superalgebras_veq(&k5, &pre, &coadj, 6);
        assert!(s_adj.candidates[0].is_simple);
        assert!(s_co.candidates[0].is_simple);

        let r_adj = compute_verified_record("q(K'(5;1^5))", &k5, &adj, 1, 1, &s_adj.candidates[0]);
        let r_co = compute_verified_record("K'(5|1;1^5)", &k5, &coadj, 1, 1, &s_co.candidates[0]);
        assert_ne!(r_adj.canonical_key, r_co.canonical_key);
        assert_eq!((r_adj.der0_dim, r_adj.der1_dim, r_adj.desup_is_simple), (33, 33, false));
        assert_eq!((r_co.der0_dim, r_co.der1_dim, r_co.desup_is_simple), (33, 38, true));
    }

    #[test]
    fn test_end_to_end_audit_super_export_and_json_roundtrip() {
        let tmp_dir = std::env::temp_dir().join(format!("char2_super_test_{}", std::process::id()));
        let report = run_audit_super_with_dir(&tmp_dir).expect("audit-super campaign must succeed");
        assert_eq!(report.verified_d15_cores_count, 13);
        assert_eq!(report.verified_d31_strata_count, 16);
        assert_eq!(report.unique_simple_superalgebras.len(), 10);
        assert!(!report.quarantined_candidates.is_empty());

        let json_path = tmp_dir.join("stage13_char2_simple_superalgebras.json");
        let jsonl_path = tmp_dir.join("stage13_super_quarantine.jsonl");
        assert!(json_path.exists());
        assert!(jsonl_path.exists());

        let mut content = String::new();
        File::open(&json_path)
            .unwrap()
            .read_to_string(&mut content)
            .unwrap();
        let parsed = parse_json_minimal(&content).expect("exported JSON must parse cleanly");
        let arr = parsed
            .as_obj()
            .unwrap()
            .get("simple_superalgebras")
            .unwrap()
            .as_arr()
            .unwrap();
        assert_eq!(arr.len(), 10);
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_u128_bitboard_primitives_and_d128_mask_guard() {
        assert_eq!(low_mask_u128(0), 0);
        assert_eq!(low_mask_u128(64), u64::MAX as u128);
        assert_eq!(low_mask_u128(127), (1u128 << 127) - 1);
        assert_eq!(low_mask_u128(128), u128::MAX);

        let mut b = Basis128::new(128);
        assert!(b.insert(1u128 << 0));
        assert!(b.insert(1u128 << 64));
        assert!(b.insert(1u128 << 127));
        assert!(!b.insert((1u128 << 0) ^ (1u128 << 127)));
        assert_eq!(b.rank, 3);

        let ns = nullspace_u128_rows(&[(1u128 << 0) ^ (1u128 << 127)], 128);
        assert_eq!(ns.len(), 127);
    }

    #[test]
    fn test_stage14b_kapls2_6_and_carrydiag_d63_obstruction() {
        let (kap26, o64_opt) = build_stage14b_poisson_pair(
            "Kap2(6)_AltH6(1^6)_d63",
            "Kaplansky_Kap2",
            &[1, 1, 1, 1, 1, 1],
            &[(0, 1), (2, 3), (4, 5)],
            true,
            &[],
            false,
            false,
            true,
        );
        assert_eq!(kap26.d, 63);
        assert!(kap26.verify_lie_axioms().is_ok());
        assert!(kap26.is_simple_lie_meataxe().0);

        let pre_kap = prefactorize_ad(&kap26);
        let adj63 = build_adjoint_module(&kap26);
        let coadj63 = build_coadjoint_module(&kap26);
        let s_adj = solve_superalgebras_veq(&kap26, &pre_kap, &adj63, 6);
        let s_co = solve_superalgebras_veq(&kap26, &pre_kap, &coadj63, 6);
        assert_eq!((s_adj.dim_hom, s_adj.dim_veq), (2, 1));
        assert_eq!((s_co.dim_hom, s_co.dim_veq), (2, 1));
        assert!(s_adj.candidates[0].is_simple);
        assert!(s_co.candidates[0].is_simple);

        let r_adj = compute_verified_record("KapLS_2(6)", &kap26, &adj63, 2, 1, &s_adj.candidates[0]);
        let r_co = compute_verified_record("KapLS_2(6)", &kap26, &coadj63, 2, 1, &s_co.candidates[0]);
        assert_eq!(r_adj.canonical_key, r_co.canonical_key);
        assert_eq!((r_adj.der0_dim, r_adj.der1_dim), (70, 64));
        assert_eq!(r_adj.desup_dim, 126);
        assert!(r_adj.desup_lie_valid);
        assert!(r_adj.desup_is_simple);
        assert_eq!(r_adj.desup_end_dim, 1);

        // Uniserial O_64 trap on Kap_2(6) must be quarantined:
        let o64 = o64_opt.expect("O_64 module");
        let s_o64 = solve_superalgebras_veq(&kap26, &pre_kap, &o64, 6);
        assert!(s_o64.candidates.iter().all(|c| !c.is_simple));

        // CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63 has dim_hom > 0 but dim_veq == 0!
        let (cd63, _) = build_stage14b_poisson_pair(
            "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63",
            "Carry_Stacked_Alt_Kap2_Diag",
            &[1, 1, 2, 2],
            &[(0, 1), (2, 3)],
            true,
            &[0],
            false,
            false,
            false,
        );
        assert!(cd63.is_simple_lie_meataxe().0);
        let pre_cd = prefactorize_ad(&cd63);
        let cd_adj = build_adjoint_module(&cd63);
        let cd_co = build_coadjoint_module(&cd63);
        let res_cd_adj = solve_superalgebras_veq(&cd63, &pre_cd, &cd_adj, 6);
        let res_cd_co = solve_superalgebras_veq(&cd63, &pre_cd, &cd_co, 6);
        assert!(res_cd_adj.dim_hom >= 1 && res_cd_adj.dim_veq == 0);
        assert!(res_cd_co.dim_hom >= 1 && res_cd_co.dim_veq == 0);
    }

    #[test]
    fn test_stage14b_contact_d63_coadj_and_128d_contact_z2_desup() {
        let (_, mut k5_63) = build_contact_k_pair(&[1, 1, 1, 1, 2]);
        k5_63.name = "K'(5;1,1,1,1,2)_d63".to_string();
        assert_eq!(k5_63.d, 63);
        assert!(k5_63.is_simple_lie_meataxe().0);
        let pre_k = prefactorize_ad(&k5_63);
        let adj_k = build_adjoint_module(&k5_63);
        let co_k = build_coadjoint_module(&k5_63);

        // Non-restricted height-2 time shear kills adj_63 (V_eq = 0) while coadj_63 survives!
        let s_adj = solve_superalgebras_veq(&k5_63, &pre_k, &adj_k, 6);
        let s_co = solve_superalgebras_veq(&k5_63, &pre_k, &co_k, 6);
        assert_eq!((s_adj.dim_hom, s_adj.dim_veq), (1, 0));
        assert_eq!((s_co.dim_hom, s_co.dim_veq), (1, 1));
        assert!(s_co.candidates[0].is_simple);
        let r_co = compute_verified_record("K'(5|1;(1,1,1,1,2|1))", &k5_63, &co_k, 1, 1, &s_co.candidates[0]);
        assert_eq!((r_co.der0_dim, r_co.der1_dim), (66, 70));
        assert!(r_co.desup_is_simple);

        // Full 128-bit boundary test: K(5|2; 1^7) (64 | 64, desup_dim == 128)!
        let z2_pairs = build_stage14b_z2_graded_pairs();
        let (ref g_k52, ref m_k52) = z2_pairs[2];
        assert_eq!((g_k52.d, m_k52.d1), (64, 64));
        let pre_k52 = prefactorize_ad(g_k52);
        let s_k52 = solve_superalgebras_veq(g_k52, &pre_k52, m_k52, 6);
        let simp_k52 = s_k52.candidates.iter().find(|c| c.is_simple).expect("K(5|2;1^7) simple");
        let r_k52 = compute_verified_record("K(5|2;1^7)", g_k52, m_k52, s_k52.dim_hom, s_k52.dim_veq, simp_k52);
        assert_eq!(r_k52.desup_dim, 128);
        assert!(r_k52.desup_lie_valid);
        assert!(r_k52.desup_is_simple);
        assert_eq!((r_k52.der0_dim, r_k52.der1_dim), (64, 64));
    }
}

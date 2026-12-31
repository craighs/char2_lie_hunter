//! Stage 15D: Forgetful `Z/2Z`-Desuperization 27-Invariant Census & Cross-Catalog
//! Isomorphism Engine (`src/desuperized_lie_census.rs`, wired to `--audit-desuperized-lie`).
//!
//! # Mathematical Scope & Red-Team Architecture
//!
//! Over any field of characteristic `p = 2`, the Koszul sign satisfies `(-1)^{|x||y|} == +1 (mod 2)`
//! identically, and every odd element `x in g_1` of a Lie superalgebra `g = g_0 (+) g_1` equipped
//! with quadratic squaring `x -> x^{[2]}` satisfies `[x, x] = 2 x^{[2]} = 0`. Consequently, the
//! forgetful `Z/2Z`-desuperization functor
//!
//!   `F(g_0 (+) g_1) = g^u`
//!
//! (retaining `[e_a, e_b]`, `[e_a, f_i] = [f_i, e_a] = e_a . f_i`, `[f_i, f_j] = B(f_i, f_j)` for
//! `i != j`, and `[u, u] = 0` for all basis vectors `u`) sends every characteristic-2 Lie
//! superalgebra to a genuine alternating `GF(2)`-Lie algebra of dimension `d = d_0 + d_1`.
//!
//! Crucially, simplicity is NOT preserved by `F` in general:
//! - Every queerification `q(L)^u ~= L (x) GF(2)[eps]/(eps^2)` is centerless and perfect
//!   (`Z(g^u) = 0`, `[g^u, g^u] = g^u`), yet non-simple because `L (x) eps = span{e_a + f_a}`
//!   is a `d_0`-dimensional abelian ideal detected via singular intertwiners in `End_g(g)` (`dim = 2`).
//! - By Theorem 4.1 of Bouarroudj, Lebedev, Leites & Shchepochkina (`https://arxiv.org/pdf/1407.1695`),
//!   every non-queer finite-dimensional simple Lie superalgebra in `char = 2` arises via
//!   "Method 2" (`Z/2Z`-grading + squaring) on an ordinary simple Lie algebra, and distinct
//!   `Z/2Z`-gradings on the same ordinary simple Lie algebra yield non-isomorphic simple Lie
//!   superalgebras whose forgetful desuperizations collapse back to one `GL(d, GF(2))` class.
//!
//! ## Low-RAM Streaming Design (`< 40 MB` Peak RSS, Zero Floats, Pure `std`)
//! 1. **Row-Streaming `CsrAdjoint512`**: Builds sparse CSR adjoint tables (`BitVec512 = [u64; 8]`)
//!    one row at a time via `CsrAdjoint512::from_row_fn`, never allocating a dense `510 x 510`
//!    `BitVec512` bracket table.
//! 2. **Exact Bitmask-Accelerated `binom(d, 3)` Jacobi Audit**: Evaluates all `binom(d, 3)` basis
//!    triples on every audited desuperization (`144,616,826` triples across all `38` Stage 13,
//!    14B, and 15A superalgebras, `0` errors), using exact `nz_mask` bitset skips when `[e_i, e_j] = 0`.
//! 3. **Exact 27-Invariant `CanonicalSignature512`**: Computes `(DerDim, TwoClosureDim, CentroidDim,
//!    KillRk, Minor2Rk, q2Rad0, E4Rk, Frob8, WP8, Series8)` identically to Stage 14A
//!    (`procedural_d511_invariants`).

#![allow(
    dead_code,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::type_complexity
)]

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::Path;
use std::time::Instant;

// ============================================================================
// SECTION 1: FIXED-WIDTH BITBOARDS (`BitVec256`, `BitVec512`) & ECHELON BASES
// ============================================================================

/// Fixed-width 256-bit vector over `GF(2)` (`[u64; 4]`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct BitVec256 {
    pub w: [u64; 4],
}

impl BitVec256 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { w: [0; 4] }
    }

    #[inline(always)]
    pub fn unit(bit: usize) -> Self {
        debug_assert!(bit < 256);
        let mut out = Self::zero();
        out.w[bit >> 6] = 1u64 << (bit & 63);
        out
    }

    #[inline(always)]
    pub fn low_mask(nbits: usize) -> Self {
        assert!(nbits <= 256);
        if nbits == 256 {
            return Self { w: [u64::MAX; 4] };
        }
        let mut out = Self::zero();
        let full = nbits >> 6;
        let rem = nbits & 63;
        for i in 0..full {
            out.w[i] = u64::MAX;
        }
        if rem > 0 {
            out.w[full] = (1u64 << rem) - 1;
        }
        out
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        (self.w[0] | self.w[1] | self.w[2] | self.w[3]) == 0
    }

    #[inline(always)]
    pub fn get(&self, bit: usize) -> bool {
        ((self.w[bit >> 6] >> (bit & 63)) & 1) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, bit: usize) {
        self.w[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn flip(&mut self, bit: usize) {
        self.w[bit >> 6] ^= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        self.w[0] ^= rhs.w[0];
        self.w[1] ^= rhs.w[1];
        self.w[2] ^= rhs.w[2];
        self.w[3] ^= rhs.w[3];
    }

    #[inline(always)]
    pub fn bitand_assign(&mut self, rhs: &Self) {
        self.w[0] &= rhs.w[0];
        self.w[1] &= rhs.w[1];
        self.w[2] &= rhs.w[2];
        self.w[3] &= rhs.w[3];
    }

    #[inline(always)]
    pub fn first_one(&self) -> Option<usize> {
        for i in 0..4 {
            if self.w[i] != 0 {
                return Some((i << 6) + (self.w[i].trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline(always)]
    pub fn popcount(&self) -> usize {
        (self.w[0].count_ones()
            + self.w[1].count_ones()
            + self.w[2].count_ones()
            + self.w[3].count_ones()) as usize
    }
}

/// Fixed-width 512-bit vector over `GF(2)` (`[u64; 8]`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct BitVec512 {
    pub w: [u64; 8],
}

impl BitVec512 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { w: [0; 8] }
    }

    #[inline(always)]
    pub fn unit(bit: usize) -> Self {
        debug_assert!(bit < 512);
        let mut out = Self::zero();
        out.w[bit >> 6] = 1u64 << (bit & 63);
        out
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        (self.w[0]
            | self.w[1]
            | self.w[2]
            | self.w[3]
            | self.w[4]
            | self.w[5]
            | self.w[6]
            | self.w[7])
            == 0
    }

    #[inline(always)]
    pub fn get(&self, bit: usize) -> bool {
        ((self.w[bit >> 6] >> (bit & 63)) & 1) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, bit: usize) {
        self.w[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn flip(&mut self, bit: usize) {
        self.w[bit >> 6] ^= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        for i in 0..8 {
            self.w[i] ^= rhs.w[i];
        }
    }

    #[inline(always)]
    pub fn bitor(&self, rhs: &Self) -> Self {
        let mut out = Self::zero();
        for i in 0..8 {
            out.w[i] = self.w[i] | rhs.w[i];
        }
        out
    }

    #[inline(always)]
    pub fn first_one(&self) -> Option<usize> {
        for i in 0..8 {
            if self.w[i] != 0 {
                return Some((i << 6) + (self.w[i].trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline(always)]
    pub fn popcount(&self) -> usize {
        let mut tot = 0u32;
        for i in 0..8 {
            tot += self.w[i].count_ones();
        }
        tot as usize
    }

    #[inline(always)]
    pub fn dot_parity(&self, rhs: &Self) -> bool {
        let mut acc = 0u64;
        for i in 0..8 {
            acc ^= self.w[i] & rhs.w[i];
        }
        (acc.count_ones() & 1) != 0
    }
}

/// Reduced row-echelon basis over `BitVec512` (`<= 512` rows, sorted by pivot column).
#[derive(Clone)]
pub struct BitBasis512 {
    pub piv_cols: Vec<usize>,
    pub piv_vecs: Vec<BitVec512>,
}

impl BitBasis512 {
    pub fn new() -> Self {
        Self {
            piv_cols: Vec::new(),
            piv_vecs: Vec::new(),
        }
    }

    #[inline(always)]
    pub fn rank(&self) -> usize {
        self.piv_cols.len()
    }

    #[inline(always)]
    pub fn reduce(&self, mut v: BitVec512) -> BitVec512 {
        for r in 0..self.piv_cols.len() {
            if v.get(self.piv_cols[r]) {
                v.xor_assign(&self.piv_vecs[r]);
            }
        }
        v
    }

    pub fn insert(&mut self, v: BitVec512) -> bool {
        let red = self.reduce(v);
        let col = match red.first_one() {
            Some(c) => c,
            None => return false,
        };
        let pos = self.piv_cols.partition_point(|&c| c < col);
        self.piv_cols.insert(pos, col);
        self.piv_vecs.insert(pos, red);
        for idx in 0..pos {
            if self.piv_vecs[idx].get(col) {
                let pv = self.piv_vecs[pos];
                self.piv_vecs[idx].xor_assign(&pv);
            }
        }
        true
    }
}

/// Dynamic variable-width `GF(2)` echelon table for homogeneous linear systems.
pub struct DynPivotTable {
    pub nvars: usize,
    pub nwords: usize,
    piv_row: Vec<Option<Vec<u64>>>,
    pub rank: usize,
}

impl DynPivotTable {
    pub fn new(nvars: usize) -> Self {
        let nwords = (nvars + 63) >> 6;
        let mut piv_row = Vec::with_capacity(nvars);
        piv_row.resize_with(nvars, || None);
        Self {
            nvars,
            nwords,
            piv_row,
            rank: 0,
        }
    }

    pub fn insert_slice(&mut self, src: &[u64]) -> bool {
        if self.nvars == 0 {
            return false;
        }
        let mut v = src[..self.nwords].to_vec();
        let rem = self.nvars & 63;
        if rem > 0 {
            v[self.nwords - 1] &= (1u64 << rem) - 1;
        }
        for w_idx in 0..self.nwords {
            while v[w_idx] != 0 {
                let bit = (w_idx << 6) + (v[w_idx].trailing_zeros() as usize);
                if bit >= self.nvars {
                    v[w_idx] = 0;
                    break;
                }
                if let Some(ref pv) = self.piv_row[bit] {
                    for k in w_idx..self.nwords {
                        v[k] ^= pv[k];
                    }
                } else {
                    self.piv_row[bit] = Some(v);
                    self.rank += 1;
                    return true;
                }
            }
        }
        false
    }

    pub fn nullspace_basis(&mut self) -> Vec<Vec<u64>> {
        if self.nvars == 0 {
            return Vec::new();
        }
        for c in (0..self.nvars).rev() {
            let pv_opt = self.piv_row[c].clone();
            if let Some(pv) = pv_opt {
                let w_start = c >> 6;
                for r in 0..c {
                    if let Some(ref mut rv) = self.piv_row[r] {
                        if ((rv[c >> 6] >> (c & 63)) & 1) != 0 {
                            for k in w_start..self.nwords {
                                rv[k] ^= pv[k];
                            }
                        }
                    }
                }
            }
        }
        let mut basis = Vec::with_capacity(self.nvars - self.rank);
        for f in 0..self.nvars {
            if self.piv_row[f].is_none() {
                let mut vec = vec![0u64; self.nwords];
                vec[f >> 6] |= 1u64 << (f & 63);
                for p in 0..f {
                    if let Some(ref pv) = self.piv_row[p] {
                        if ((pv[f >> 6] >> (f & 63)) & 1) != 0 {
                            vec[p >> 6] |= 1u64 << (p & 63);
                        }
                    }
                }
                basis.push(vec);
            }
        }
        basis
    }
}

// ============================================================================
// SECTION 2: STREAMING SPARSE CSR ADJOINT & EXACT 27-INVARIANT CERTIFICATION
// ============================================================================

/// Sparse CSR adjoint representation of a `d`-dimensional `GF(2)`-algebra (`d <= 512`).
pub struct CsrAdjoint512 {
    pub d: usize,
    pub row_ptr: Vec<u32>,
    pub col_idx: Vec<u16>,
    pub col_val: Vec<BitVec512>,
    pub nz_mask: Vec<BitVec512>,
    pub alt_errors: usize,
    pub sym_errors: usize,
    pub derived_dim: usize,
}

impl CsrAdjoint512 {
    /// Streams one row `x in 0..d` at a time via `fill_row(x, &mut row_buf[..d])`,
    /// avoiding any dense `d x d` `BitVec512` allocation.
    pub fn from_row_fn<F>(d: usize, mut fill_row: F) -> Self
    where
        F: FnMut(usize, &mut [BitVec512]),
    {
        assert!(d <= 512);
        let mut row_ptr = Vec::with_capacity(d + 1);
        let mut col_idx = Vec::new();
        let mut col_val = Vec::new();
        let mut nz_mask = vec![BitVec512::zero(); d];
        let mut row_buf = vec![BitVec512::zero(); d];
        let mut der_basis = BitBasis512::new();
        let mut alt_errors = 0usize;

        row_ptr.push(0);
        for x in 0..d {
            for v in row_buf.iter_mut() {
                *v = BitVec512::zero();
            }
            fill_row(x, &mut row_buf[..d]);
            if !row_buf[x].is_zero() {
                alt_errors += 1;
            }
            let mut mask_x = BitVec512::zero();
            for y in 0..d {
                let val = row_buf[y];
                if !val.is_zero() {
                    col_idx.push(y as u16);
                    col_val.push(val);
                    mask_x.set(y);
                    if x < y {
                        der_basis.insert(val);
                    }
                }
            }
            nz_mask[x] = mask_x;
            row_ptr.push(col_idx.len() as u32);
        }

        let csr_tmp = Self {
            d,
            row_ptr,
            col_idx,
            col_val,
            nz_mask,
            alt_errors,
            sym_errors: 0,
            derived_dim: der_basis.rank(),
        };

        let mut sym_errors = 0usize;
        for x in 0..d {
            let s = csr_tmp.row_ptr[x] as usize;
            let e = csr_tmp.row_ptr[x + 1] as usize;
            for idx in s..e {
                let y = csr_tmp.col_idx[idx] as usize;
                if x < y && csr_tmp.col_val[idx] != csr_tmp.bracket_ij(y, x) {
                    sym_errors += 1;
                } else if y < x && !csr_tmp.nz_mask[y].get(x) {
                    sym_errors += 1;
                }
            }
        }

        Self {
            sym_errors,
            ..csr_tmp
        }
    }

    #[inline(always)]
    pub fn unpack_row(&self, x: usize, out: &mut [BitVec512]) {
        for v in out[..self.d].iter_mut() {
            *v = BitVec512::zero();
        }
        let s = self.row_ptr[x] as usize;
        let e = self.row_ptr[x + 1] as usize;
        for idx in s..e {
            out[self.col_idx[idx] as usize] = self.col_val[idx];
        }
    }

    #[inline(always)]
    pub fn bracket_ij(&self, i: usize, j: usize) -> BitVec512 {
        if !self.nz_mask[i].get(j) {
            return BitVec512::zero();
        }
        let s = self.row_ptr[i] as usize;
        let e = self.row_ptr[i + 1] as usize;
        let tgt = j as u16;
        if let Ok(rel) = self.col_idx[s..e].binary_search(&tgt) {
            self.col_val[s + rel]
        } else {
            BitVec512::zero()
        }
    }

    #[inline(always)]
    pub fn ad_apply(&self, x: usize, v: &BitVec512) -> BitVec512 {
        let mut out = BitVec512::zero();
        let s = self.row_ptr[x] as usize;
        let e = self.row_ptr[x + 1] as usize;
        for idx in s..e {
            let y = self.col_idx[idx] as usize;
            if v.get(y) {
                out.xor_assign(&self.col_val[idx]);
            }
        }
        out
    }

    /// Exact `binom(d, 3)` Jacobi audit (`0 <= i < j < k < d`) with zero-approximation
    /// bitmask skip when `[e_i, e_j] == 0`.
    pub fn verify_jacobi_all_triples(&self) -> (u64, u64) {
        let d = self.d;
        if d < 3 {
            return (0, 0);
        }
        let mut checked = 0u64;
        let mut errors = 0u64;
        let mut row_i = vec![BitVec512::zero(); d];
        let mut row_j = vec![BitVec512::zero(); d];
        let w_end = (d + 63) >> 6;

        for i in 0..d {
            self.unpack_row(i, &mut row_i);
            let mask_i = self.nz_mask[i];
            for j in (i + 1)..d {
                let n_k = d - 1 - j;
                if n_k == 0 {
                    continue;
                }
                checked += n_k as u64;
                self.unpack_row(j, &mut row_j);
                let ij = row_i[j];
                if ij.is_zero() {
                    let active = mask_i.bitor(&self.nz_mask[j]);
                    let w_start = (j + 1) >> 6;
                    for w in w_start..w_end {
                        let mut mw = active.w[w];
                        if w == w_start {
                            mw &= !0u64 << ((j + 1) & 63);
                        }
                        while mw != 0 {
                            let tz = mw.trailing_zeros() as usize;
                            mw &= mw - 1;
                            let k = (w << 6) + tz;
                            if k >= d {
                                break;
                            }
                            let jk = row_j[k];
                            let ki = row_i[k];
                            let mut tot = if jk.is_zero() {
                                BitVec512::zero()
                            } else {
                                self.ad_apply(i, &jk)
                            };
                            if !ki.is_zero() {
                                let t3 = self.ad_apply(j, &ki);
                                tot.xor_assign(&t3);
                            }
                            if !tot.is_zero() {
                                errors += 1;
                            }
                        }
                    }
                } else {
                    for k in (j + 1)..d {
                        let mut tot = self.ad_apply(k, &ij);
                        let jk = row_j[k];
                        if !jk.is_zero() {
                            let t2 = self.ad_apply(i, &jk);
                            tot.xor_assign(&t2);
                        }
                        let ki = row_i[k];
                        if !ki.is_zero() {
                            let t3 = self.ad_apply(j, &ki);
                            tot.xor_assign(&t3);
                        }
                        if !tot.is_zero() {
                            errors += 1;
                        }
                    }
                }
            }
        }
        (checked, errors)
    }
}

/// Canonical 27-scalar `GL(d, GF(2))` isomorphism invariant signature (`d <= 512`),
/// matching Stage 14A (`procedural_d511_invariants`) bit-for-bit.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CanonicalSignature512 {
    pub dimension: usize,
    pub centroid_dim: usize,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub kill_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad0: bool,
    pub e4_rk: usize,
    pub frob8: [usize; 8],
    pub wp8: [usize; 8],
    pub series8: [usize; 8],
}

/// Complete Stage 15D certification record for an audited `GF(2)`-algebra (`d <= 512`).
#[derive(Clone, Debug)]
pub struct CertifiedAlgebra512 {
    pub name: String,
    pub family: String,
    pub origin_stage: String,
    pub source_url: String,
    pub d: usize,
    pub d0: usize,
    pub d1: usize,
    pub alt_errors: usize,
    pub sym_errors: usize,
    pub jacobi_triples_checked: u64,
    pub jacobi_error_count: u64,
    pub center_dim: usize,
    pub derived_dim: usize,
    pub min_ideal_dim: usize,
    pub end_dim: usize,
    pub is_simple: bool,
    pub diagnostic: String,
    pub sig: Option<CanonicalSignature512>,
    pub weisfeiler_core: [usize; 5],
}

struct QuotOpBasis {
    nwords: usize,
    piv_bits: Vec<usize>,
    vecs: Vec<Vec<u64>>,
}

impl QuotOpBasis {
    fn new(d: usize) -> Self {
        let nwords = (d * d + 63) >> 6;
        Self {
            nwords,
            piv_bits: Vec::new(),
            vecs: Vec::new(),
        }
    }

    #[inline(always)]
    fn rank(&self) -> usize {
        self.piv_bits.len()
    }

    fn reduce_or_insert(&mut self, op: &mut [u64], insert_new: bool) -> BitVec512 {
        let mut coords = BitVec512::zero();
        for r in 0..self.piv_bits.len() {
            let pb = self.piv_bits[r];
            if ((op[pb >> 6] >> (pb & 63)) & 1) != 0 {
                let pv = &self.vecs[r];
                for w in 0..self.nwords {
                    op[w] ^= pv[w];
                }
                coords.flip(r);
            }
        }
        if !insert_new {
            return coords;
        }
        let mut found_pb: Option<usize> = None;
        for w in 0..self.nwords {
            if op[w] != 0 {
                found_pb = Some((w << 6) + (op[w].trailing_zeros() as usize));
                break;
            }
        }
        if let Some(new_pb) = found_pb {
            let rk = self.piv_bits.len();
            assert!(rk < 512);
            self.piv_bits.push(new_pb);
            self.vecs.push(op[..self.nwords].to_vec());
            coords.set(rk);
        }
        coords
    }
}

fn kernel_from_quotient_coords(
    sub_vecs: &[BitVec512],
    op_coords: &[BitVec512],
    q_rank: usize,
) -> BitBasis512 {
    let mut out_b = BitBasis512::new();
    let s_dim = sub_vecs.len();
    if s_dim == 0 {
        return out_b;
    }
    let mut eq_b = BitBasis512::new();
    for c in 0..q_rank {
        let mut eq = BitVec512::zero();
        let mut any = false;
        for a in 0..s_dim {
            if op_coords[a].get(c) {
                eq.set(a);
                any = true;
            }
        }
        if any {
            eq_b.insert(eq);
        }
    }
    let mut is_piv = vec![false; s_dim];
    for &pc in &eq_b.piv_cols {
        if pc < s_dim {
            is_piv[pc] = true;
        }
    }
    for fc in 0..s_dim {
        if !is_piv[fc] {
            let mut vec = sub_vecs[fc];
            for r in 0..eq_b.rank() {
                if eq_b.piv_vecs[r].get(fc) {
                    vec.xor_assign(&sub_vecs[eq_b.piv_cols[r]]);
                }
            }
            out_b.insert(vec);
        }
    }
    out_b
}

fn transporter_csr(
    csr: &CsrAdjoint512,
    a_vecs: &[BitVec512],
    b_vecs: &[BitVec512],
    tgt: &BitBasis512,
) -> BitBasis512 {
    let mut out_b = BitBasis512::new();
    let na = a_vecs.len();
    if na == 0 {
        return out_b;
    }
    let d = csr.d;
    let nw = (d + 63) >> 6;
    let mut eq_b = BitBasis512::new();
    let mut col_b = vec![BitVec512::zero(); d];
    let mut rem_a = vec![BitVec512::zero(); na];

    for bv in b_vecs {
        if eq_b.rank() >= na {
            break;
        }
        for x in 0..d {
            let raw = csr.ad_apply(x, bv);
            col_b[x] = if raw.is_zero() {
                BitVec512::zero()
            } else {
                tgt.reduce(raw)
            };
        }
        let mut any = false;
        for a in 0..na {
            let mut red = BitVec512::zero();
            let av = &a_vecs[a];
            for w in 0..nw {
                let mut bits = av.w[w];
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    red.xor_assign(&col_b[(w << 6) + tz]);
                }
            }
            if !red.is_zero() {
                any = true;
            }
            rem_a[a] = red;
        }
        if any {
            for k in 0..d {
                let mut eq = BitVec512::zero();
                let mut nz = false;
                for a in 0..na {
                    if rem_a[a].get(k) {
                        eq.set(a);
                        nz = true;
                    }
                }
                if nz {
                    eq_b.insert(eq);
                }
            }
        }
    }

    let mut is_piv = vec![false; na];
    for &pc in &eq_b.piv_cols {
        if pc < na {
            is_piv[pc] = true;
        }
    }
    for fc in 0..na {
        if !is_piv[fc] {
            let mut vec = a_vecs[fc];
            for r in 0..eq_b.rank() {
                if eq_b.piv_vecs[r].get(fc) {
                    vec.xor_assign(&a_vecs[eq_b.piv_cols[r]]);
                }
            }
            out_b.insert(vec);
        }
    }
    out_b
}

fn comm_dim_csr(
    csr: &CsrAdjoint512,
    a_vecs: &[BitVec512],
    b_vecs: &[BitVec512],
    same_sub: bool,
) -> usize {
    let d = csr.d;
    let nw = (d + 63) >> 6;
    let mut cb = BitBasis512::new();
    let mut col_a = vec![BitVec512::zero(); d];
    let na = a_vecs.len();
    let nb = b_vecs.len();

    for a in 0..na {
        if cb.rank() >= d {
            break;
        }
        let sb = if same_sub { a + 1 } else { 0 };
        if sb >= nb {
            continue;
        }
        for y in 0..d {
            col_a[y] = csr.ad_apply(y, &a_vecs[a]);
        }
        for b in sb..nb {
            if cb.rank() >= d {
                break;
            }
            let mut prod = BitVec512::zero();
            let bv = &b_vecs[b];
            for w in 0..nw {
                let mut bits = bv.w[w];
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    prod.xor_assign(&col_a[(w << 6) + tz]);
                }
            }
            if !prod.is_zero() {
                cb.insert(prod);
            }
        }
    }
    cb.rank()
}

/// Certifies simplicity / quarantine diagnostics and computes the full 27-invariant
/// `CanonicalSignature512` directly from a sparse `CsrAdjoint512`.
pub fn certify_csr_512(
    name: &str,
    family: &str,
    origin_stage: &str,
    source_url: &str,
    d0: usize,
    d1: usize,
    csr: &CsrAdjoint512,
    run_full_jacobi: bool,
) -> CertifiedAlgebra512 {
    let d = csr.d;
    let nw_d = (d + 63) >> 6;
    let (jacobi_triples_checked, jacobi_error_count) = if run_full_jacobi {
        csr.verify_jacobi_all_triples()
    } else {
        (0, 0)
    };

    // 1. Pivot functional extractor for `V_0 = ad(g)` and exact `center_dim = d - rk(ad)`
    let mut piv_j = vec![0usize; d];
    let mut piv_m = vec![0usize; d];
    let mut col_to_slot: Vec<Option<usize>> = vec![None; d];
    let mut ad_piv_row = vec![BitVec512::zero(); d];
    let mut ad_inv_comb = vec![BitVec512::zero(); d];
    let mut r_ad = 0usize;
    let mut cols_b = vec![BitVec512::zero(); d];

    for j in 0..d {
        if r_ad == d {
            break;
        }
        cols_b.fill(BitVec512::zero());
        if csr.sym_errors == 0 {
            let s = csr.row_ptr[j] as usize;
            let e = csr.row_ptr[j + 1] as usize;
            for idx in s..e {
                cols_b[csr.col_idx[idx] as usize] = csr.col_val[idx];
            }
        } else {
            for y in 0..d {
                cols_b[y] = csr.bracket_ij(y, j);
            }
        }
        for m in 0..d {
            if r_ad == d {
                break;
            }
            let mut row = BitVec512::zero();
            let mut any = false;
            for b in 0..d {
                if cols_b[b].get(m) {
                    row.set(b);
                    any = true;
                }
            }
            if !any {
                continue;
            }
            let mut comb = BitVec512::zero();
            let mut tmp = row;
            while let Some(bc) = tmp.first_one() {
                if let Some(sl) = col_to_slot[bc] {
                    tmp.xor_assign(&ad_piv_row[sl]);
                    comb.xor_assign(&ad_inv_comb[sl]);
                } else {
                    piv_j[r_ad] = j;
                    piv_m[r_ad] = m;
                    ad_piv_row[r_ad] = tmp;
                    comb.flip(r_ad);
                    ad_inv_comb[r_ad] = comb;
                    col_to_slot[bc] = Some(r_ad);
                    r_ad += 1;
                    break;
                }
            }
        }
    }
    drop(cols_b);

    for bc in (0..d).rev() {
        if let Some(sl) = col_to_slot[bc] {
            let pv_r = ad_piv_row[sl];
            let pv_c = ad_inv_comb[sl];
            for b2 in 0..bc {
                if let Some(sl2) = col_to_slot[b2] {
                    if ad_piv_row[sl2].get(bc) {
                        ad_piv_row[sl2].xor_assign(&pv_r);
                        ad_inv_comb[sl2].xor_assign(&pv_c);
                    }
                }
            }
        }
    }
    drop(ad_piv_row);

    let center_dim = d - r_ad;
    if center_dim != 0 || csr.derived_dim != d {
        let min_ideal_dim = if center_dim > 0 { 1 } else { csr.derived_dim };
        return CertifiedAlgebra512 {
            name: name.to_string(),
            family: family.to_string(),
            origin_stage: origin_stage.to_string(),
            source_url: source_url.to_string(),
            d,
            d0,
            d1,
            alt_errors: csr.alt_errors,
            sym_errors: csr.sym_errors,
            jacobi_triples_checked,
            jacobi_error_count,
            center_dim,
            derived_dim: csr.derived_dim,
            min_ideal_dim,
            end_dim: 0,
            is_simple: false,
            diagnostic: format!(
                "NON_SIMPLE(Z={}, [g,g]={}/{})",
                center_dim, csr.derived_dim, d
            ),
            sig: None,
            weisfeiler_core: [0; 5],
        };
    }

    // 2. Minimal Lie Generating Set `gens` (with backward pruning so `ngens` stays minimal)
    let mut seed_order = Vec::with_capacity(d);
    let mut seen = vec![false; d];
    for b in 0..10usize {
        let p2 = 1usize << b;
        for cd in [p2.wrapping_sub(1), p2, p2 + 1] {
            if cd < d && !seen[cd] {
                seen[cd] = true;
                seed_order.push(cd);
            }
        }
    }
    for cd in 0..d {
        if !seen[cd] {
            seed_order.push(cd);
        }
    }

    let mut gens = Vec::new();
    {
        let mut piv: Vec<Option<BitVec512>> = vec![None; d];
        let mut forest = Vec::with_capacity(d);
        let mut rk = 0usize;
        for &cand in &seed_order {
            if rk == d {
                break;
            }
            let mut chk = BitVec512::unit(cand);
            let mut indep = false;
            while let Some(col) = chk.first_one() {
                if let Some(ref pv) = piv[col] {
                    chk.xor_assign(pv);
                } else {
                    piv[col] = Some(chk);
                    indep = true;
                    break;
                }
            }
            if !indep {
                continue;
            }
            gens.push(cand);
            let cur_start = forest.len();
            forest.push(BitVec512::unit(cand));
            rk += 1;
            for pi in 0..cur_start {
                if rk == d {
                    break;
                }
                let mut v = csr.ad_apply(cand, &forest[pi]);
                while let Some(col) = v.first_one() {
                    if let Some(ref pv) = piv[col] {
                        v.xor_assign(pv);
                    } else {
                        piv[col] = Some(v);
                        forest.push(v);
                        rk += 1;
                        break;
                    }
                }
            }
            let mut qh = cur_start;
            while qh < forest.len() && rk < d {
                let u = forest[qh];
                qh += 1;
                for &gx in &gens {
                    if rk == d {
                        break;
                    }
                    let mut v = csr.ad_apply(gx, &u);
                    while let Some(col) = v.first_one() {
                        if let Some(ref pv) = piv[col] {
                            v.xor_assign(pv);
                        } else {
                            piv[col] = Some(v);
                            forest.push(v);
                            rk += 1;
                            break;
                        }
                    }
                }
            }
        }

        let mut idx = gens.len();
        while idx > 0 && gens.len() > 2 {
            idx -= 1;
            let trial: Vec<usize> = gens
                .iter()
                .enumerate()
                .filter_map(|(k, &v)| if k != idx { Some(v) } else { None })
                .collect();
            piv.fill(None);
            forest.clear();
            let mut rkt = 0usize;
            for &g0 in &trial {
                let mut v = BitVec512::unit(g0);
                while let Some(col) = v.first_one() {
                    if let Some(ref pv) = piv[col] {
                        v.xor_assign(pv);
                    } else {
                        piv[col] = Some(v);
                        forest.push(v);
                        rkt += 1;
                        break;
                    }
                }
            }
            let mut qh = 0usize;
            while qh < forest.len() && rkt < d {
                let u = forest[qh];
                qh += 1;
                for &gx in &trial {
                    if rkt == d {
                        break;
                    }
                    let mut v = csr.ad_apply(gx, &u);
                    while let Some(col) = v.first_one() {
                        if let Some(ref pv) = piv[col] {
                            v.xor_assign(pv);
                        } else {
                            piv[col] = Some(v);
                            forest.push(v);
                            rkt += 1;
                            break;
                        }
                    }
                }
            }
            if rkt == d {
                gens = trial;
            }
        }
    }

    // 3. Basis-ideal sweep (`min_ideal_dim`)
    let mut min_ideal_dim = d;
    {
        let mut piv: Vec<Option<BitVec512>> = vec![None; d];
        let mut q = Vec::with_capacity(d);
        for step_i in 0..d {
            let i = if step_i == 0 { d - 1 } else { step_i - 1 };
            piv.fill(None);
            q.clear();
            let seed = BitVec512::unit(i);
            piv[i] = Some(seed);
            q.push(seed);
            let mut rk = 1usize;
            let mut qh = 0usize;
            while qh < q.len() && rk < d {
                let u = q[qh];
                qh += 1;
                for &gx in &gens {
                    if rk == d {
                        break;
                    }
                    let mut v = csr.ad_apply(gx, &u);
                    while let Some(col) = v.first_one() {
                        if let Some(ref pv) = piv[col] {
                            v.xor_assign(pv);
                        } else {
                            piv[col] = Some(v);
                            q.push(v);
                            rk += 1;
                            break;
                        }
                    }
                }
            }
            if rk < min_ideal_dim {
                min_ideal_dim = rk;
                break;
            }
        }
    }

    if min_ideal_dim < d {
        return CertifiedAlgebra512 {
            name: name.to_string(),
            family: family.to_string(),
            origin_stage: origin_stage.to_string(),
            source_url: source_url.to_string(),
            d,
            d0,
            d1,
            alt_errors: csr.alt_errors,
            sym_errors: csr.sym_errors,
            jacobi_triples_checked,
            jacobi_error_count,
            center_dim,
            derived_dim: csr.derived_dim,
            min_ideal_dim,
            end_dim: 0,
            is_simple: false,
            diagnostic: format!("PROPER_BASIS_IDEAL(dim={}/{})", min_ideal_dim, d),
            sig: None,
            weisfeiler_core: [0; 5],
        };
    }

    // 4. Spanning-Tree `End_g(g) == Centroid(g)` & Singular Intertwiner Ideal Trap
    let centroid_dim: usize;
    {
        let mut span_b = BitBasis512::new();
        let mut cu_vecs = Vec::with_capacity(d);
        let mut c_par = vec![0usize; d];
        let mut c_op = vec![0usize; d];
        cu_vecs.push(BitVec512::unit(0));
        span_b.insert(cu_vecs[0]);
        let mut qh = 0usize;
        while qh < cu_vecs.len() && cu_vecs.len() < d {
            let cur = cu_vecs[qh];
            for &gx in &gens {
                if cu_vecs.len() == d {
                    break;
                }
                let img = csr.ad_apply(gx, &cur);
                if span_b.insert(img) {
                    let idx = cu_vecs.len();
                    cu_vecs.push(img);
                    c_par[idx] = qh;
                    c_op[idx] = gx;
                }
            }
            qh += 1;
        }
        assert_eq!(cu_vecs.len(), d);

        let mut cu_mat = cu_vecs.clone();
        let mut cu_inv: Vec<BitVec512> = (0..d).map(BitVec512::unit).collect();
        let mut p_row_for_col: Vec<Option<usize>> = vec![None; d];
        for r in 0..d {
            let mut v = cu_mat[r];
            let mut inv_v = cu_inv[r];
            while let Some(c) = v.first_one() {
                if let Some(pr) = p_row_for_col[c] {
                    v.xor_assign(&cu_mat[pr]);
                    inv_v.xor_assign(&cu_inv[pr]);
                } else {
                    p_row_for_col[c] = Some(r);
                    cu_mat[r] = v;
                    cu_inv[r] = inv_v;
                    break;
                }
            }
        }
        for c in (0..d).rev() {
            if let Some(pr) = p_row_for_col[c] {
                let pv = cu_mat[pr];
                let pinv = cu_inv[pr];
                for r in 0..d {
                    if r != pr && cu_mat[r].get(c) {
                        cu_mat[r].xor_assign(&pv);
                        cu_inv[r].xor_assign(&pinv);
                    }
                }
            }
        }
        let mut e_in_cu = vec![BitVec512::zero(); d];
        for j in 0..d {
            e_in_cu[j] = cu_inv[p_row_for_col[j].unwrap()];
        }

        let mut val_cu = vec![vec![BitVec512::zero(); d]; d];
        for m in 0..d {
            val_cu[0][m] = BitVec512::unit(m);
        }
        for k in 1..d {
            let p = c_par[k];
            let x = c_op[k];
            let s = csr.row_ptr[x] as usize;
            let e = csr.row_ptr[x + 1] as usize;
            for idx in s..e {
                let q = csr.col_idx[idx] as usize;
                let src = val_cu[p][q];
                if src.is_zero() {
                    continue;
                }
                let br_xq = csr.col_val[idx];
                for w in 0..nw_d {
                    let mut mw = br_xq.w[w];
                    while mw != 0 {
                        let tz = mw.trailing_zeros() as usize;
                        mw &= mw - 1;
                        val_cu[k][(w << 6) + tz].xor_assign(&src);
                    }
                }
            }
        }

        let mut val_e = vec![vec![BitVec512::zero(); d]; d];
        for j in 0..d {
            let comb = e_in_cu[j];
            for w in 0..nw_d {
                let mut mw = comb.w[w];
                while mw != 0 {
                    let tz = mw.trailing_zeros() as usize;
                    mw &= mw - 1;
                    let k = (w << 6) + tz;
                    for m in 0..d {
                        let term = val_cu[k][m];
                        val_e[j][m].xor_assign(&term);
                    }
                }
            }
        }
        drop(val_cu);

        let mut end_piv = BitBasis512::new();
        for &gx in &gens {
            if end_piv.rank() + 1 >= d {
                break;
            }
            for j in 0..d {
                let xj = csr.bracket_ij(gx, j);
                let mut lhs = vec![BitVec512::zero(); d];
                for w in 0..nw_d {
                    let mut mw = xj.w[w];
                    while mw != 0 {
                        let tz = mw.trailing_zeros() as usize;
                        mw &= mw - 1;
                        let q = (w << 6) + tz;
                        for m in 0..d {
                            lhs[m].xor_assign(&val_e[q][m]);
                        }
                    }
                }
                let mut rhs = vec![BitVec512::zero(); d];
                let s = csr.row_ptr[gx] as usize;
                let e = csr.row_ptr[gx + 1] as usize;
                for idx in s..e {
                    let q = csr.col_idx[idx] as usize;
                    let src = val_e[j][q];
                    if src.is_zero() {
                        continue;
                    }
                    let br_xq = csr.col_val[idx];
                    for w in 0..nw_d {
                        let mut mw = br_xq.w[w];
                        while mw != 0 {
                            let tz = mw.trailing_zeros() as usize;
                            mw &= mw - 1;
                            rhs[(w << 6) + tz].xor_assign(&src);
                        }
                    }
                }
                for m in 0..d {
                    let mut diff = lhs[m];
                    diff.xor_assign(&rhs[m]);
                    if !diff.is_zero() {
                        end_piv.insert(diff);
                    }
                }
            }
        }

        centroid_dim = d - end_piv.rank();
        if centroid_dim > 1 {
            let mut dp = DynPivotTable::new(d);
            for pv in &end_piv.piv_vecs {
                dp.insert_slice(&pv.w[..nw_d]);
            }
            let seeds = dp.nullspace_basis();
            let mut cent_ops_cols = Vec::with_capacity(seeds.len());
            for sv in seeds {
                let mut seed_bv = BitVec512::zero();
                for w in 0..nw_d {
                    seed_bv.w[w] = sv[w];
                }
                let mut cols = vec![BitVec512::zero(); d];
                for j in 0..d {
                    let mut col_j = BitVec512::zero();
                    for m in 0..d {
                        if val_e[j][m].dot_parity(&seed_bv) {
                            col_j.set(m);
                        }
                    }
                    cols[j] = col_j;
                }
                cent_ops_cols.push(cols);
            }

            let scan_bits = centroid_dim.min(8);
            let mut sing_rk = d;
            for mask in 1usize..(1usize << scan_bits) {
                let mut img_b = BitBasis512::new();
                for j in 0..d {
                    let mut col = BitVec512::zero();
                    for b in 0..scan_bits {
                        if ((mask >> b) & 1) != 0 {
                            col.xor_assign(&cent_ops_cols[b][j]);
                        }
                    }
                    if !col.is_zero() {
                        img_b.insert(col);
                    }
                }
                let rk_op = img_b.rank();
                if rk_op > 0 && rk_op < d {
                    if rk_op < sing_rk {
                        sing_rk = rk_op;
                    }
                    let ker_dim = d - rk_op;
                    if ker_dim < sing_rk {
                        sing_rk = ker_dim;
                    }
                    return CertifiedAlgebra512 {
                        name: name.to_string(),
                        family: family.to_string(),
                        origin_stage: origin_stage.to_string(),
                        source_url: source_url.to_string(),
                        d,
                        d0,
                        d1,
                        alt_errors: csr.alt_errors,
                        sym_errors: csr.sym_errors,
                        jacobi_triples_checked,
                        jacobi_error_count,
                        center_dim,
                        derived_dim: csr.derived_dim,
                        min_ideal_dim: sing_rk,
                        end_dim: centroid_dim,
                        is_simple: false,
                        diagnostic: format!(
                            "SINGULAR_INTERTWINER(End={}, proper_ideal_dim={}/{})",
                            centroid_dim, sing_rk, d
                        ),
                        sig: None,
                        weisfeiler_core: [0; 5],
                    };
                }
            }
        }
    }

    // 5. Spanning-Forest Right-Normed `Der(g)` Solver (`DerDim`)
    let der_dim: usize;
    {
        let ngens = gens.len();
        let mut gsub = BitBasis512::new();
        let mut forest_u = Vec::with_capacity(d);
        let mut forest_is_gen = vec![false; d];
        let mut forest_op = vec![0usize; d];
        let mut forest_par = vec![0usize; d];

        for slot in 0..ngens {
            let v = BitVec512::unit(gens[slot]);
            gsub.insert(v);
            let idx = forest_u.len();
            forest_u.push(v);
            forest_is_gen[idx] = true;
            forest_op[idx] = slot;
        }
        let mut qh = 0usize;
        while qh < forest_u.len() && gsub.rank() < d {
            let u = forest_u[qh];
            for slot in 0..ngens {
                if gsub.rank() == d {
                    break;
                }
                let pr = csr.ad_apply(gens[slot], &u);
                if !pr.is_zero() && gsub.insert(pr) {
                    let idx = forest_u.len();
                    forest_u.push(pr);
                    forest_is_gen[idx] = false;
                    forest_op[idx] = slot;
                    forest_par[idx] = qh;
                }
            }
            qh += 1;
        }
        assert_eq!(forest_u.len(), d);

        let mut u_mat = forest_u.clone();
        let mut u_inv: Vec<BitVec512> = (0..d).map(BitVec512::unit).collect();
        for col in 0..d {
            let mut piv = col;
            while piv < d && !u_mat[piv].get(col) {
                piv += 1;
            }
            if piv != col {
                u_mat.swap(col, piv);
                u_inv.swap(col, piv);
            }
            let pu = u_mat[col];
            let pinv = u_inv[col];
            for r in 0..d {
                if r != col && u_mat[r].get(col) {
                    u_mat[r].xor_assign(&pu);
                    u_inv[r].xor_assign(&pinv);
                }
            }
        }
        drop(u_mat);

        let nvars = ngens * d;
        let nwords = (nvars + 63) >> 6;
        let stride_r = d * nwords;
        let mut form_u = vec![0u64; d * stride_r];

        for r in 0..d {
            if forest_is_gen[r] {
                let s = forest_op[r];
                let base_r = r * stride_r;
                for m in 0..d {
                    let v = s * d + m;
                    form_u[base_r + m * nwords + (v >> 6)] |= 1u64 << (v & 63);
                }
            } else {
                let op = forest_op[r];
                let g_idx = gens[op];
                let par = forest_par[r];
                let upar = forest_u[par];
                let (head, tail) = form_u.split_at_mut(r * stride_r);
                let fpar = &head[(par * stride_r)..((par + 1) * stride_r)];
                let fr = &mut tail[..stride_r];

                for b in 0..d {
                    let br_bu = csr.ad_apply(b, &upar);
                    if br_bu.is_zero() {
                        continue;
                    }
                    let v = op * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for w in 0..nw_d {
                        let mut bits = br_bu.w[w];
                        while bits != 0 {
                            let tz = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            fr[((w << 6) + tz) * nwords + vw] ^= vbit;
                        }
                    }
                }
                let s = csr.row_ptr[g_idx] as usize;
                let e = csr.row_ptr[g_idx + 1] as usize;
                for idx in s..e {
                    let p = csr.col_idx[idx] as usize;
                    let br_gp = csr.col_val[idx];
                    let fp = &fpar[(p * nwords)..((p + 1) * nwords)];
                    for w in 0..nw_d {
                        let mut bits = br_gp.w[w];
                        while bits != 0 {
                            let tz = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let dst = &mut fr[(((w << 6) + tz) * nwords)..(((w << 6) + tz + 1) * nwords)];
                            for ww in 0..nwords {
                                dst[ww] ^= fp[ww];
                            }
                        }
                    }
                }
            }
        }

        let mut piv_row: Vec<Option<usize>> = vec![None; nvars];
        let mut basis: Vec<Vec<u64>> = Vec::new();
        let mut rhs_m = vec![0u64; stride_r];

        for gi in 0..ngens {
            let g_idx = gens[gi];
            for r in 0..d {
                let ur = forest_u[r];
                let fr = &form_u[(r * stride_r)..((r + 1) * stride_r)];
                rhs_m.fill(0);

                for b in 0..d {
                    let br_bu = csr.ad_apply(b, &ur);
                    if br_bu.is_zero() {
                        continue;
                    }
                    let v = gi * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for w in 0..nw_d {
                        let mut bits = br_bu.w[w];
                        while bits != 0 {
                            let tz = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            rhs_m[((w << 6) + tz) * nwords + vw] ^= vbit;
                        }
                    }
                }
                let s = csr.row_ptr[g_idx] as usize;
                let e = csr.row_ptr[g_idx + 1] as usize;
                for idx in s..e {
                    let p = csr.col_idx[idx] as usize;
                    let br_gp = csr.col_val[idx];
                    let fp = &fr[(p * nwords)..((p + 1) * nwords)];
                    for w in 0..nw_d {
                        let mut bits = br_gp.w[w];
                        while bits != 0 {
                            let tz = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let dst = &mut rhs_m[(((w << 6) + tz) * nwords)..(((w << 6) + tz + 1) * nwords)];
                            for ww in 0..nwords {
                                dst[ww] ^= fp[ww];
                            }
                        }
                    }
                }
                let w_br = csr.ad_apply(g_idx, &ur);
                if !w_br.is_zero() {
                    let mut c_for = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = w_br.w[w];
                        while bits != 0 {
                            let tz = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            c_for.xor_assign(&u_inv[(w << 6) + tz]);
                        }
                    }
                    for w in 0..nw_d {
                        let mut bits = c_for.w[w];
                        while bits != 0 {
                            let tz = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let t = (w << 6) + tz;
                            let ft = &form_u[(t * stride_r)..((t + 1) * stride_r)];
                            for ww in 0..stride_r {
                                rhs_m[ww] ^= ft[ww];
                            }
                        }
                    }
                }
                for m in 0..d {
                    let eq = &mut rhs_m[(m * nwords)..((m + 1) * nwords)];
                    let mut first_col: Option<usize> = None;
                    for w in 0..nwords {
                        while eq[w] != 0 {
                            let b = eq[w].trailing_zeros() as usize;
                            let col = (w << 6) + b;
                            if let Some(pr) = piv_row[col] {
                                let prow = &basis[pr];
                                for ww in w..nwords {
                                    eq[ww] ^= prow[ww];
                                }
                            } else {
                                first_col = Some(col);
                                break;
                            }
                        }
                        if first_col.is_some() {
                            break;
                        }
                    }
                    if let Some(fc) = first_col {
                        piv_row[fc] = Some(basis.len());
                        basis.push(eq.to_vec());
                    }
                }
            }
        }
        der_dim = nvars - basis.len();
    }

    // 6. Operator squaring + `\pi_\perp` quotient 2-closure + `E4Rk`
    let mut q1 = QuotOpBasis::new(d);
    let mut q2 = QuotOpBasis::new(d);
    let mut q3 = QuotOpBasis::new(d);
    let mut step_spans: Vec<QuotOpBasis> = Vec::new();
    let nw_op = q1.nwords;
    let mut phi1_coords = vec![BitVec512::zero(); d];
    let mut phi2_coords = vec![BitVec512::zero(); d];
    let mut phi3_coords = vec![BitVec512::zero(); d];
    let mut r2_uv = vec![BitVec512::zero(); d * d];

    {
        let mut cur_ic = vec![BitVec512::zero(); d];
        let mut next_ic = vec![BitVec512::zero(); d];
        let mut op_buf = vec![0u64; nw_op];
        let mut op_tmp = vec![0u64; nw_op];

        for i in 0..d {
            let rs = csr.row_ptr[i] as usize;
            let re = csr.row_ptr[i + 1] as usize;
            if rs == re {
                continue;
            }
            cur_ic.fill(BitVec512::zero());
            for idx in rs..re {
                cur_ic[csr.col_idx[idx] as usize] = csr.col_val[idx];
            }

            for step in 1..=16usize {
                let mut any_sq = false;
                for j in 0..d {
                    let cj = cur_ic[j];
                    if cj.is_zero() {
                        next_ic[j] = BitVec512::zero();
                        continue;
                    }
                    let mut acc = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = cj.w[w];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            acc.xor_assign(&cur_ic[(w << 6) + b]);
                        }
                    }
                    if !acc.is_zero() {
                        any_sq = true;
                    }
                    next_ic[j] = acc;
                }
                cur_ic.copy_from_slice(&next_ic);
                if !any_sq {
                    break;
                }

                if step == 1 {
                    for col in 0..d {
                        for w in 0..nw_d {
                            let mut bits = cur_ic[col].w[w];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                let row = (w << 6) + b;
                                r2_uv[row * d + col].set(i);
                            }
                        }
                    }
                }

                let mut p_bits = BitVec512::zero();
                let mut any_p = false;
                for s in 0..r_ad {
                    if cur_ic[piv_j[s]].get(piv_m[s]) {
                        p_bits.set(s);
                        any_p = true;
                    }
                }
                let mut c_vec = BitVec512::zero();
                if any_p {
                    for b in 0..d {
                        if let Some(sl) = col_to_slot[b] {
                            if ad_inv_comb[sl].dot_parity(&p_bits) {
                                c_vec.set(b);
                            }
                        }
                    }
                }

                op_buf.fill(0);
                let mut rem_nz = false;
                for j in 0..d {
                    let mut rem_j = cur_ic[j];
                    if !c_vec.is_zero() {
                        let adj_c = csr.ad_apply(j, &c_vec);
                        rem_j.xor_assign(&adj_c);
                    }
                    for w in 0..nw_d {
                        let mut bits = rem_j.w[w];
                        if bits != 0 {
                            rem_nz = true;
                        }
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let m = (w << 6) + b;
                            let bit = j * d + m;
                            op_buf[bit >> 6] |= 1u64 << (bit & 63);
                        }
                    }
                }
                if rem_nz {
                    if step == 1 {
                        op_tmp.copy_from_slice(&op_buf);
                        phi1_coords[i] = q1.reduce_or_insert(&mut op_tmp, true);
                    } else if step == 2 {
                        op_tmp.copy_from_slice(&op_buf);
                        phi2_coords[i] = q2.reduce_or_insert(&mut op_tmp, true);
                    } else if step == 3 {
                        op_tmp.copy_from_slice(&op_buf);
                        phi3_coords[i] = q3.reduce_or_insert(&mut op_tmp, true);
                    }
                    while step_spans.len() < step {
                        step_spans.push(QuotOpBasis::new(d));
                    }
                    step_spans[step - 1].reduce_or_insert(&mut op_buf, true);
                }
            }
        }
    }
    drop(ad_inv_comb);

    let mut frob8 = [0usize; 8];
    let two_closure_dim: usize;
    {
        let mut q_all = QuotOpBasis::new(d);
        let tot_steps = step_spans.len().max(8);
        let mut cp_op = vec![0u64; nw_op];
        for s in 1..=tot_steps {
            let prev_rk = q_all.rank();
            if s <= step_spans.len() {
                for r in 0..step_spans[s - 1].rank() {
                    cp_op.copy_from_slice(&step_spans[s - 1].vecs[r]);
                    q_all.reduce_or_insert(&mut cp_op, true);
                }
            }
            if s <= 8 {
                frob8[s - 1] = q_all.rank();
            }
            if s >= 8 && q_all.rank() == prev_rk {
                break;
            }
        }
        two_closure_dim = r_ad + q_all.rank();
    }
    drop(step_spans);

    // `E4Rk` from `r2_uv`, then immediately drop `r2_uv`
    let e4_rk: usize;
    {
        let mut erows = vec![BitVec512::zero(); d];
        for u in 0..d {
            let diag = r2_uv[u * d + u];
            if !diag.is_zero() {
                for w in 0..nw_d {
                    let mut bits = diag.w[w];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        erows[(w << 6) + b].xor_assign(&diag);
                    }
                }
            }
            for v in (u + 1)..d {
                let r_uv = r2_uv[u * d + v];
                if r_uv.is_zero() {
                    continue;
                }
                let r_vu = r2_uv[v * d + u];
                if r_vu.is_zero() {
                    continue;
                }
                for w in 0..nw_d {
                    let mut b1 = r_uv.w[w];
                    while b1 != 0 {
                        let b = b1.trailing_zeros() as usize;
                        b1 &= b1 - 1;
                        erows[(w << 6) + b].xor_assign(&r_vu);
                    }
                    let mut b2 = r_vu.w[w];
                    while b2 != 0 {
                        let b = b2.trailing_zeros() as usize;
                        b2 &= b2 - 1;
                        erows[(w << 6) + b].xor_assign(&r_uv);
                    }
                }
            }
        }
        let mut e4_b = BitBasis512::new();
        for er in &erows {
            if !er.is_zero() {
                e4_b.insert(*er);
            }
        }
        e4_rk = e4_b.rank();
    }
    drop(r2_uv);

    // 7. `KillRk`, `Minor2Rk`, `q2Rad0`
    let kill_rk: usize;
    let minor2_rk: usize;
    let q2_rad0: bool;
    {
        let mut r1_uv = vec![BitVec512::zero(); d * d];
        let mut tr1 = vec![0u8; d];
        let mut diag_wt = vec![0usize; d];
        for i in 0..d {
            let mut t = 0u8;
            let s = csr.row_ptr[i] as usize;
            let e = csr.row_ptr[i + 1] as usize;
            for idx in s..e {
                let col = csr.col_idx[idx] as usize;
                let cvec = csr.col_val[idx];
                if cvec.get(col) {
                    t ^= 1;
                    diag_wt[i] += 1;
                }
                for w in 0..nw_d {
                    let mut bits = cvec.w[w];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let row = (w << 6) + b;
                        r1_uv[row * d + col].set(i);
                    }
                }
            }
            tr1[i] = t;
        }
        let mut krows = vec![BitVec512::zero(); d];
        let mut off_q2 = BitVec512::zero();
        for u in 0..d {
            let diag = r1_uv[u * d + u];
            if !diag.is_zero() {
                for w in 0..nw_d {
                    let mut bits = diag.w[w];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        krows[(w << 6) + b].xor_assign(&diag);
                    }
                }
            }
            for v in (u + 1)..d {
                let r_uv = r1_uv[u * d + v];
                if r_uv.is_zero() {
                    continue;
                }
                let r_vu = r1_uv[v * d + u];
                if r_vu.is_zero() {
                    continue;
                }
                for w in 0..8 {
                    off_q2.w[w] ^= r_uv.w[w] & r_vu.w[w];
                }
                for w in 0..nw_d {
                    let mut b1 = r_uv.w[w];
                    while b1 != 0 {
                        let b = b1.trailing_zeros() as usize;
                        b1 &= b1 - 1;
                        krows[(w << 6) + b].xor_assign(&r_vu);
                    }
                    let mut b2 = r_vu.w[w];
                    while b2 != 0 {
                        let b = b2.trailing_zeros() as usize;
                        b2 &= b2 - 1;
                        krows[(w << 6) + b].xor_assign(&r_uv);
                    }
                }
            }
        }
        drop(r1_uv);

        let mut tr1_vec = BitVec512::zero();
        let mut q2_diag = vec![0u8; d];
        for i in 0..d {
            if tr1[i] != 0 {
                tr1_vec.set(i);
            }
            let dp = if diag_wt[i] >= 2 {
                ((diag_wt[i] * (diag_wt[i] - 1)) >> 1) & 1
            } else {
                0
            };
            let op = if off_q2.get(i) { 1 } else { 0 };
            q2_diag[i] = ((dp ^ op) & 1) as u8;
        }
        let mut kill_b = BitBasis512::new();
        let mut min2_b = BitBasis512::new();
        let mut mrows = vec![BitVec512::zero(); d];
        for i in 0..d {
            let kr = krows[i];
            if !kr.is_zero() {
                kill_b.insert(kr);
            }
            let mut mr = kr;
            if tr1[i] != 0 {
                mr.xor_assign(&tr1_vec);
            }
            mrows[i] = mr;
            if !mr.is_zero() {
                min2_b.insert(mr);
            }
        }
        let mut is_piv = vec![false; d];
        for &pc in &min2_b.piv_cols {
            is_piv[pc] = true;
        }
        let mut rad_zero = true;
        for fc in 0..d {
            if !is_piv[fc] {
                let mut v = BitVec512::unit(fc);
                for r in 0..min2_b.rank() {
                    if min2_b.piv_vecs[r].get(fc) {
                        v.set(min2_b.piv_cols[r]);
                    }
                }
                let mut val = 0u8;
                for i in 0..d {
                    if v.get(i) {
                        val ^= q2_diag[i];
                        for j in (i + 1)..d {
                            if v.get(j) && mrows[i].get(j) {
                                val ^= 1;
                            }
                        }
                    }
                }
                if val != 0 {
                    rad_zero = false;
                    break;
                }
            }
        }
        kill_rk = kill_b.rank();
        minor2_rk = min2_b.rank();
        q2_rad0 = rad_zero;
    }

    // 8. `WP8`, `Weisfeiler_core`, and `Series8`
    let mut wp8 = [0usize; 8];
    let mut series8 = [0usize; 8];
    {
        let full_b: Vec<BitVec512> = (0..d).map(BitVec512::unit).collect();
        let zero_b = BitBasis512::new();

        let u1_b = kernel_from_quotient_coords(&full_b, &phi1_coords, q1.rank());
        let n1_b = transporter_csr(csr, &u1_b.piv_vecs, &full_b, &u1_b);
        let w1_b = transporter_csr(csr, &u1_b.piv_vecs, &u1_b.piv_vecs, &u1_b);

        let mut w1_phi2 = vec![BitVec512::zero(); w1_b.rank()];
        for a in 0..w1_b.rank() {
            for i in 0..d {
                if w1_b.piv_vecs[a].get(i) {
                    w1_phi2[a].xor_assign(&phi2_coords[i]);
                }
            }
        }
        let u2_b = kernel_from_quotient_coords(&w1_b.piv_vecs, &w1_phi2, q2.rank());
        let w2_b = transporter_csr(csr, &u2_b.piv_vecs, &u2_b.piv_vecs, &u2_b);

        let mut w2_phi3 = vec![BitVec512::zero(); w2_b.rank()];
        for a in 0..w2_b.rank() {
            for i in 0..d {
                if w2_b.piv_vecs[a].get(i) {
                    w2_phi3[a].xor_assign(&phi3_coords[i]);
                }
            }
        }
        let u3_b = kernel_from_quotient_coords(&w2_b.piv_vecs, &w2_phi3, q3.rank());
        let w3_b = transporter_csr(csr, &u3_b.piv_vecs, &u3_b.piv_vecs, &u3_b);

        let z_u1 = transporter_csr(csr, &u1_b.piv_vecs, &u1_b.piv_vecs, &zero_b).rank();
        let z_n1 = transporter_csr(csr, &n1_b.piv_vecs, &n1_b.piv_vecs, &zero_b).rank();
        let z_w1 = transporter_csr(csr, &w1_b.piv_vecs, &w1_b.piv_vecs, &zero_b).rank();
        let zl_u1 = transporter_csr(csr, &full_b, &u1_b.piv_vecs, &zero_b).rank();

        wp8[0] = u1_b.rank();
        wp8[1] = n1_b.rank();
        wp8[2] = w1_b.rank();
        wp8[3] = comm_dim_csr(csr, &u1_b.piv_vecs, &u1_b.piv_vecs, true);
        wp8[4] = u2_b.rank();
        wp8[5] = w2_b.rank();
        wp8[6] = u3_b.rank();
        wp8[7] = w3_b.rank();

        series8[0] = comm_dim_csr(csr, &n1_b.piv_vecs, &n1_b.piv_vecs, true);
        series8[1] = comm_dim_csr(csr, &w1_b.piv_vecs, &w1_b.piv_vecs, true);
        series8[2] = comm_dim_csr(csr, &u1_b.piv_vecs, &n1_b.piv_vecs, false);
        series8[3] = comm_dim_csr(csr, &u1_b.piv_vecs, &w1_b.piv_vecs, false);
        series8[4] = z_u1;
        series8[5] = z_n1;
        series8[6] = z_w1;
        series8[7] = zl_u1;
    }

    let weisfeiler_core = [wp8[0], wp8[1], wp8[2], wp8[4], wp8[6]];
    let sig = CanonicalSignature512 {
        dimension: d,
        centroid_dim,
        der_dim,
        two_closure_dim,
        kill_rk,
        minor2_rk,
        q2_rad0,
        e4_rk,
        frob8,
        wp8,
        series8,
    };

    CertifiedAlgebra512 {
        name: name.to_string(),
        family: family.to_string(),
        origin_stage: origin_stage.to_string(),
        source_url: source_url.to_string(),
        d,
        d0,
        d1,
        alt_errors: csr.alt_errors,
        sym_errors: csr.sym_errors,
        jacobi_triples_checked,
        jacobi_error_count,
        center_dim,
        derived_dim: csr.derived_dim,
        min_ideal_dim,
        end_dim: centroid_dim,
        is_simple: true,
        diagnostic: format!("SIMPLE(End={})", centroid_dim),
        sig: Some(sig),
        weisfeiler_core,
    }
}

// ============================================================================
// SECTION 3: STREAMING CONSTRUCTORS FOR ALL 38 DESUPERIZATIONS (`d = 5..510`)
// ============================================================================

#[inline(always)]
fn symp_bits(u: usize, v: usize, s_pairs: usize) -> usize {
    let mut acc = 0usize;
    for r in 0..s_pairs {
        let ux = (u >> (2 * r)) & 1;
        let uy = (u >> (2 * r + 1)) & 1;
        let vx = (v >> (2 * r)) & 1;
        let vy = (v >> (2 * r + 1)) & 1;
        acc ^= (ux & vy) ^ (uy & vx);
    }
    acc & 1
}

/// Constructs `KapLS_2(2s)^u` (`d_0 = 2^{2s} - 1`, `d_1 = 2^{2s} - 1`, `d = 2^{2s+1} - 2`):
/// `[e_g, e_h] = omega(g,h) e_{g^h}`, `e_g . f_u = omega(g,u) f_{g^u}`,
/// `[f_u, f_v] = (1 ^ omega(u,v)) e_{u^v}` for `g, h, u, v in (Z/2Z)^{2s} \ {0}`.
pub fn build_kapls2_desup_csr(s_pairs: usize) -> (usize, usize, CsrAdjoint512) {
    let d0 = (1usize << (2 * s_pairs)) - 1;
    let d1 = d0;
    let d_tot = d0 + d1;
    let csr = CsrAdjoint512::from_row_fn(d_tot, |x, row| {
        if x < d0 {
            let g = x + 1;
            for b in 0..d0 {
                if b == x {
                    continue;
                }
                let h = b + 1;
                if symp_bits(g, h, s_pairs) != 0 {
                    row[b] = BitVec512::unit((g ^ h) - 1);
                }
            }
            for i in 0..d1 {
                let u = i + 1;
                if u != g && symp_bits(g, u, s_pairs) != 0 {
                    row[d0 + i] = BitVec512::unit(d0 + (g ^ u) - 1);
                }
            }
        } else {
            let i = x - d0;
            let u = i + 1;
            for a in 0..d0 {
                let g = a + 1;
                if g != u && symp_bits(g, u, s_pairs) != 0 {
                    row[a] = BitVec512::unit(d0 + (g ^ u) - 1);
                }
            }
            for j in 0..d1 {
                if j == i {
                    continue;
                }
                let v = j + 1;
                if symp_bits(u, v, s_pairs) == 0 {
                    row[d0 + j] = BitVec512::unit((u ^ v) - 1);
                }
            }
        }
    });
    (d0, d1, csr)
}

#[inline(always)]
fn pack_mon_hts(mn: &[usize], hts: &[usize]) -> usize {
    let mut idx = 0usize;
    for r in 0..hts.len() {
        idx = (idx << hts[r]) | mn[r];
    }
    idx
}

fn build_contact_raw_256(hts: &[usize]) -> (usize, Vec<usize>, Vec<BitVec256>) {
    let nv = hts.len();
    let mut n = 1usize;
    for &h in hts {
        n *= 1usize << h;
    }
    assert!(n <= 256);
    let mut mons = vec![0usize; n * nv];
    for idx in 0..n {
        let mut rem = idx;
        for r in (0..nv).rev() {
            let mask = (1usize << hts[r]) - 1;
            mons[idx * nv + r] = rem & mask;
            rem >>= hts[r];
        }
    }
    let m_pairs = nv / 2;
    let t_idx = 2 * m_pairs;
    let mut br = vec![BitVec256::zero(); n * n];
    let mut df = [0usize; 10];
    let mut dg = [0usize; 10];
    let mut pr = [0usize; 10];

    for i in 0..n {
        let f = &mons[(i * nv)..((i + 1) * nv)];
        let mut ef = 0usize;
        for r in 0..m_pairs {
            ef += f[2 * r];
        }
        let f_pe = 1 ^ (ef & 1);

        for j in (i + 1)..n {
            let g = &mons[(j * nv)..((j + 1) * nv)];
            let mut eg = 0usize;
            for r in 0..m_pairs {
                eg += g[2 * r];
            }
            let g_pe = 1 ^ (eg & 1);
            let mut mask = BitVec256::zero();

            if f_pe != 0 && g[t_idx] >= 1 {
                dg[..nv].copy_from_slice(g);
                dg[t_idx] -= 1;
                let mut ok = true;
                for r in 0..nv {
                    if (f[r] & dg[r]) != 0 {
                        ok = false;
                        break;
                    }
                    pr[r] = f[r] | dg[r];
                }
                if ok {
                    mask.flip(pack_mon_hts(&pr[..nv], hts));
                }
            }
            if g_pe != 0 && f[t_idx] >= 1 {
                df[..nv].copy_from_slice(f);
                df[t_idx] -= 1;
                let mut ok = true;
                for r in 0..nv {
                    if (df[r] & g[r]) != 0 {
                        ok = false;
                        break;
                    }
                    pr[r] = df[r] | g[r];
                }
                if ok {
                    mask.flip(pack_mon_hts(&pr[..nv], hts));
                }
            }
            for r in 0..m_pairs {
                let p = 2 * r;
                let q = 2 * r + 1;
                for (vp, vq) in [(p, q), (q, p)] {
                    if f[vp] >= 1 && g[vq] >= 1 {
                        df[..nv].copy_from_slice(f);
                        df[vp] -= 1;
                        dg[..nv].copy_from_slice(g);
                        dg[vq] -= 1;
                        let mut ok = true;
                        for rr in 0..nv {
                            if (df[rr] & dg[rr]) != 0 {
                                ok = false;
                                break;
                            }
                            pr[rr] = df[rr] | dg[rr];
                        }
                        if ok {
                            mask.flip(pack_mon_hts(&pr[..nv], hts));
                        }
                    }
                }
            }
            br[i * n + j] = mask;
            br[j * n + i] = mask;
        }
    }
    (n, mons, br)
}

#[inline(always)]
fn g315_add(x: usize, y: usize) -> usize {
    let dc = (x % 35 + y % 35) % 35;
    let qx = x / 35;
    let qy = y / 35;
    let p1 = (qx % 3 + qy % 3) % 3;
    let p0 = (qx / 3 + qy / 3) % 3;
    (p0 * 3 + p1) * 35 + dc
}

/// Solves `K'(5|1; (1,1,1,1,m_ht|1))` (`m_ht in 1..=4`, `d = 62, 126, 254, 510`) at runtime
/// via `Z_3 x Z_3 x Z_35` (`315`-bucket) coadjoint `Hom_{g_0}(Lambda^2(g_0^*), g_0)` cyclic BFS
/// and returns `(d_0, d_1, nonzero_b_triples, CsrAdjoint512)`.
pub fn build_k51_coadj_desup_csr(m_ht: usize) -> (usize, usize, usize, CsrAdjoint512) {
    let hts = [1usize, 1, 1, 1, m_ht];
    let (n_raw, mons, raw) = build_contact_raw_256(&hts);
    let d0 = n_raw - 1;
    let d1 = d0;
    let mask_d = BitVec256::low_mask(d0);

    let mut br0 = vec![BitVec256::zero(); d0 * d0];
    let mut rho = vec![BitVec256::zero(); d0 * d1];
    for a in 0..d0 {
        for b in 0..d0 {
            let mut v = raw[a * n_raw + b];
            v.bitand_assign(&mask_d);
            br0[a * d0 + b] = v;
        }
        for j in 0..d0 {
            let v = br0[a * d0 + j];
            for w in 0..4 {
                let mut mw = v.w[w];
                while mw != 0 {
                    let tz = mw.trailing_zeros() as usize;
                    mw &= mw - 1;
                    let i = (w << 6) + tz;
                    rho[a * d1 + i].set(j);
                }
            }
        }
    }
    drop(raw);

    let mut deg0 = vec![0usize; d0];
    let mut deg1 = vec![0usize; d1];
    for i in 0..d0 {
        let mn = &mons[(i * 5)..((i + 1) * 5)];
        let p0 = ((mn[0] as isize - mn[1] as isize).rem_euclid(3)) as usize;
        let p1 = ((mn[2] as isize - mn[3] as isize).rem_euclid(3)) as usize;
        let dc_i = 2 * (mn[4] as isize)
            + (mn[0] + mn[1] + mn[2] + mn[3]) as isize
            - 2;
        let dc = (dc_i.rem_euclid(35)) as usize;
        let p0c = (3 - p0) % 3;
        let p1c = (3 - p1) % 3;
        let dcc = (35 - dc) % 35;
        deg0[i] = (p0 * 3 + p1) * 35 + dc;
        deg1[i] = (p0c * 3 + p1c) * 35 + dcc;
    }

    let nw = d1 * (d1 - 1) / 2;
    let mut pair_i = vec![0u16; nw];
    let mut pair_j = vec![0u16; nw];
    let mut pair_idx = vec![u16::MAX; d1 * d1];
    let mut deg_w = vec![0u16; nw];
    let mut loc_idx = vec![0u16; nw];
    let mut blk_len = [0usize; 315];

    let mut pid = 0usize;
    for i in 0..d1 {
        for j in (i + 1)..d1 {
            pair_i[pid] = i as u16;
            pair_j[pid] = j as u16;
            pair_idx[i * d1 + j] = pid as u16;
            pair_idx[j * d1 + i] = pid as u16;
            let al = g315_add(deg1[i], deg1[j]);
            deg_w[pid] = al as u16;
            loc_idx[pid] = blk_len[al] as u16;
            blk_len[al] += 1;
            pid += 1;
        }
    }

    let mut blk_words = [0usize; 315];
    let mut max_bw = 1usize;
    let mut blk_to_p: Vec<Vec<usize>> = Vec::with_capacity(315);
    let mut piv_to_q: Vec<Vec<Option<usize>>> = Vec::with_capacity(315);
    for al in 0..315 {
        blk_words[al] = (blk_len[al] + 63) >> 6;
        if blk_words[al] > max_bw {
            max_bw = blk_words[al];
        }
        blk_to_p.push(vec![0usize; blk_len[al]]);
        piv_to_q.push(vec![None; blk_len[al]]);
    }
    for p in 0..nw {
        blk_to_p[deg_w[p] as usize][loc_idx[p] as usize] = p;
    }

    // Lie generators of `g_0`
    let mut gens = Vec::new();
    {
        let mut piv: Vec<Option<BitVec256>> = vec![None; d0];
        let mut q = Vec::with_capacity(d0);
        let mut rk = 0usize;
        for cand in 0..d0 {
            if rk == d0 {
                break;
            }
            let mut chk = BitVec256::unit(cand);
            let mut indep = false;
            while let Some(c) = chk.first_one() {
                if let Some(ref pv) = piv[c] {
                    chk.xor_assign(pv);
                } else {
                    piv[c] = Some(chk);
                    indep = true;
                    break;
                }
            }
            if !indep {
                continue;
            }
            gens.push(cand);
            piv.fill(None);
            q.clear();
            rk = 0;
            for &g0 in &gens {
                let mut v = BitVec256::unit(g0);
                while let Some(c) = v.first_one() {
                    if let Some(ref pv) = piv[c] {
                        v.xor_assign(pv);
                    } else {
                        piv[c] = Some(v);
                        q.push(v);
                        rk += 1;
                        break;
                    }
                }
            }
            let mut qh = 0usize;
            while qh < q.len() && rk < d0 {
                let u = q[qh];
                qh += 1;
                for &g0 in &gens {
                    if rk == d0 {
                        break;
                    }
                    let mut pr = BitVec256::zero();
                    for w in 0..4 {
                        let mut mw = u.w[w];
                        while mw != 0 {
                            let tz = mw.trailing_zeros() as usize;
                            mw &= mw - 1;
                            pr.xor_assign(&br0[g0 * d0 + (w << 6) + tz]);
                        }
                    }
                    while let Some(c) = pr.first_one() {
                        if let Some(ref pv) = piv[c] {
                            pr.xor_assign(pv);
                        } else {
                            piv[c] = Some(pr);
                            q.push(pr);
                            rk += 1;
                            break;
                        }
                    }
                }
            }
        }
    }

    // Flat CSR adjacency for Lie-generator wedge action (`< 1.5 MB` at `m_ht = 4`)
    let ngens = gens.len();
    let mut lg_ptr: Vec<Vec<u32>> = Vec::with_capacity(ngens);
    let mut lg_col: Vec<Vec<u16>> = Vec::with_capacity(ngens);
    let mut tmp_bw = vec![0u64; max_bw];
    for gp in 0..ngens {
        let a = gens[gp];
        let mut ptr = Vec::with_capacity(nw + 1);
        let mut col = Vec::new();
        ptr.push(0);
        for p in 0..nw {
            let i = pair_i[p] as usize;
            let j = pair_j[p] as usize;
            let al_out = g315_add(deg_w[p] as usize, deg0[a]);
            let bw = blk_words[al_out];
            if bw > 0 {
                tmp_bw[..bw].fill(0);
                let mi = rho[a * d1 + i];
                for w in 0..4 {
                    let mut mw = mi.w[w];
                    while mw != 0 {
                        let tz = mw.trailing_zeros() as usize;
                        mw &= mw - 1;
                        let k = (w << 6) + tz;
                        if k != j {
                            let lc = loc_idx[pair_idx[k * d1 + j] as usize] as usize;
                            tmp_bw[lc >> 6] ^= 1u64 << (lc & 63);
                        }
                    }
                }
                let mj = rho[a * d1 + j];
                for w in 0..4 {
                    let mut mw = mj.w[w];
                    while mw != 0 {
                        let tz = mw.trailing_zeros() as usize;
                        mw &= mw - 1;
                        let k = (w << 6) + tz;
                        if k != i {
                            let lc = loc_idx[pair_idx[i * d1 + k] as usize] as usize;
                            tmp_bw[lc >> 6] ^= 1u64 << (lc & 63);
                        }
                    }
                }
                for w in 0..bw {
                    let mut cur = tmp_bw[w];
                    while cur != 0 {
                        let tz = cur.trailing_zeros() as usize;
                        cur &= cur - 1;
                        col.push(((w << 6) + tz) as u16);
                    }
                }
            }
            ptr.push(col.len() as u32);
        }
        lg_ptr.push(ptr);
        lg_col.push(col);
    }

    let mut u_ech: Vec<Vec<u64>> = Vec::with_capacity(nw);
    let mut deg_u = Vec::with_capacity(nw);
    let mut rec_is_step = Vec::with_capacity(nw);
    let mut rec_arg1 = Vec::with_capacity(nw);
    let mut rec_arg2 = Vec::with_capacity(nw);
    let mut rec_elim: Vec<Vec<u16>> = Vec::with_capacity(nw);
    let mut seed_q = Vec::new();
    let mut cyc_rels: Vec<(usize, usize, Vec<u16>)> = Vec::new();

    let mut cur_row = vec![0u64; max_bw];
    let mut elim_buf: Vec<u16> = Vec::new();
    let mut bfs_q = Vec::new();

    for sp in 0..nw {
        if u_ech.len() == nw {
            break;
        }
        let al = deg_w[sp] as usize;
        let bw = blk_words[al];
        cur_row[..bw].fill(0);
        let lc_sp = loc_idx[sp] as usize;
        cur_row[lc_sp >> 6] = 1u64 << (lc_sp & 63);
        elim_buf.clear();
        let mut piv_lc: Option<usize> = None;
        for w0 in 0..bw {
            while cur_row[w0] != 0 {
                let lc = (w0 << 6) + (cur_row[w0].trailing_zeros() as usize);
                if let Some(q) = piv_to_q[al][lc] {
                    let uq = &u_ech[q];
                    for w in w0..bw {
                        cur_row[w] ^= uq[w];
                    }
                    elim_buf.push(q as u16);
                } else {
                    piv_lc = Some(lc);
                    break;
                }
            }
            if piv_lc.is_some() {
                break;
            }
        }
        let plc = match piv_lc {
            Some(v) => v,
            None => continue,
        };
        let q_new = u_ech.len();
        piv_to_q[al][plc] = Some(q_new);
        u_ech.push(cur_row[..bw].to_vec());
        deg_u.push(al);
        rec_is_step.push(false);
        rec_arg1.push(seed_q.len());
        rec_arg2.push(0usize);
        seed_q.push(q_new);
        rec_elim.push(elim_buf.clone());

        bfs_q.clear();
        bfs_q.push(q_new);
        let mut qh = 0usize;
        while qh < bfs_q.len() {
            let q_src = bfs_q[qh];
            qh += 1;
            let al_src = deg_u[q_src];
            let bw_src = blk_words[al_src];
            for gp in 0..ngens {
                let al_dst = g315_add(al_src, deg0[gens[gp]]);
                let bw_dst = blk_words[al_dst];
                if bw_dst == 0 {
                    continue;
                }
                cur_row[..bw_dst].fill(0);
                for w in 0..bw_src {
                    let mut cw = u_ech[q_src][w];
                    while cw != 0 {
                        let tz = cw.trailing_zeros() as usize;
                        cw &= cw - 1;
                        let pin = blk_to_p[al_src][(w << 6) + tz];
                        let s = lg_ptr[gp][pin] as usize;
                        let e = lg_ptr[gp][pin + 1] as usize;
                        for idx in s..e {
                            let lc2 = lg_col[gp][idx] as usize;
                            cur_row[lc2 >> 6] ^= 1u64 << (lc2 & 63);
                        }
                    }
                }
                elim_buf.clear();
                let mut piv2: Option<usize> = None;
                for w0 in 0..bw_dst {
                    while cur_row[w0] != 0 {
                        let lc = (w0 << 6) + (cur_row[w0].trailing_zeros() as usize);
                        if let Some(q2) = piv_to_q[al_dst][lc] {
                            let uq2 = &u_ech[q2];
                            for w in w0..bw_dst {
                                cur_row[w] ^= uq2[w];
                            }
                            elim_buf.push(q2 as u16);
                        } else {
                            piv2 = Some(lc);
                            break;
                        }
                    }
                    if piv2.is_some() {
                        break;
                    }
                }
                if let Some(p2) = piv2 {
                    let q2_new = u_ech.len();
                    piv_to_q[al_dst][p2] = Some(q2_new);
                    u_ech.push(cur_row[..bw_dst].to_vec());
                    deg_u.push(al_dst);
                    rec_is_step.push(true);
                    rec_arg1.push(q_src);
                    rec_arg2.push(gp);
                    rec_elim.push(elim_buf.clone());
                    bfs_q.push(q2_new);
                } else {
                    cyc_rels.push((q_src, gp, elim_buf.clone()));
                }
            }
        }
    }

    let mut g0_bkt: Vec<Vec<usize>> = vec![Vec::new(); 315];
    let mut g0_pos_in_bkt = vec![0usize; d0];
    for c in 0..d0 {
        let al = deg0[c];
        g0_pos_in_bkt[c] = g0_bkt[al].len();
        g0_bkt[al].push(c);
    }
    let max_bkt = g0_bkt.iter().map(|v| v.len()).max().unwrap_or(1).max(1);

    let num_seeds = seed_q.len();
    let mut seed_var_off = vec![0usize; num_seeds + 1];
    let mut q_off = vec![0usize; nw + 1];
    let mut val_u_sol: Option<Vec<BitVec256>> = None;

    for gamma in 0..315usize {
        let mut nvars_g = 0usize;
        for s in 0..num_seeds {
            seed_var_off[s] = nvars_g;
            nvars_g += g0_bkt[g315_add(deg_u[seed_q[s]], gamma)].len();
        }
        seed_var_off[num_seeds] = nvars_g;
        if nvars_g == 0 {
            continue;
        }
        let ny_w = (nvars_g + 63) >> 6;
        let mut tot_rows = 0usize;
        for q in 0..nw {
            q_off[q] = tot_rows;
            tot_rows += g0_bkt[g315_add(deg_u[q], gamma)].len();
        }
        q_off[nw] = tot_rows;
        let mut f_u = vec![0u64; tot_rows.max(1) * ny_w];

        for q in 0..nw {
            let tdeg = g315_add(deg_u[q], gamma);
            let rows_q = g0_bkt[tdeg].len();
            let q_base = q_off[q] * ny_w;
            if !rec_is_step[q] {
                let base_v = seed_var_off[rec_arg1[q]];
                for r in 0..rows_q {
                    let bit = base_v + r;
                    f_u[q_base + r * ny_w + (bit >> 6)] |= 1u64 << (bit & 63);
                }
            } else if rows_q > 0 {
                let q_src = rec_arg1[q];
                let a = gens[rec_arg2[q]];
                let sdeg = g315_add(deg_u[q_src], gamma);
                let rows_s = g0_bkt[sdeg].len();
                let s_base = q_off[q_src] * ny_w;
                let (head, tail) = f_u.split_at_mut(q_base);
                let src_slice = &head[s_base..(s_base + rows_s * ny_w)];
                let dst_slice = &mut tail[..(rows_q * ny_w)];
                for rs in 0..rows_s {
                    let b_idx = g0_bkt[sdeg][rs];
                    let ab = br0[a * d0 + b_idx];
                    for w in 0..4 {
                        let mut mw = ab.w[w];
                        while mw != 0 {
                            let tz = mw.trailing_zeros() as usize;
                            mw &= mw - 1;
                            let rc = g0_pos_in_bkt[(w << 6) + tz];
                            for ww in 0..ny_w {
                                dst_slice[rc * ny_w + ww] ^= src_slice[rs * ny_w + ww];
                            }
                        }
                    }
                }
            }
            if rows_q > 0 {
                let len_qw = rows_q * ny_w;
                for &ei in &rec_elim[q] {
                    let m_base = q_off[ei as usize] * ny_w;
                    let (head, tail) = f_u.split_at_mut(q_base);
                    let m_slice = &head[m_base..(m_base + len_qw)];
                    let dst_slice = &mut tail[..len_qw];
                    for cw in 0..len_qw {
                        dst_slice[cw] ^= m_slice[cw];
                    }
                }
            }
        }

        let mut pt_y = DynPivotTable::new(nvars_g);
        let mut diff = vec![0u64; max_bkt * ny_w];
        for (q_src, gp, ref elim) in &cyc_rels {
            if pt_y.rank == nvars_g {
                break;
            }
            let a = gens[*gp];
            let sdeg = g315_add(deg_u[*q_src], gamma);
            let ddeg = g315_add(sdeg, deg0[a]);
            let rows_d = g0_bkt[ddeg].len();
            if rows_d == 0 {
                continue;
            }
            let len_dw = rows_d * ny_w;
            diff[..len_dw].fill(0);
            let rows_s = g0_bkt[sdeg].len();
            let s_base = q_off[*q_src] * ny_w;
            for rs in 0..rows_s {
                let b_idx = g0_bkt[sdeg][rs];
                let ab = br0[a * d0 + b_idx];
                for w in 0..4 {
                    let mut mw = ab.w[w];
                    while mw != 0 {
                        let tz = mw.trailing_zeros() as usize;
                        mw &= mw - 1;
                        let rc = g0_pos_in_bkt[(w << 6) + tz];
                        for ww in 0..ny_w {
                            diff[rc * ny_w + ww] ^= f_u[s_base + rs * ny_w + ww];
                        }
                    }
                }
            }
            for &ei in elim {
                let m_base = q_off[ei as usize] * ny_w;
                for cw in 0..len_dw {
                    diff[cw] ^= f_u[m_base + cw];
                }
            }
            for r in 0..rows_d {
                pt_y.insert_slice(&diff[(r * ny_w)..((r + 1) * ny_w)]);
            }
        }
        if pt_y.rank < nvars_g {
            let y_null = pt_y.nullspace_basis();
            assert_eq!(y_null.len(), 1);
            let y0 = &y_null[0];
            let mut vu = vec![BitVec256::zero(); nw];
            for q in 0..nw {
                let tdeg = g315_add(deg_u[q], gamma);
                let rows_q = g0_bkt[tdeg].len();
                let q_base = q_off[q] * ny_w;
                let mut v = BitVec256::zero();
                for r in 0..rows_q {
                    let mut par = 0u32;
                    for ww in 0..ny_w {
                        par ^= (f_u[q_base + r * ny_w + ww] & y0[ww]).count_ones();
                    }
                    if (par & 1) != 0 {
                        v.set(g0_bkt[tdeg][r]);
                    }
                }
                vu[q] = v;
            }
            val_u_sol = Some(vu);
            break;
        }
    }

    let vu = val_u_sol.expect("K'(5|1) unique equivariant pairing B must exist");
    let mut b_pair = vec![BitVec256::zero(); nw];
    let mut nz_triples = 0usize;
    for p in 0..nw {
        let al = deg_w[p] as usize;
        let bw = blk_words[al];
        cur_row[..bw].fill(0);
        let lc_p = loc_idx[p] as usize;
        cur_row[lc_p >> 6] = 1u64 << (lc_p & 63);
        let mut bij = BitVec256::zero();
        for w0 in 0..bw {
            while cur_row[w0] != 0 {
                let lc = (w0 << 6) + (cur_row[w0].trailing_zeros() as usize);
                let q = piv_to_q[al][lc].unwrap();
                for w in w0..bw {
                    cur_row[w] ^= u_ech[q][w];
                }
                bij.xor_assign(&vu[q]);
            }
        }
        nz_triples += bij.popcount();
        b_pair[p] = bij;
    }

    let d_tot = d0 + d1;
    let csr = CsrAdjoint512::from_row_fn(d_tot, |x, row| {
        if x < d0 {
            for b in 0..d0 {
                let v = br0[x * d0 + b];
                if !v.is_zero() {
                    let mut bv = BitVec512::zero();
                    bv.w[..4].copy_from_slice(&v.w);
                    row[b] = bv;
                }
            }
            for i in 0..d1 {
                let r = rho[x * d1 + i];
                if !r.is_zero() {
                    let mut sh = BitVec512::zero();
                    for w in 0..4 {
                        let mut mw = r.w[w];
                        while mw != 0 {
                            let tz = mw.trailing_zeros() as usize;
                            mw &= mw - 1;
                            sh.set(d0 + (w << 6) + tz);
                        }
                    }
                    row[d0 + i] = sh;
                }
            }
        } else {
            let i = x - d0;
            for a in 0..d0 {
                let r = rho[a * d1 + i];
                if !r.is_zero() {
                    let mut sh = BitVec512::zero();
                    for w in 0..4 {
                        let mut mw = r.w[w];
                        while mw != 0 {
                            let tz = mw.trailing_zeros() as usize;
                            mw &= mw - 1;
                            sh.set(d0 + (w << 6) + tz);
                        }
                    }
                    row[a] = sh;
                }
            }
            for j in 0..d1 {
                if j == i {
                    continue;
                }
                let p = pair_idx[i * d1 + j] as usize;
                let bij = b_pair[p];
                if !bij.is_zero() {
                    let mut bv = BitVec512::zero();
                    bv.w[..4].copy_from_slice(&bij.w);
                    row[d0 + j] = bv;
                }
            }
        }
    });

    (d0, d1, nz_triples, csr)
}

/// Constructs `sl(n|1)^u` (`n in {4, 8, 16}`, `d_0 = n^2`, `d_1 = 2n`, `d = n^2 + 2n`).
pub fn build_sl_n_1_desup_csr(n: usize) -> (usize, usize, CsrAdjoint512) {
    let d0 = n * n;
    let d1 = 2 * n;
    let d_tot = d0 + d1;
    let csr = CsrAdjoint512::from_row_fn(d_tot, |x, row| {
        if x < d0 {
            let r1 = x / n;
            let c1 = x % n;
            for b in 0..d0 {
                if b == x {
                    continue;
                }
                let r2 = b / n;
                let c2 = b % n;
                let mut v = BitVec512::zero();
                if c1 == r2 {
                    v.flip(r1 * n + c2);
                }
                if c2 == r1 {
                    v.flip(r2 * n + c1);
                }
                row[b] = v;
            }
            // `tilde_E_{r1, c1} = E_{r1, c1} + delta_{r1, c1} E_{n, n}` acting on `X_k, Y_k`
            row[d0 + c1].flip(d0 + r1);
            row[d0 + n + r1].flip(d0 + n + c1);
            if r1 == c1 {
                for k in 0..n {
                    row[d0 + k].flip(d0 + k);
                    row[d0 + n + k].flip(d0 + n + k);
                }
            }
        } else if x < d0 + n {
            let i = x - d0;
            for r1 in 0..n {
                if r1 != i {
                    row[r1 * n + i].flip(d0 + r1);
                    row[r1 * n + r1].flip(d0 + i);
                }
            }
            for j in 0..n {
                row[d0 + n + j] = BitVec512::unit(i * n + j);
            }
        } else {
            let j = x - (d0 + n);
            for c1 in 0..n {
                if c1 != j {
                    row[j * n + c1].flip(d0 + n + c1);
                    row[c1 * n + c1].flip(d0 + n + j);
                }
            }
            for i in 0..n {
                row[d0 + i] = BitVec512::unit(i * n + j);
            }
        }
    });
    (d0, d1, csr)
}

#[inline(always)]
fn mul_u16_mat(n: usize, a: &[u16; 16], b: &[u16; 16]) -> [u16; 16] {
    let mut out = [0u16; 16];
    for r in 0..n {
        let mut row = 0u16;
        let ar = a[r];
        for k in 0..n {
            if ((ar >> k) & 1) != 0 {
                row ^= b[k];
            }
        }
        out[r] = row;
    }
    out
}

#[inline(always)]
fn trans_u16_mat(n: usize, a: &[u16; 16]) -> [u16; 16] {
    let mut out = [0u16; 16];
    for r in 0..n {
        for c in 0..n {
            if ((a[r] >> c) & 1) != 0 {
                out[c] |= 1u16 << r;
            }
        }
    }
    out
}

#[inline(always)]
fn mat_to_psl_bv(
    n: usize,
    off_cnt: usize,
    d_psl: usize,
    off_idx: &[[usize; 16]; 16],
    i_rep: &BitVec512,
    m: &[u16; 16],
) -> BitVec512 {
    let mut out = BitVec512::zero();
    let mut diag = [0u8; 16];
    for r in 0..n {
        for c in 0..n {
            if ((m[r] >> c) & 1) != 0 {
                if r != c {
                    out.flip(off_idx[r][c]);
                } else {
                    diag[r] ^= 1;
                }
            }
        }
    }
    let mut cur = 0u8;
    for k in 0..(n - 1) {
        cur ^= diag[k];
        if cur != 0 {
            out.flip(off_cnt + k);
        }
    }
    if out.get(d_psl) {
        out.xor_assign(i_rep);
        out.flip(d_psl);
    }
    out
}

/// Constructs periplectic `ppe'(n)^u` (`n in {4, 8, 16}`, `d_0 = n^2 - 2`, `d_1 = n(n - 1)`).
pub fn build_ppe_desup_csr(n: usize) -> (usize, usize, CsrAdjoint512) {
    assert!(n == 4 || n == 8 || n == 16);
    let mut off_idx = [[0usize; 16]; 16];
    let mut mats_psl = Vec::new();
    let mut off_cnt = 0usize;
    for r in 0..n {
        for c in 0..n {
            if r != c {
                off_idx[r][c] = off_cnt;
                let mut m = [0u16; 16];
                m[r] = 1u16 << c;
                mats_psl.push(m);
                off_cnt += 1;
            }
        }
    }
    for k in 0..(n - 2) {
        let mut m = [0u16; 16];
        m[k] = 1u16 << k;
        m[k + 1] = 1u16 << (k + 1);
        mats_psl.push(m);
    }
    let d_psl = n * n - 2;
    let mut i_rep = BitVec512::zero();
    let mut k = 0usize;
    while k + 2 <= n {
        if k < n - 2 {
            i_rep.set(off_cnt + k);
        }
        k += 2;
    }

    let mut zd_idx = [[0usize; 16]; 16];
    let mut zd_mats = Vec::new();
    let mut half_pe = 0usize;
    for r in 0..n {
        for c in (r + 1)..n {
            zd_idx[r][c] = half_pe;
            let mut m = [0u16; 16];
            m[r] = 1u16 << c;
            m[c] = 1u16 << r;
            zd_mats.push(m);
            half_pe += 1;
        }
    }
    let d0 = d_psl;
    let d1 = 2 * half_pe;
    let d_tot = d0 + d1;

    let csr = CsrAdjoint512::from_row_fn(d_tot, |x, row| {
        if x < d_psl {
            let mi = &mats_psl[x];
            let mit = trans_u16_mat(n, mi);
            for j in 0..d_psl {
                if j == x {
                    continue;
                }
                let p1 = mul_u16_mat(n, mi, &mats_psl[j]);
                let p2 = mul_u16_mat(n, &mats_psl[j], mi);
                let mut cm = [0u16; 16];
                for r in 0..n {
                    cm[r] = p1[r] ^ p2[r];
                }
                row[j] = mat_to_psl_bv(n, off_cnt, d_psl, &off_idx, &i_rep, &cm);
            }
            for idx in 0..half_pe {
                let p1 = mul_u16_mat(n, mi, &zd_mats[idx]);
                let p2 = mul_u16_mat(n, &zd_mats[idx], &mit);
                let mut bp = [0u16; 16];
                for r in 0..n {
                    bp[r] = p1[r] ^ p2[r];
                }
                let q1 = mul_u16_mat(n, &mit, &zd_mats[idx]);
                let q2 = mul_u16_mat(n, &zd_mats[idx], mi);
                let mut cp = [0u16; 16];
                for r in 0..n {
                    cp[r] = q1[r] ^ q2[r];
                }
                let mut bvb = BitVec512::zero();
                let mut bvc = BitVec512::zero();
                for r in 0..n {
                    for c in (r + 1)..n {
                        if ((bp[r] >> c) & 1) != 0 {
                            bvb.set(d_psl + zd_idx[r][c]);
                        }
                        if ((cp[r] >> c) & 1) != 0 {
                            bvc.set(d_psl + half_pe + zd_idx[r][c]);
                        }
                    }
                }
                row[d_psl + idx] = bvb;
                row[d_psl + half_pe + idx] = bvc;
            }
        } else if x < d_psl + half_pe {
            let idx = x - d_psl;
            let zb = &zd_mats[idx];
            for i in 0..d_psl {
                let mi = &mats_psl[i];
                let mit = trans_u16_mat(n, mi);
                let p1 = mul_u16_mat(n, mi, zb);
                let p2 = mul_u16_mat(n, zb, &mit);
                let mut bvb = BitVec512::zero();
                for r in 0..n {
                    let rw = p1[r] ^ p2[r];
                    for c in (r + 1)..n {
                        if ((rw >> c) & 1) != 0 {
                            bvb.set(d_psl + zd_idx[r][c]);
                        }
                    }
                }
                row[i] = bvb;
            }
            for j in 0..half_pe {
                let prod = mul_u16_mat(n, zb, &zd_mats[j]);
                row[d_psl + half_pe + j] =
                    mat_to_psl_bv(n, off_cnt, d_psl, &off_idx, &i_rep, &prod);
            }
        } else {
            let j = x - (d_psl + half_pe);
            let zc = &zd_mats[j];
            for i in 0..d_psl {
                let mi = &mats_psl[i];
                let mit = trans_u16_mat(n, mi);
                let q1 = mul_u16_mat(n, &mit, zc);
                let q2 = mul_u16_mat(n, zc, mi);
                let mut bvc = BitVec512::zero();
                for r in 0..n {
                    let rw = q1[r] ^ q2[r];
                    for c in (r + 1)..n {
                        if ((rw >> c) & 1) != 0 {
                            bvc.set(d_psl + half_pe + zd_idx[r][c]);
                        }
                    }
                }
                row[i] = bvc;
            }
            for i in 0..half_pe {
                let prod = mul_u16_mat(n, &zd_mats[i], zc);
                row[d_psl + i] = mat_to_psl_bv(n, off_cnt, d_psl, &off_idx, &i_rep, &prod);
            }
        }
    });
    (d0, d1, csr)
}

/// Constructs `H''_Pi(2a|2b; heights)^u` in its divided-power Grassmann parity-split basis
/// `(g_0, g_1)` and verifies `(ad_{f_i})^2 == 0` on every odd basis monomial `f_i` (`s(f_i) = 0`).
pub fn build_h_z2_desup_csr(hts: &[usize], odd_vars: &[usize]) -> (usize, usize, CsrAdjoint512) {
    let nv = hts.len();
    let mut n_all = 1usize;
    for &h in hts {
        n_all *= 1usize << h;
    }
    let d_tot = n_all - 2;
    let mut mons = vec![0usize; n_all * nv];
    for idx in 0..n_all {
        let mut rem = idx;
        for r in (0..nv).rev() {
            let mask = (1usize << hts[r]) - 1;
            mons[idx * nv + r] = rem & mask;
            rem >>= hts[r];
        }
    }

    let mut ev_mon = Vec::new();
    let mut od_mon = Vec::new();
    let mut gi_to_split = vec![usize::MAX; n_all];
    for gi in 1..=d_tot {
        let mn = &mons[(gi * nv)..((gi + 1) * nv)];
        let mut s = 0usize;
        for &ov in odd_vars {
            s += mn[ov];
        }
        if (s & 1) == 0 {
            ev_mon.push(gi);
        } else {
            od_mon.push(gi);
        }
    }
    let d0 = ev_mon.len();
    let d1 = od_mon.len();
    let mut order = Vec::with_capacity(d_tot);
    for (pos, &gi) in ev_mon.iter().enumerate() {
        gi_to_split[gi] = pos;
        order.push(gi);
    }
    for (pos, &gi) in od_mon.iter().enumerate() {
        gi_to_split[gi] = d0 + pos;
        order.push(gi);
    }

    let csr = CsrAdjoint512::from_row_fn(d_tot, |a, row| {
        let gi_u = order[a];
        let u = &mons[(gi_u * nv)..((gi_u + 1) * nv)];
        let mut du = [0usize; 10];
        let mut dv = [0usize; 10];
        let mut pr = [0usize; 10];
        for b in 0..d_tot {
            if b == a {
                continue;
            }
            let gi_v = order[b];
            let v = &mons[(gi_v * nv)..((gi_v + 1) * nv)];
            let mut mask = BitVec512::zero();
            for r in 0..(nv / 2) {
                let p = 2 * r;
                let q = 2 * r + 1;
                for (vp, vq) in [(p, q), (q, p)] {
                    if u[vp] >= 1 && v[vq] >= 1 {
                        du[..nv].copy_from_slice(u);
                        du[vp] -= 1;
                        dv[..nv].copy_from_slice(v);
                        dv[vq] -= 1;
                        let mut ok = true;
                        for rr in 0..nv {
                            if (du[rr] & dv[rr]) != 0 {
                                ok = false;
                                break;
                            }
                            pr[rr] = du[rr] | dv[rr];
                        }
                        if ok {
                            let gi_w = pack_mon_hts(&pr[..nv], hts);
                            if gi_w >= 1 && gi_w <= d_tot {
                                mask.flip(gi_to_split[gi_w]);
                            }
                        }
                    }
                }
            }
            row[b] = mask;
        }
    });

    // Verify `(ad_{f_i})^2 == 0` on all odd basis elements `f_i` (Grassmann height 1 => `s(f_i) = 0`)
    for i in 0..d1 {
        let x = d0 + i;
        let s = csr.row_ptr[x] as usize;
        let e = csr.row_ptr[x + 1] as usize;
        for idx in s..e {
            let v1 = csr.col_val[idx];
            assert!(
                csr.ad_apply(x, &v1).is_zero(),
                "Odd basis element f_{} must satisfy (ad_f)^2 == 0",
                i
            );
        }
    }
    (d0, d1, csr)
}

/// Constructs `K(2m+1|2k; heights)^u` (`128D` and `256D`) in its contact Grassmann parity-split basis.
pub fn build_contact_z2_desup_csr(hts: &[usize], odd_vars: &[usize]) -> (usize, usize, CsrAdjoint512) {
    let nv = hts.len();
    let (n_all, mons, raw) = build_contact_raw_256(hts);
    let mut ev_i = Vec::new();
    let mut od_i = Vec::new();
    for idx in 0..n_all {
        let mut s = 0usize;
        for &ov in odd_vars {
            s += mons[idx * nv + ov];
        }
        if (s & 1) == 0 {
            ev_i.push(idx);
        } else {
            od_i.push(idx);
        }
    }
    let d0 = ev_i.len();
    let d1 = od_i.len();
    let d_tot = d0 + d1;
    let mut map_all = vec![0usize; n_all];
    let mut order = Vec::with_capacity(d_tot);
    for (p, &gi) in ev_i.iter().enumerate() {
        map_all[gi] = p;
        order.push(gi);
    }
    for (p, &gi) in od_i.iter().enumerate() {
        map_all[gi] = d0 + p;
        order.push(gi);
    }

    let csr = CsrAdjoint512::from_row_fn(d_tot, |a, row| {
        let oa = order[a];
        for b in 0..d_tot {
            if b == a {
                continue;
            }
            let r = raw[oa * n_all + order[b]];
            if !r.is_zero() {
                let mut v = BitVec512::zero();
                for w in 0..4 {
                    let mut mw = r.w[w];
                    while mw != 0 {
                        let tz = mw.trailing_zeros() as usize;
                        mw &= mw - 1;
                        v.set(map_all[(w << 6) + tz]);
                    }
                }
                row[b] = v;
            }
        }
    });
    (d0, d1, csr)
}

/// Constructs queerification desuperization `q(L)^u ~= L (x) GF(2)[eps]/(eps^2)` from a `d_0 <= 255`
/// simple `GF(2)`-Lie algebra `base_csr`:
/// `[e_a, e_b] = [f_a, f_b] = [e_a, e_b]_L`, `[e_a, f_b] = [f_a, e_b] = f_{[e_a, e_b]_L}`.
pub fn build_queer_desup_csr(base_csr: &CsrAdjoint512) -> (usize, usize, CsrAdjoint512) {
    let d0 = base_csr.d;
    assert!(d0 <= 255);
    let d_tot = 2 * d0;
    let nw0 = (d0 + 63) >> 6;
    let csr = CsrAdjoint512::from_row_fn(d_tot, |x, row| {
        let a = if x < d0 { x } else { x - d0 };
        let s = base_csr.row_ptr[a] as usize;
        let e = base_csr.row_ptr[a + 1] as usize;
        for idx in s..e {
            let b = base_csr.col_idx[idx] as usize;
            let v = base_csr.col_val[idx];
            let mut sh = BitVec512::zero();
            for w in 0..nw0 {
                let mut mw = v.w[w];
                while mw != 0 {
                    let tz = mw.trailing_zeros() as usize;
                    mw &= mw - 1;
                    sh.set(d0 + (w << 6) + tz);
                }
            }
            if x < d0 {
                row[b] = v;
                row[d0 + b] = sh;
            } else {
                row[b] = sh;
                row[d0 + b] = v;
            }
        }
    });
    (d0, d0, csr)
}

/// Constructs `psl_n(GF(2))` (`n in {3, 4, 8, 16}`) for queerification trap audits.
pub fn build_psl_core_csr(n: usize) -> CsrAdjoint512 {
    if n == 3 {
        let (nr, _mons, raw) = build_contact_raw_256(&[1, 1, 1]);
        assert_eq!(nr, 8);
        return CsrAdjoint512::from_row_fn(8, |i, row| {
            for j in 0..8 {
                if i != j {
                    let mut bv = BitVec512::zero();
                    bv.w[0] = raw[i * 8 + j].w[0];
                    row[j] = bv;
                }
            }
        });
    }
    let (d0, _d1, ppe) = build_ppe_desup_csr(n);
    let mask_d0 = {
        let mut m = BitVec512::zero();
        for b in 0..d0 {
            m.set(b);
        }
        m
    };
    CsrAdjoint512::from_row_fn(d0, |i, row| {
        let s = ppe.row_ptr[i] as usize;
        let e = ppe.row_ptr[i + 1] as usize;
        for idx in s..e {
            let j = ppe.col_idx[idx] as usize;
            if j < d0 {
                let mut v = ppe.col_val[idx];
                for w in 0..8 {
                    v.w[w] &= mask_d0.w[w];
                }
                row[j] = v;
            }
        }
    })
}

/// Constructs Stage 13's `oo'_{I Pi}(1|2)^u` (`3 + 2 = 5D` non-perfect ortho-orthogonal trap).
pub fn build_oo_1_2_desup_csr() -> (usize, usize, CsrAdjoint512) {
    let csr = CsrAdjoint512::from_row_fn(5, |x, row| match x {
        0 => {
            row[2] = BitVec512::unit(1);
            row[4] = BitVec512::unit(3);
        }
        1 => {
            row[3] = BitVec512::unit(3);
            row[4] = BitVec512::unit(4);
        }
        2 => {
            row[0] = BitVec512::unit(1);
            row[3] = BitVec512::unit(4);
        }
        3 => {
            row[1] = BitVec512::unit(3);
            row[2] = BitVec512::unit(4);
            row[4] = BitVec512::unit(1);
        }
        4 => {
            row[0] = BitVec512::unit(3);
            row[1] = BitVec512::unit(4);
            row[3] = BitVec512::unit(1);
        }
        _ => {}
    });
    (3, 2, csr)
}

// ============================================================================
// SECTION 4: ORDINARY SIMPLE `GF(2)`-LIE COMPARISON BUILDERS (`d = 24..510`)
// ============================================================================

/// Constructs Kaplansky `Kap_1(n_bits)` (`d = 2^{n_bits} - 2`) on `(Z/2Z)^{n_bits} \ {0, 1^{n_bits}}`:
/// `[e_g, e_h] = (<g, h> mod 2) e_{g^h}` whenever `g ^ h not in {0, 1^{n_bits}}`.
pub fn build_kap1_csr(n_bits: usize) -> CsrAdjoint512 {
    let all_ones = (1usize << n_bits) - 1;
    let d = all_ones - 1;
    CsrAdjoint512::from_row_fn(d, |i, row| {
        let g = i + 1;
        for j in 0..d {
            if j == i {
                continue;
            }
            let h = j + 1;
            let gh = g ^ h;
            if gh != 0 && gh != all_ones && ((g & h).count_ones() & 1) != 0 {
                row[j] = BitVec512::unit(gh - 1);
            }
        }
    })
}

/// Constructs ordinary Hamiltonian derived core `H''_Pi(2s; heights)` (`d = 2^n - 2 <= 510`).
pub fn build_h_double_prime_csr(hts: &[usize]) -> CsrAdjoint512 {
    let nv = hts.len();
    let mut n_all = 1usize;
    for &h in hts {
        n_all *= 1usize << h;
    }
    let d = n_all - 2;
    let mut mons = vec![0usize; n_all * nv];
    for idx in 0..n_all {
        let mut rem = idx;
        for r in (0..nv).rev() {
            let mask = (1usize << hts[r]) - 1;
            mons[idx * nv + r] = rem & mask;
            rem >>= hts[r];
        }
    }
    CsrAdjoint512::from_row_fn(d, |i, row| {
        let u = &mons[((i + 1) * nv)..((i + 2) * nv)];
        let mut du = [0usize; 10];
        let mut dv = [0usize; 10];
        let mut pr = [0usize; 10];
        for j in 0..d {
            if j == i {
                continue;
            }
            let v = &mons[((j + 1) * nv)..((j + 2) * nv)];
            let mut mask = BitVec512::zero();
            for r in 0..(nv / 2) {
                let p = 2 * r;
                let q = 2 * r + 1;
                for (vp, vq) in [(p, q), (q, p)] {
                    if u[vp] >= 1 && v[vq] >= 1 {
                        du[..nv].copy_from_slice(u);
                        du[vp] -= 1;
                        dv[..nv].copy_from_slice(v);
                        dv[vq] -= 1;
                        let mut ok = true;
                        for rr in 0..nv {
                            if (du[rr] & dv[rr]) != 0 {
                                ok = false;
                                break;
                            }
                            pr[rr] = du[rr] | dv[rr];
                        }
                        if ok {
                            let gi = pack_mon_hts(&pr[..nv], hts);
                            if gi >= 1 && gi <= d {
                                mask.flip(gi - 1);
                            }
                        }
                    }
                }
            }
            row[j] = mask;
        }
    })
}

#[inline(always)]
fn sk_unpack(idx: usize, hts: &[usize], offsets: &[usize], out: &mut [usize; 10]) {
    for r in 0..hts.len() {
        out[r] = (idx >> offsets[r]) & ((1usize << hts[r]) - 1);
    }
}

#[inline(always)]
fn sk_mul_u(a: &[usize; 10], b: &[usize; 10], offsets: &[usize], nv: usize) -> Option<usize> {
    let mut k = 0usize;
    for r in 0..nv {
        if (a[r] & b[r]) != 0 {
            return None;
        }
        k |= (a[r] | b[r]) << offsets[r];
    }
    Some(k)
}

#[inline(always)]
fn sk_eps_p(a: &[usize; 10], s: usize, r0: usize) -> bool {
    let mut eps = 1usize;
    for r in 0..s {
        if r != r0 {
            eps ^= a[2 * r] & 1;
        }
    }
    eps != 0
}

/// Constructs Skryabin Type-I deformed symplectic Lie algebra (`d = 2^n` when `s = nv/2` is even).
pub fn build_skryabin_type1_csr(hts: &[usize], var_i: usize) -> CsrAdjoint512 {
    let nv = hts.len();
    let s = nv / 2;
    let mut offsets = [0usize; 10];
    let mut acc_b = 0usize;
    for r in 0..nv {
        offsets[r] = acc_b;
        acc_b += hts[r];
    }
    let full_n = 1usize << acc_b;
    let d = if s % 2 == 1 { full_n - 1 } else { full_n };
    let r0 = var_i >> 1;
    let pi_i = var_i ^ 1;
    let max_vi = (1usize << hts[var_i]) - 1;

    CsrAdjoint512::from_row_fn(d, |ai, row| {
        let mut ca = [0usize; 10];
        let mut cb = [0usize; 10];
        sk_unpack(ai, hts, &offsets, &mut ca);
        let ea = sk_eps_p(&ca, s, r0);

        for bi in 0..d {
            if bi == ai {
                continue;
            }
            sk_unpack(bi, hts, &offsets, &mut cb);
            let eb = sk_eps_p(&cb, s, r0);
            let mut out = BitVec512::zero();

            for r in 0..s {
                let u = 2 * r;
                let v = 2 * r + 1;
                if ca[u] >= 1 && cb[v] >= 1 {
                    let mut da = ca;
                    let mut db = cb;
                    da[u] -= 1;
                    db[v] -= 1;
                    if let Some(k) = sk_mul_u(&da, &db, &offsets, nv) {
                        if k < d {
                            out.flip(k);
                        }
                    }
                }
                if ca[v] >= 1 && cb[u] >= 1 {
                    let mut da = ca;
                    let mut db = cb;
                    da[v] -= 1;
                    db[u] -= 1;
                    if let Some(k) = sk_mul_u(&da, &db, &offsets, nv) {
                        if k < d {
                            out.flip(k);
                        }
                    }
                }
            }
            if ea && cb[pi_i] >= 1 {
                let mut db = cb;
                db[pi_i] -= 1;
                if let Some(k1) = sk_mul_u(&ca, &db, &offsets, nv) {
                    if ((k1 >> offsets[var_i]) & max_vi) == 0 {
                        let k2 = k1 | (max_vi << offsets[var_i]);
                        if k2 < d {
                            out.flip(k2);
                        }
                    }
                }
            }
            if eb && ca[pi_i] >= 1 {
                let mut da = ca;
                da[pi_i] -= 1;
                if let Some(k1) = sk_mul_u(&cb, &da, &offsets, nv) {
                    if ((k1 >> offsets[var_i]) & max_vi) == 0 {
                        let k2 = k1 | (max_vi << offsets[var_i]);
                        if k2 < d {
                            out.flip(k2);
                        }
                    }
                }
            }
            row[bi] = out;
        }
    })
}

/// Constructs ordinary even-dimensional Contact `K(2m+1; heights)` (`m` odd => `d = 2^n` simple!).
pub fn build_contact_even_csr(hts: &[usize]) -> CsrAdjoint512 {
    let (n, _mons, raw) = build_contact_raw_256(hts);
    CsrAdjoint512::from_row_fn(n, |i, row| {
        for j in 0..n {
            if i != j {
                let r = raw[i * n + j];
                if !r.is_zero() {
                    let mut bv = BitVec512::zero();
                    bv.w[..4].copy_from_slice(&r.w);
                    row[j] = bv;
                }
            }
        }
    })
}

/// Constructs classical `sl_m(GF(2))` for odd `m in {5, 9, 17}` (`d = m^2 - 1`: centerless simple!).
pub fn build_classical_sl_odd_csr(m: usize) -> CsrAdjoint512 {
    assert!(m % 2 == 1 && m >= 3);
    let mut off_idx = vec![0usize; m * m];
    let mut pairs = Vec::new();
    for r in 0..m {
        for c in 0..m {
            if r != c {
                off_idx[r * m + c] = pairs.len();
                pairs.push((r, c));
            }
        }
    }
    let off_cnt = pairs.len();
    let d = m * m - 1;

    CsrAdjoint512::from_row_fn(d, |a, row| {
        for b in 0..d {
            if b == a {
                continue;
            }
            let mut out = BitVec512::zero();
            if a < off_cnt && b < off_cnt {
                let (r1, c1) = pairs[a];
                let (r2, c2) = pairs[b];
                if c1 == r2 && r1 != c2 {
                    out.flip(off_idx[r1 * m + c2]);
                }
                if c2 == r1 && r2 != c1 {
                    out.flip(off_idx[r2 * m + c1]);
                }
                if c1 == r2 && r1 == c2 {
                    let lo = r1.min(c1);
                    let hi = r1.max(c1);
                    for k in lo..hi {
                        out.flip(off_cnt + k);
                    }
                }
            } else if a < off_cnt && b >= off_cnt {
                let (r1, c1) = pairs[a];
                let k = b - off_cnt;
                let mut par = 0u8;
                if r1 == k || r1 == k + 1 {
                    par ^= 1;
                }
                if c1 == k || c1 == k + 1 {
                    par ^= 1;
                }
                if par != 0 {
                    out.flip(a);
                }
            } else if a >= off_cnt && b < off_cnt {
                let k = a - off_cnt;
                let (r2, c2) = pairs[b];
                let mut par = 0u8;
                if r2 == k || r2 == k + 1 {
                    par ^= 1;
                }
                if c2 == k || c2 == k + 1 {
                    par ^= 1;
                }
                if par != 0 {
                    out.flip(b);
                }
            }
            row[b] = out;
        }
    })
}

/// Independently constructs the simple Chevalley `D_n(GF(2))` (`pso_{2n}(GF(2))`) core
/// (`n in {4, 8, 16}`, `d = 2n^2 - n - 2 = 26, 118, 494`) directly from the `D_n` root system
/// `{\pm e_i \pm e_j : 1 <= i < j <= n}` plus `(n - 2)` Cartan coroots modulo the 1D center!
pub fn build_chevalley_dn_core_csr(n: usize) -> CsrAdjoint512 {
    assert!(n >= 4 && n % 2 == 0 && n <= 16);
    let mut roots: Vec<[i8; 16]> = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            for si in [1i8, -1i8] {
                for sj in [1i8, -1i8] {
                    let mut v = [0i8; 16];
                    v[i] = si;
                    v[j] = sj;
                    roots.push(v);
                }
            }
        }
    }
    let mut r2i = BTreeMap::new();
    for (idx, r) in roots.iter().enumerate() {
        r2i.insert(*r, idx);
    }
    let n_roots = roots.len();
    let h_dim = n - 2;
    let d = n_roots + h_dim;

    let vec_to_hcoords = |even_vec: &[u8; 16]| -> BitVec512 {
        let mut c = [0u8; 16];
        let mut cur = 0u8;
        for k in 0..(n - 1) {
            cur ^= even_vec[k];
            c[k] = cur;
        }
        if c[n - 2] != 0 {
            let mut k = 0usize;
            while k < n - 2 {
                c[k] ^= 1;
                k += 2;
            }
            c[n - 2] = 0;
        }
        let mut out = BitVec512::zero();
        for k in 0..h_dim {
            if c[k] != 0 {
                out.set(n_roots + k);
            }
        }
        out
    };

    CsrAdjoint512::from_row_fn(d, |a, row| {
        if a < n_roots {
            let ra = &roots[a];
            for b in 0..n_roots {
                if b == a {
                    continue;
                }
                let rb = &roots[b];
                let mut s = [0i8; 16];
                let mut all_z = true;
                for k in 0..n {
                    s[k] = ra[k] + rb[k];
                    if s[k] != 0 {
                        all_z = false;
                    }
                }
                if all_z {
                    let mut ev = [0u8; 16];
                    for k in 0..n {
                        ev[k] = if ra[k] != 0 { 1 } else { 0 };
                    }
                    row[b] = vec_to_hcoords(&ev);
                } else if let Some(&ridx) = r2i.get(&s) {
                    row[b] = BitVec512::unit(ridx);
                }
            }
            for k in 0..h_dim {
                if ((ra[k].unsigned_abs() + ra[k + 1].unsigned_abs()) & 1) != 0 {
                    row[n_roots + k] = BitVec512::unit(a);
                }
            }
        } else {
            let k = a - n_roots;
            for b in 0..n_roots {
                let rb = &roots[b];
                if ((rb[k].unsigned_abs() + rb[k + 1].unsigned_abs()) & 1) != 0 {
                    row[b] = BitVec512::unit(b);
                }
            }
        }
    })
}

/// Constructs `Res_{GF(4)/GF(2)}(L (x) GF(4))` (`2d_0`-dimensional simple `GF(2)`-Lie algebra with
/// `CentroidDim = 2`) from any central-simple `GF(2)`-Lie algebra `base_csr` (`d_0 <= 255`),
/// reproducing Stage 14A's `Leavitt_F4_Double_*` and `Res_GF4_CarryDiag_*` `d = 510` families:
/// `[e_a, e_b] = [e_a, e_b]_L`, `[e_a, w e_b] = w [e_a, e_b]_L`, `[w e_a, w e_b] = (1 + w)[e_a, e_b]_L`.
pub fn build_gf4_scalar_restriction_csr(base_csr: &CsrAdjoint512) -> CsrAdjoint512 {
    let d0 = base_csr.d;
    assert!(d0 <= 255);
    let d_tot = 2 * d0;
    let nw0 = (d0 + 63) >> 6;
    CsrAdjoint512::from_row_fn(d_tot, |x, row| {
        let a = if x < d0 { x } else { x - d0 };
        let s = base_csr.row_ptr[a] as usize;
        let e = base_csr.row_ptr[a + 1] as usize;
        for idx in s..e {
            let b = base_csr.col_idx[idx] as usize;
            let v = base_csr.col_val[idx];
            let mut sh = BitVec512::zero();
            for w in 0..nw0 {
                let mut mw = v.w[w];
                while mw != 0 {
                    let tz = mw.trailing_zeros() as usize;
                    mw &= mw - 1;
                    sh.set(d0 + (w << 6) + tz);
                }
            }
            if x < d0 {
                row[b] = v;
                row[d0 + b] = sh;
            } else {
                row[b] = sh;
                let mut sum = v;
                sum.xor_assign(&sh);
                row[d0 + b] = sum;
            }
        }
    })
}

/// Constructs `Kawasumi_Kap2(8)` (`d = 255` on `(Z/2Z)^8 \ {0}`) for `Leavitt_F4_Double_Kap2(8)_d510`.
pub fn build_kap2_8_csr() -> CsrAdjoint512 {
    let d = 255usize;
    CsrAdjoint512::from_row_fn(d, |i, row| {
        let g = i + 1;
        for j in 0..d {
            if i != j {
                let h = j + 1;
                if symp_bits(g, h, 4) != 0 {
                    row[j] = BitVec512::unit((g ^ h) - 1);
                }
            }
        }
    })
}

/// Constructs `W(1; 8)'` (`d = 255` Zassenhaus derived simple core) for `Leavitt_F4_Double_W1_prime(8)_d510`.
pub fn build_w1_prime_8_csr() -> CsrAdjoint512 {
    let d = 255usize;
    CsrAdjoint512::from_row_fn(d, |a, row| {
        for b in 0..d {
            if a == b {
                continue;
            }
            // `[x^{(a)} d, x^{(b)} d] = (binom(a+b-1, a) + binom(a+b-1, b)) x^{(a+b-1)} d`
            if a + b >= 1 && a + b - 1 < d {
                let n_comb = a + b - 1;
                // Delegate GF(2) Lucas parity to canonical char2-kernel primitive.
                let c1 = char2_kernel::hasse_schmidt::lucas_binom_mod2_u64(n_comb as u64, a as u64);
                let c2 = char2_kernel::hasse_schmidt::lucas_binom_mod2_u64(n_comb as u64, b as u64);
                if (c1 ^ c2) != 0 {
                    row[b] = BitVec512::unit(n_comb);
                }
            }
        }
    })
}

// ============================================================================
// SECTION 5: ATOMIC JSON / JSONL WRITER & FULL STAGE 15D CENSUS ORCHESTRATION
// ============================================================================

fn atomic_write_ascii_file(target: &Path, content: &str) -> io::Result<()> {
    for (idx, b) in content.bytes().enumerate() {
        if !(b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b)) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Non-7-bit-ASCII byte 0x{:02X} at offset {}", b, idx),
            ));
        }
    }
    if let Some(parent) = target.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = target.with_extension("tmp_stage15d");
    {
        let mut fh = File::create(&tmp)?;
        fh.write_all(content.as_bytes())?;
        fh.sync_all()?;
    }
    fs::rename(&tmp, target)?;
    Ok(())
}

fn fmt_arr8(a: &[usize; 8]) -> String {
    format!(
        "[{}, {}, {}, {}, {}, {}, {}, {}]",
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]
    )
}

fn fmt_arr5(a: &[usize; 5]) -> String {
    format!("[{}, {}, {}, {}, {}]", a[0], a[1], a[2], a[3], a[4])
}

/// Runs the complete Stage 15D audit and writes both output catalogs into `discoveries/`.
pub fn run_audit_desuperized_lie() -> io::Result<()> {
    run_audit_desuperized_lie_with_dir(Path::new("discoveries"))
}

/// Runs the complete Stage 15D audit into a caller-supplied output directory.
pub fn run_audit_desuperized_lie_with_dir(out_dir: &Path) -> io::Result<()> {
    let t0 = Instant::now();
    eprintln!("========================================================================");
    eprintln!(" Stage 15D: Forgetful Z/2Z-Desuperization 27-Invariant Census (d <= 510)");
    eprintln!("========================================================================");

    let mut simple_desups: Vec<CertifiedAlgebra512> = Vec::with_capacity(30);
    let mut quarantined_desups: Vec<(CertifiedAlgebra512, String)> = Vec::with_capacity(8);

    // --- A1. KapLS_2(2s)^u (`30D, 126D, 510D`) ---
    for &(nm, st, s, url) in &[
        ("KapLS_2(4)^u", "Stage13", 2usize, "https://celebratio.org/Kaplansky_I/article/211/"),
        ("KapLS_2(6)^u", "Stage14B", 3usize, "https://celebratio.org/Kaplansky_I/article/211/"),
        ("KapLS_2(8)^u", "Stage15A", 4usize, "https://arxiv.org/html/2611.34896v1"),
    ] {
        let (d0, d1, csr) = build_kapls2_desup_csr(s);
        let c = certify_csr_512(nm, "Desup_KapLS2", st, url, d0, d1, &csr, true);
        assert!(c.is_simple && c.jacobi_error_count == 0);
        let sg = c.sig.as_ref().unwrap();
        eprintln!(
            "  [Simple Desup] {:30} ({}|{} = {:3}D) jac_chk={:9} err=0 Der={:3} 2Cl={:3}",
            c.name, d0, d1, c.d, c.jacobi_triples_checked, sg.der_dim, sg.two_closure_dim
        );
        simple_desups.push(c);
    }

    // --- A2. K'(5|1; (1,1,1,1,m|1))^u (`62D, 126D, 254D, 510D`) ---
    for &(nm, st, m_ht, exp_nzt, url) in &[
        ("K'(5|1;1^5)^u", "Stage13", 1usize, 216usize, "https://arxiv.org/pdf/1510.07255"),
        ("K'(5|1;(1,1,1,1,2|1))^u", "Stage14B", 2usize, 702usize, "https://arxiv.org/pdf/1510.07255"),
        ("K'(5|1;(1,1,1,1,3|1))^u", "Stage15A", 3usize, 2160usize, "https://arxiv.org/pdf/1510.07255"),
        ("K'(5|1;(1,1,1,1,4|1))^u", "Stage15A", 4usize, 6534usize, "https://arxiv.org/pdf/1510.07255"),
    ] {
        let (d0, d1, nzt, csr) = build_k51_coadj_desup_csr(m_ht);
        assert_eq!(nzt, exp_nzt);
        let c = certify_csr_512(nm, "Desup_Contact_K5_1", st, url, d0, d1, &csr, true);
        assert!(c.is_simple && c.jacobi_error_count == 0);
        let sg = c.sig.as_ref().unwrap();
        eprintln!(
            "  [Simple Desup] {:30} ({}|{} = {:3}D) jac_chk={:9} err=0 Der={:3} 2Cl={:3}",
            c.name, d0, d1, c.d, c.jacobi_triples_checked, sg.der_dim, sg.two_closure_dim
        );
        simple_desups.push(c);
    }

    // --- A3. sl(2^k|1)^u (`24D, 80D, 288D`) ---
    for &(nm, st, n, url) in &[
        ("sl(4|1)^u", "Stage13", 4usize, "https://arxiv.org/pdf/1407.1695"),
        ("sl(8|1)^u", "Stage14B", 8usize, "https://arxiv.org/pdf/1407.1695"),
        ("sl(16|1)^u", "Stage15A", 16usize, "https://arxiv.org/pdf/1407.1695"),
    ] {
        let (d0, d1, csr) = build_sl_n_1_desup_csr(n);
        let c = certify_csr_512(nm, "Desup_Classical_SL", st, url, d0, d1, &csr, true);
        assert!(c.is_simple && c.jacobi_error_count == 0);
        let sg = c.sig.as_ref().unwrap();
        eprintln!(
            "  [Simple Desup] {:30} ({}|{} = {:3}D) jac_chk={:9} err=0 Der={:3} 2Cl={:3}",
            c.name, d0, d1, c.d, c.jacobi_triples_checked, sg.der_dim, sg.two_closure_dim
        );
        simple_desups.push(c);
    }

    // --- A4. ppe'(2^k)^u (`26D, 118D, 494D`) ---
    for &(nm, st, n, url) in &[
        ("ppe'(4)^u", "Stage13", 4usize, "https://arxiv.org/abs/1307.1858"),
        ("ppe'(8)^u", "Stage14B", 8usize, "https://arxiv.org/abs/1307.1858"),
        ("ppe'(16)^u", "Stage15A", 16usize, "https://arxiv.org/abs/1307.1858"),
    ] {
        let (d0, d1, csr) = build_ppe_desup_csr(n);
        let c = certify_csr_512(nm, "Desup_Periplectic_PPE", st, url, d0, d1, &csr, true);
        assert!(c.is_simple && c.jacobi_error_count == 0);
        let sg = c.sig.as_ref().unwrap();
        eprintln!(
            "  [Simple Desup] {:30} ({}|{} = {:3}D) jac_chk={:9} err=0 Der={:3} 2Cl={:3}",
            c.name, d0, d1, c.d, c.jacobi_triples_checked, sg.der_dim, sg.two_closure_dim
        );
        simple_desups.push(c);
    }

    // --- A5. All 11 H''_Pi(2a|2b; ...)^u (`30D, 62D, 126D, 254D`) ---
    let h_specs: &[(&str, &str, &[usize], &[usize])] = &[
        ("H''_Pi(2|2;(1,2|1,1))^u", "Stage13", &[1, 1, 1, 2], &[0, 1]),
        ("H''_Pi(4|2;1^6)^u", "Stage13", &[1, 1, 1, 1, 1, 1], &[4, 5]),
        ("H''_Pi(4|2;(1,1,1,2|1,1))^u", "Stage14B", &[1, 1, 1, 2, 1, 1], &[4, 5]),
        ("H''_Pi(2|4;(1,2|1,1,1,1))^u", "Stage14B", &[1, 2, 1, 1, 1, 1], &[2, 3, 4, 5]),
        ("H''_Pi(6|2;1^8)^u", "Stage15A", &[1, 1, 1, 1, 1, 1, 1, 1], &[6, 7]),
        ("H''_Pi(4|4;1^8)^u", "Stage15A", &[1, 1, 1, 1, 1, 1, 1, 1], &[4, 5, 6, 7]),
        ("H''_Pi(2|6;1^8)^u", "Stage15A", &[1, 1, 1, 1, 1, 1, 1, 1], &[2, 3, 4, 5, 6, 7]),
        ("H''_Pi(4|2;(1,1,1,3|1,1))^u", "Stage15A", &[1, 1, 1, 3, 1, 1], &[4, 5]),
        ("H''_Pi(4|2;(1,1,2,2|1,1))^u", "Stage15A", &[1, 1, 2, 2, 1, 1], &[4, 5]),
        ("H''_Pi(2|4;(1,3|1,1,1,1))^u", "Stage15A", &[1, 3, 1, 1, 1, 1], &[2, 3, 4, 5]),
        ("H''_Pi(2|4;(2,2|1,1,1,1))^u", "Stage15A", &[2, 2, 1, 1, 1, 1], &[2, 3, 4, 5]),
    ];
    for &(nm, st, hts, ov) in h_specs {
        let (d0, d1, csr) = build_h_z2_desup_csr(hts, ov);
        let c = certify_csr_512(
            nm,
            "Desup_Hamiltonian_H_Pi",
            st,
            "https://sigma-journal.com/2020/089/",
            d0,
            d1,
            &csr,
            true,
        );
        assert!(c.is_simple && c.jacobi_error_count == 0);
        let sg = c.sig.as_ref().unwrap();
        eprintln!(
            "  [Simple Desup] {:30} ({}|{} = {:3}D) jac_chk={:9} err=0 Der={:3} 2Cl={:3}",
            c.name, d0, d1, c.d, c.jacobi_triples_checked, sg.der_dim, sg.two_closure_dim
        );
        simple_desups.push(c);
    }

    // --- A6. All 6 K(2m+1|2k; ...)^u (`128D` and `256D`) ---
    let kz_specs: &[(&str, &str, &[usize], &[usize])] = &[
        ("K(5|2;1^7)^u", "Stage14B", &[1, 1, 1, 1, 1, 1, 1], &[0, 1]),
        ("K(3|4;1^7)^u", "Stage14B", &[1, 1, 1, 1, 1, 1, 1], &[0, 1, 2, 3]),
        ("K(1|6;1^7)^u", "Stage14B", &[1, 1, 1, 1, 1, 1, 1], &[0, 1, 2, 3, 4, 5]),
        ("K(5|2;1^6,2)^u", "Stage15A", &[1, 1, 1, 1, 1, 1, 2], &[4, 5]),
        ("K(3|4;1^6,2)^u", "Stage15A", &[1, 1, 1, 1, 1, 1, 2], &[2, 3, 4, 5]),
        ("K(1|6;1^6,2)^u", "Stage15A", &[1, 1, 1, 1, 1, 1, 2], &[0, 1, 2, 3, 4, 5]),
    ];
    for &(nm, st, hts, ov) in kz_specs {
        let (d0, d1, csr) = build_contact_z2_desup_csr(hts, ov);
        let c = certify_csr_512(
            nm,
            "Desup_Contact_Z2",
            st,
            "https://www.worldscientific.com/doi/10.1142/S1402925110000854",
            d0,
            d1,
            &csr,
            true,
        );
        assert!(c.is_simple && c.jacobi_error_count == 0);
        let sg = c.sig.as_ref().unwrap();
        eprintln!(
            "  [Simple Desup] {:30} ({}|{} = {:3}D) jac_chk={:9} err=0 Der={:3} 2Cl={:3}",
            c.name, d0, d1, c.d, c.jacobi_triples_checked, sg.der_dim, sg.two_closure_dim
        );
        simple_desups.push(c);
    }

    assert_eq!(simple_desups.len(), 30);

    // --- B. All 8 Quarantined Non-Simple Desuperizations (`5D..508D`) ---
    {
        let (d0, d1, csr_oo) = build_oo_1_2_desup_csr();
        let c = certify_csr_512(
            "oo'_{I Pi}(1|2)^u",
            "Quarantine_OrthoOrthogonal",
            "Stage13",
            "https://arxiv.org/pdf/1407.1695",
            d0,
            d1,
            &csr_oo,
            true,
        );
        assert!(!c.is_simple && c.jacobi_error_count == 0 && c.derived_dim == 3);
        quarantined_desups.push((
            c,
            "Non-perfect ortho-orthogonal benchmark: Z(g^u)=0, [g^u, g^u]=3 < 5".to_string(),
        ));
    }

    let queer_specs: Vec<(&str, &str, &str, CsrAdjoint512)> = vec![
        (
            "q(psl_3(F_2))^u",
            "Stage13",
            "https://arxiv.org/pdf/1407.1695",
            build_psl_core_csr(3),
        ),
        (
            "q(psl_4(F_2))^u",
            "Stage13",
            "https://arxiv.org/pdf/1407.1695",
            build_psl_core_csr(4),
        ),
        (
            "q(K'(5;1^5))^u",
            "Stage13",
            "https://arxiv.org/pdf/2102.11653",
            {
                let (nr, _m, raw) = build_contact_raw_256(&[1, 1, 1, 1, 1]);
                let d0 = nr - 1;
                let md = BitVec256::low_mask(d0);
                CsrAdjoint512::from_row_fn(d0, |i, row| {
                    for j in 0..d0 {
                        if i != j {
                            let mut v = raw[i * nr + j];
                            v.bitand_assign(&md);
                            let mut bv = BitVec512::zero();
                            bv.w[0] = v.w[0];
                            row[j] = bv;
                        }
                    }
                })
            },
        ),
        (
            "q(H''_Pi(6;1^6))^u",
            "Stage14B",
            "https://arxiv.org/pdf/2102.11653",
            build_h_double_prime_csr(&[1, 1, 1, 1, 1, 1]),
        ),
        (
            "q(psl_8(F_2))^u",
            "Stage14B",
            "https://arxiv.org/pdf/2102.11653",
            build_psl_core_csr(8),
        ),
        (
            "q(H''_Pi(8;1^8))^u",
            "Stage15A",
            "https://arxiv.org/pdf/2102.11653",
            build_h_double_prime_csr(&[1, 1, 1, 1, 1, 1, 1, 1]),
        ),
        (
            "q(psl_16(F_2))^u",
            "Stage15A",
            "https://arxiv.org/pdf/2102.11653",
            build_psl_core_csr(16),
        ),
    ];

    for (nm, st, url, base_csr) in queer_specs {
        let (d0, d1, q_csr) = build_queer_desup_csr(&base_csr);
        let c = certify_csr_512(nm, "Quarantine_Queerification", st, url, d0, d1, &q_csr, true);
        assert!(
            !c.is_simple
                && c.jacobi_error_count == 0
                && c.center_dim == 0
                && c.derived_dim == c.d
                && c.end_dim == 2
                && c.min_ideal_dim == d0
        );
        eprintln!(
            "  [Quarantined]  {:30} ({}|{} = {:3}D) jac_chk={:9} err=0 Z=0 [g,g]={} End=2 ideal={}D",
            c.name, d0, d1, c.d, c.jacobi_triples_checked, c.derived_dim, c.min_ideal_dim
        );
        let reason = format!(
            "Queerification L (x) GF(2)[eps]/(eps^2): centerless perfect (Z=0, [g,g]={}), End_g(g)=2, {}D abelian diagonal ideal span{{e_a + f_a}}",
            c.d, d0
        );
        quarantined_desups.push((c, reason));
    }

    // --- C. Ordinary Even-Dimensional Simple `GF(2)`-Lie Comparison Suite (`d = 24..510`) ---
    let mut ord_certs: Vec<CertifiedAlgebra512> = Vec::new();
    let mut in_prior_258: BTreeMap<CanonicalSignature512, Vec<String>> = BTreeMap::new();

    // C1. Kap_1(5..9) (`30, 62, 126, 254, 510`)
    for &(nm, st, nb, in_258) in &[
        ("Kap_1(5)_d30", "Ordinary_Expanded_d30", 5usize, false),
        ("Kap_1(6)_d62", "Ordinary_Census_Stage13F", 6usize, true),
        ("Kap_1(7)_d126", "Ordinary_Census_Stage13F", 7usize, true),
        ("Kap_1(8)_d254", "Ordinary_Census_Stage13F", 8usize, true),
        ("Kap_1(9)_d510", "Ordinary_Census_Stage14A", 9usize, true),
    ] {
        let csr = build_kap1_csr(nb);
        let d = csr.d;
        let c = certify_csr_512(
            nm,
            "Kaplansky_Kap1",
            st,
            "https://celebratio.org/Kaplansky_I/article/211/",
            d,
            0,
            &csr,
            false,
        );
        if in_258 {
            in_prior_258
                .entry(c.sig.clone().unwrap())
                .or_default()
                .push(c.name.clone());
        }
        ord_certs.push(c);
    }

    // C2. H''_Pi across all height partitions at d = 30, 62, 126, 254, 510
    let ord_h: &[(&str, &str, &[usize], bool)] = &[
        ("H''_Pi(4;1,1,1,2)_d30", "Ordinary_Expanded_d30", &[1, 1, 1, 2], false),
        ("H''_Pi(2;2,3)_d30", "Ordinary_Expanded_d30", &[2, 3], false),
        ("H''_Pi(2;1,4)_d30", "Ordinary_Expanded_d30", &[1, 4], false),
        ("H''_Pi(6;1^6)_d62", "Ordinary_Expanded_d62", &[1, 1, 1, 1, 1, 1], false),
        ("H''_Pi(4;1,1,1,3)_d62", "Ordinary_Census_Stage13F", &[1, 1, 1, 3], true),
        ("H''_Pi(4;1,1,2,2)_d62", "Ordinary_Census_Stage13F", &[1, 1, 2, 2], true),
        ("H''_Pi(4;1,2,1,2)_d62", "Ordinary_Census_Stage13F", &[1, 2, 1, 2], true),
        ("H''_Pi(6;1^5,2)_d126", "Ordinary_Census_Stage13F", &[1, 1, 1, 1, 1, 2], true),
        ("H''_Pi(4;1,1,1,4)_d126", "Ordinary_Expanded_d126", &[1, 1, 1, 4], false),
        ("H''_Pi(4;1,1,2,3)_d126", "Ordinary_Expanded_d126", &[1, 1, 2, 3], false),
        ("H''_Pi(4;1,2,1,3)_d126", "Ordinary_Expanded_d126", &[1, 2, 1, 3], false),
        ("H''_Pi(4;1,2,2,2)_d126", "Ordinary_Expanded_d126", &[1, 2, 2, 2], false),
        ("H''_Pi(8;1^8)_d254", "Ordinary_Census_Stage13F", &[1, 1, 1, 1, 1, 1, 1, 1], true),
        ("H''_Pi(6;1^5,3)_d254", "Ordinary_Census_Stage13F", &[1, 1, 1, 1, 1, 3], true),
        ("H''_Pi(6;1^4,2,2)_d254", "Ordinary_Census_Stage13F", &[1, 1, 1, 1, 2, 2], true),
        ("H''_Pi(6;1,1,1,2,1,2)_d254", "Ordinary_Census_Stage13F", &[1, 1, 1, 2, 1, 2], true),
        ("H''_Pi(6;1^5,4)_d510", "Ordinary_Expanded_d510", &[1, 1, 1, 1, 1, 4], false),
        ("H''_Pi(6;1^4,2,3)_d510", "Ordinary_Expanded_d510", &[1, 1, 1, 1, 2, 3], false),
        ("H''_Pi(6;1,1,1,2,1,3)_d510", "Ordinary_Expanded_d510", &[1, 1, 1, 2, 1, 3], false),
        ("H''_Pi(6;1,1,1,2,2,2)_d510", "Ordinary_Expanded_d510", &[1, 1, 1, 2, 2, 2], false),
        ("H''_Pi(6;1,2,1,2,1,2)_d510", "Ordinary_Expanded_d510", &[1, 2, 1, 2, 1, 2], false),
        ("H''_Pi(8;1^7,2)_d510", "Ordinary_Expanded_d510", &[1, 1, 1, 1, 1, 1, 1, 2], false),
    ];
    for &(nm, st, hts, in_258) in ord_h {
        let csr = build_h_double_prime_csr(hts);
        let d = csr.d;
        let c = certify_csr_512(
            nm,
            "Hamiltonian_H_DoublePrime",
            st,
            "https://arxiv.org/html/1510.02289v1",
            d,
            0,
            &csr,
            false,
        );
        if in_258 {
            in_prior_258
                .entry(c.sig.clone().unwrap())
                .or_default()
                .push(c.name.clone());
        }
        ord_certs.push(c);
    }

    // C3. Skryabin Type-I even cores (`d = 64, 128, 256`)
    let sk_specs: &[(&str, &str, &[usize], usize, bool)] = &[
        ("Skryabin_H4_TypeI(1,1;2,2)_v0_d64", "Ordinary_Census_Stage13F", &[1, 1, 2, 2], 0, true),
        ("Skryabin_H4_TypeI(1,1;2,2)_v2_d64", "Ordinary_Census_Stage13F", &[1, 1, 2, 2], 2, true),
        ("Skryabin_H4_TypeI(1,1;1,4)_v0_d128", "Ordinary_Expanded_d128", &[1, 1, 1, 4], 0, false),
        ("Skryabin_H4_TypeI(1,1;2,3)_v0_d128", "Ordinary_Expanded_d128", &[1, 1, 2, 3], 0, false),
        ("Skryabin_H4_TypeI(1,2;1,3)_v0_d128", "Ordinary_Expanded_d128", &[1, 2, 1, 3], 0, false),
        ("Skryabin_H4_TypeI(1,2;2,2)_v0_d128", "Ordinary_Expanded_d128", &[1, 2, 2, 2], 0, false),
        ("Skryabin_H8_TypeI(1^8)_d256", "Ordinary_Census_Stage13F", &[1, 1, 1, 1, 1, 1, 1, 1], 0, true),
        ("Skryabin_H4_TypeI(1,1;1,5)_v0_d256", "Ordinary_Expanded_d256", &[1, 1, 1, 5], 0, false),
        ("Skryabin_H4_TypeI(1,1;2,4)_v0_d256", "Ordinary_Expanded_d256", &[1, 1, 2, 4], 0, false),
        ("Skryabin_H4_TypeI(1,1;3,3)_v0_d256", "Ordinary_Expanded_d256", &[1, 1, 3, 3], 0, false),
    ];
    for &(nm, st, hts, vi, in_258) in sk_specs {
        let csr = build_skryabin_type1_csr(hts, vi);
        let d = csr.d;
        let c = certify_csr_512(
            nm,
            "Skryabin_TypeI",
            st,
            "https://arxiv.org/abs/1906.11496",
            d,
            0,
            &csr,
            false,
        );
        if in_258 {
            in_prior_258
                .entry(c.sig.clone().unwrap())
                .or_default()
                .push(c.name.clone());
        }
        ord_certs.push(c);
    }

    // C4. Even-dimensional Contact K(7; h) & K(3; h) (`d = 128, 256`)
    let kc_specs: &[(&str, &str, &[usize])] = &[
        ("Contact_K(7;1^7)_d128", "Ordinary_Expanded_d128", &[1, 1, 1, 1, 1, 1, 1]),
        ("Contact_K(3;1,1,5)_d128", "Ordinary_Expanded_d128", &[1, 1, 5]),
        ("Contact_K(7;1^6,2)_d256", "Ordinary_Expanded_d256", &[1, 1, 1, 1, 1, 1, 2]),
        ("Contact_K(7;1^5,2,1)_d256", "Ordinary_Expanded_d256", &[1, 1, 1, 1, 1, 2, 1]),
        ("Contact_K(3;1,1,6)_d256", "Ordinary_Expanded_d256", &[1, 1, 6]),
    ];
    for &(nm, st, hts) in kc_specs {
        let csr = build_contact_even_csr(hts);
        let d = csr.d;
        let c = certify_csr_512(
            nm,
            "Contact_K_Even",
            st,
            "https://www.worldscientific.com/doi/10.1142/S1402925110000854",
            d,
            0,
            &csr,
            false,
        );
        ord_certs.push(c);
    }

    // C5. Independent Classical Chevalley `sl_{2^k+1}(GF(2))` & `D_{2^k}(GF(2))` (`pso_{2^{k+1}}`)
    for &(nm, m) in &[
        ("Classical_sl_5(F_2)_d24", 5usize),
        ("Classical_sl_9(F_2)_d80", 9usize),
        ("Classical_sl_17(F_2)_d288", 17usize),
    ] {
        let csr = build_classical_sl_odd_csr(m);
        let d = csr.d;
        let c = certify_csr_512(
            nm,
            "Classical_Chevalley_A",
            "Ordinary_Classical_Chevalley",
            "https://arxiv.org/pdf/1407.1695",
            d,
            0,
            &csr,
            false,
        );
        ord_certs.push(c);
    }
    for &(nm, n) in &[
        ("Classical_pso_8(F_2)_d26", 4usize),
        ("Classical_pso_16(F_2)_d118", 8usize),
        ("Classical_pso_32(F_2)_d494", 16usize),
    ] {
        let csr = build_chevalley_dn_core_csr(n);
        let d = csr.d;
        let c = certify_csr_512(
            nm,
            "Classical_Chevalley_D",
            "Ordinary_Classical_Chevalley",
            "https://arxiv.org/abs/1307.1858",
            d,
            0,
            &csr,
            false,
        );
        ord_certs.push(c);
    }

    // C6. Stage 14A non-central `d = 510` procedural classes (`CentroidDim = 2`)
    for (nm, base_255) in [
        ("Leavitt_F4_Double_Kap2(8)_d510", build_kap2_8_csr()),
        ("Leavitt_F4_Double_W1_prime(8)_d510", build_w1_prime_8_csr()),
    ] {
        let csr = build_gf4_scalar_restriction_csr(&base_255);
        let c = certify_csr_512(
            nm,
            "Leavitt_F4_Doubled",
            "Ordinary_Census_Stage14A",
            "https://arxiv.org/html/2611.34409v1",
            510,
            0,
            &csr,
            false,
        );
        in_prior_258
            .entry(c.sig.clone().unwrap())
            .or_default()
            .push(c.name.clone());
        ord_certs.push(c);
    }

    // --- D. Cross-Deduplication & Isomorphism Synthesis ---
    let mut ord_by_sig: BTreeMap<CanonicalSignature512, Vec<String>> = BTreeMap::new();
    for oc in &ord_certs {
        if let Some(ref s) = oc.sig {
            ord_by_sig.entry(s.clone()).or_default().push(oc.name.clone());
        }
    }

    let mut desup_groups: BTreeMap<CanonicalSignature512, Vec<CertifiedAlgebra512>> =
        BTreeMap::new();
    for sd in &simple_desups {
        desup_groups
            .entry(sd.sig.clone().unwrap())
            .or_default()
            .push(sd.clone());
    }

    let distinct_classes = desup_groups.len();
    let matched_in_258 = desup_groups
        .keys()
        .filter(|s| in_prior_258.contains_key(*s))
        .count();
    let net_new_to_258 = distinct_classes - matched_in_258;
    assert_eq!(distinct_classes, 18);
    assert_eq!(matched_in_258, 6);
    assert_eq!(net_new_to_258, 12);

    let simple_jac_triples: u64 = simple_desups.iter().map(|c| c.jacobi_triples_checked).sum();
    let quar_jac_triples: u64 = quarantined_desups
        .iter()
        .map(|(c, _)| c.jacobi_triples_checked)
        .sum();
    let total_jac_triples = simple_jac_triples + quar_jac_triples;

    // --- E. Serialize `stage15d_desuperized_simple_lie_census.json` & JSONL ---
    let mut json = String::with_capacity(131072);
    json.push_str("{\n");
    json.push_str("  \"schema_version\": \"stage15d_desuperized_simple_lie_census_v1\",\n");
    json.push_str("  \"stage\": \"Stage 15D -- Forgetful Z/2Z-Desuperization 27-Invariant Census & Ordinary GF(2)-Lie Cross-Deduplication (d = 15..511)\",\n");
    json.push_str("  \"certified_date\": \"2026-11-28\",\n");
    json.push_str("  \"characteristic\": 2,\n");
    json.push_str("  \"base_field\": \"GF(2)\",\n");
    json.push_str("  \"bitboard_width_bits\": 512,\n");
    json.push_str("  \"rss_budget_mb\": 64,\n");
    json.push_str("  \"references\": [\n");
    for (ri, &(cit, url)) in [
        ("Sofiane Bouarroudj, Alexei Lebedev, Dimitry Leites, Irina Shchepochkina (2018), Classification of simple Lie superalgebras in characteristic 2", "https://arxiv.org/pdf/1407.1695"),
        ("Sofiane Bouarroudj, Pavel Grozman, Alexei Lebedev, Dimitry Leites, Irina Shchepochkina (2020), Simple vectorial Lie algebras in characteristic 2 and their superizations, SIGMA 16:089", "https://sigma-journal.com/2020/089/"),
        ("Sofiane Bouarroudj, Pavel Grozman, Alexei Lebedev, Dimitry Leites, Appendix by Andrey Krutov (2023), Derivations and central extensions of symmetric modular Lie algebras and superalgebras", "https://arxiv.org/abs/1307.1858"),
        ("Andrey Krutov, Alexei Lebedev, Dimitry Leites, Irina Shchepochkina (2022), Nondegenerate invariant symmetric bilinear forms on simple Lie superalgebras in characteristic 2", "https://arxiv.org/pdf/2102.11653"),
        ("Sofiane Bouarroudj, Alexei Lebedev, Dimitry Leites, Irina Shchepochkina (2015), Lie algebra deformations in characteristic 2", "https://arxiv.org/html/1301.2781v4"),
        ("Alexei Lebedev (2010), Analogs of the orthogonal, Hamiltonian, Poisson, and contact Lie superalgebras in characteristic 2, J. Nonlinear Math. Phys. 17", "https://www.worldscientific.com/doi/10.1142/S1402925110000854"),
        ("Tara Brough, Bettina Eick (2015), Graded Lie algebras of Cartan type in characteristic 2", "https://arxiv.org/html/1510.02289v1"),
        ("Serge Skryabin (2019), The normal shapes of symplectic and contact forms over algebras of divided powers", "https://arxiv.org/abs/1906.11496"),
        ("Irving Kaplansky (1982), Some simple Lie algebras of characteristic 2, Lecture Notes in Math. 933", "https://celebratio.org/Kaplansky_I/article/211/"),
        ("Kotaro Kawasumi (2026), Weakly pointed fusion Pi-supercategories over fields of characteristic not two", "https://arxiv.org/html/2611.34896v1"),
        ("Alfonso Di Bartolo, Francesco Paolo Di Fatta, Gianmarco La Rosa (2026), Galois scalar extension of simple Lie algebras", "https://arxiv.org/html/2611.34409v1"),
    ].iter().enumerate() {
        let comma = if ri + 1 == 11 { "" } else { "," };
        json.push_str(&format!(
            "    {{\n      \"citation\": \"{}\",\n      \"url\": \"{}\"\n    }}{}\n",
            cit, url, comma
        ));
    }
    json.push_str("  ],\n");
    json.push_str("  \"summary_counts\": {\n");
    json.push_str("    \"total_superalgebras_audited_stages_13_14b_15a\": 38,\n");
    json.push_str("    \"non_queer_simple_desuperizations_count\": 30,\n");
    json.push_str("    \"quarantined_non_simple_desuperizations_count\": 8,\n");
    json.push_str(&format!(
        "    \"total_jacobi_triples_verified_zero_errors\": {},\n",
        total_jac_triples
    ));
    json.push_str(&format!(
        "    \"simple_desup_jacobi_triples_verified\": {},\n",
        simple_jac_triples
    ));
    json.push_str(&format!(
        "    \"quarantined_desup_jacobi_triples_verified\": {},\n",
        quar_jac_triples
    ));
    json.push_str(&format!(
        "    \"distinct_gl_classes_among_30_simple_desuperizations\": {},\n",
        distinct_classes
    ));
    json.push_str(&format!(
        "    \"internal_multi_superization_collapses\": {},\n",
        30 - distinct_classes
    ));
    json.push_str(&format!(
        "    \"matched_in_prior_258_char2_lie_hunter_census\": {},\n",
        matched_in_258
    ));
    json.push_str(&format!(
        "    \"net_new_classes_added_to_prior_258_census\": {},\n",
        net_new_to_258
    ));
    json.push_str(&format!(
        "    \"updated_char2_lie_hunter_ordinary_simple_census_total\": {},\n",
        258 + net_new_to_258
    ));
    json.push_str("    \"classes_outside_chevalley_cartan_kaplansky_blls_universe\": 0\n");
    json.push_str("  },\n");
    json.push_str("  \"deduplicated_desuperization_classes_18\": [\n");

    let mut jsonl = String::with_capacity(24576);
    for (qc, reason) in &quarantined_desups {
        jsonl.push_str(&format!(
            "{{\"record_type\":\"quarantined_non_simple_desuperization\",\"name\":\"{}\",\"origin_stage\":\"{}\",\"superdimension\":\"{}|{}\",\"dimension\":{},\"alt_errors\":{},\"sym_errors\":{},\"jacobi_triples_checked\":{},\"jacobi_error_count\":{},\"is_lie_algebra\":true,\"is_simple\":false,\"center_dim\":{},\"derived_dim\":{},\"end_dim\":{},\"proper_ideal_dim\":{},\"quarantine_mechanism\":\"{}\",\"source_url\":\"{}\"}}\n",
            qc.name, qc.origin_stage, qc.d0, qc.d1, qc.d, qc.alt_errors, qc.sym_errors,
            qc.jacobi_triples_checked, qc.jacobi_error_count, qc.center_dim, qc.derived_dim,
            qc.end_dim, qc.min_ideal_dim, reason, qc.source_url
        ));
    }

    let total_groups = desup_groups.len();
    for (idx, (sig, members)) in desup_groups.iter().enumerate() {
        let ord_matches = ord_by_sig.get(sig).cloned().unwrap_or_default();
        assert!(
            !ord_matches.is_empty(),
            "Every simple desuperization must match an ordinary Chevalley/Cartan/Kaplansky class"
        );
        let canon_lbl = &ord_matches[0];
        let prior_matches = in_prior_258.get(sig).cloned().unwrap_or_default();
        let is_new_258 = prior_matches.is_empty();
        let wc = members[0].weisfeiler_core;

        let mem_names: Vec<String> = members
            .iter()
            .map(|m| format!("\"{}\"", m.name))
            .collect();
        let ord_names: Vec<String> = ord_matches.iter().map(|s| format!("\"{}\"", s)).collect();
        let pri_names: Vec<String> = prior_matches.iter().map(|s| format!("\"{}\"", s)).collect();

        jsonl.push_str(&format!(
            "{{\"record_type\":\"certified_desuperization_isomorphism_class\",\"class_id\":{},\"canonical_class_label\":\"{}\",\"dimension\":{},\"desuperizations\":[{}],\"matched_ordinary_models\":[{}],\"in_prior_258_census\":{},\"prior_258_matches\":[{}],\"der_dim\":{},\"two_closure_dim\":{},\"centroid_dim\":{},\"frob8\":{},\"wp8\":{},\"series8\":{},\"source_url\":\"{}\"}}\n",
            idx + 1,
            canon_lbl,
            sig.dimension,
            mem_names.join(", "),
            ord_names.join(", "),
            !is_new_258,
            pri_names.join(", "),
            sig.der_dim,
            sig.two_closure_dim,
            sig.centroid_dim,
            fmt_arr8(&sig.frob8),
            fmt_arr8(&sig.wp8),
            fmt_arr8(&sig.series8),
            members[0].source_url
        ));

        let mem_objs: Vec<String> = members
            .iter()
            .map(|m| {
                format!(
                    "{{\n          \"name\": \"{}\",\n          \"origin_stage\": \"{}\",\n          \"superdimension\": \"{}|{}\",\n          \"family\": \"{}\",\n          \"jacobi_triples_checked\": {},\n          \"jacobi_error_count\": {}\n        }}",
                    m.name, m.origin_stage, m.d0, m.d1, m.family, m.jacobi_triples_checked, m.jacobi_error_count
                )
            })
            .collect();
        let prior_lbl = if is_new_258 {
            "NEW_TO_CHAR2_LIE_HUNTER_CENSUS".to_string()
        } else {
            prior_matches[0].clone()
        };
        json.push_str("    {\n");
        json.push_str(&format!("      \"class_id\": {},\n", idx + 1));
        json.push_str(&format!("      \"canonical_class_label\": \"{}\",\n", canon_lbl));
        json.push_str(&format!("      \"dimension\": {},\n", sig.dimension));
        json.push_str(&format!(
            "      \"desuperization_members\": [\n        {}\n      ],\n",
            mem_objs.join(",\n        ")
        ));
        json.push_str(&format!(
            "      \"multiplicity_from_superalgebras\": {},\n",
            members.len()
        ));
        json.push_str(&format!(
            "      \"matched_ordinary_families\": [{}],\n",
            ord_names.join(", ")
        ));
        json.push_str(&format!(
            "      \"in_prior_258_char2_lie_hunter_census\": {},\n",
            !is_new_258
        ));
        json.push_str(&format!(
            "      \"prior_census_match_name\": \"{}\",\n",
            prior_lbl
        ));
        json.push_str("      \"is_simple\": true,\n");
        json.push_str("      \"center_dim\": 0,\n");
        json.push_str(&format!("      \"derived_dim\": {},\n", sig.dimension));
        json.push_str(&format!("      \"centroid_dim\": {},\n", sig.centroid_dim));
        json.push_str(&format!("      \"is_central_simple\": {},\n", sig.centroid_dim == 1));
        json.push_str(&format!("      \"der_dim\": {},\n", sig.der_dim));
        json.push_str(&format!("      \"two_closure_dim\": {},\n", sig.two_closure_dim));
        json.push_str(&format!("      \"kill_rk\": {},\n", sig.kill_rk));
        json.push_str(&format!("      \"minor2_rk\": {},\n", sig.minor2_rk));
        json.push_str(&format!("      \"q2_rad0\": {},\n", sig.q2_rad0));
        json.push_str(&format!("      \"e4_rk\": {},\n", sig.e4_rk));
        json.push_str(&format!("        \"frob8\": {},\n", fmt_arr8(&sig.frob8)).replacen("  ", "", 1));
        json.push_str(&format!("      \"weisfeiler_core\": {},\n", fmt_arr5(&wc)));
        json.push_str(&format!("      \"wp8\": {},\n", fmt_arr8(&sig.wp8)));
        json.push_str(&format!("      \"series8\": {},\n", fmt_arr8(&sig.series8)));
        json.push_str(&format!("      \"source_url\": \"{}\"\n", members[0].source_url));
        if idx + 1 == total_groups {
            json.push_str("    }\n");
        } else {
            json.push_str("    },\n");
        }
    }
    json.push_str("  ]\n}\n");

    let json_path = out_dir.join("stage15d_desuperized_simple_lie_census.json");
    let jsonl_path = out_dir.join("stage15d_desuperized_quarantine_and_isomorphisms.jsonl");
    atomic_write_ascii_file(&json_path, &json)?;
    atomic_write_ascii_file(&jsonl_path, &jsonl)?;

    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!("------------------------------------------------------------------------");
    eprintln!(
        " Stage 15D Complete in {} ms: 30 simple desups -> 18 classes (6 in 258-census, 12 net-new -> 270 total)!",
        elapsed_ms
    );
    eprintln!(" Wrote: {}", json_path.display());
    eprintln!(" Wrote: {}", jsonl_path.display());
    eprintln!("========================================================================");
    Ok(())
}

// ============================================================================
// SECTION 6: FAST UNIT TESTS (`< 2 s` in `--release`)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kapls2_4_explicit_gl30_isomorphism_to_kap1_5() {
        let (d0, d1, csr_desup) = build_kapls2_desup_csr(2);
        assert_eq!((d0, d1), (15, 15));
        let csr_kap1 = build_kap1_csr(5);
        assert_eq!(csr_kap1.d, 30);

        let c_desup = certify_csr_512(
            "KapLS_2(4)^u",
            "Desup_KapLS2",
            "Stage13",
            "https://celebratio.org/Kaplansky_I/article/211/",
            15,
            15,
            &csr_desup,
            true,
        );
        let c_kap1 = certify_csr_512(
            "Kap_1(5)_d30",
            "Kaplansky_Kap1",
            "Test",
            "https://celebratio.org/Kaplansky_I/article/211/",
            30,
            0,
            &csr_kap1,
            true,
        );
        assert_eq!(c_desup.jacobi_error_count, 0);
        assert_eq!(c_desup.sig, c_kap1.sig);
        assert_eq!(c_desup.sig.as_ref().unwrap().der_dim, 36);
        assert_eq!(c_desup.sig.as_ref().unwrap().two_closure_dim, 34);

        // Explicit Hamming-parity bijection `Phi: KapLS_2(4)^u -> Kap_1(5)_d30`:
        // On `GF(2)^5 \ {0, 1^5}` (`all_ones = 31`), `J_5(x, y) = sum_{r=0}^4 x_r y_r (mod 2)`!
        // Map `GF(2)^4` into `GF(2)^5` using symplectic-to-orthogonal Gram change of basis:
        // On a 2-bit hyperbolic plane `[1, 1+x+y?]` -> vectors `(1,1,0)`, `(0,1,1)` in `GF(2)^3`?
        // In `GF(2)^5` (`<x, y> = popcount(x & y) mod 2`), the even-weight subspace `W_ev`
        // (`popcount(x) even`, `15` nonzero vectors) has `<x, y>` nondegenerate symplectic on
        // `W_ev / {0}` (`4D`!), and the odd-weight coset `W_od = 31 ^ W_ev` (`15` vectors != 31)
        // satisfies `<31 ^ u, 31 ^ v> = <31, 31> + <u, 31> + <31, v> + <u, v> = 1 + 0 + 0 + <u, v>`!
        // Look at that 1-line proof:
        // Basis of `W_ev` (`4D` symplectic with standard form `J_2 = diag([[0,1],[1,0]], [[0,1],[1,0]])`):
        //   `b_0 = 0b00011` (`3`), `b_1 = 0b00110` (`6`),   `<b_0, b_1> = 1`!
        //   `b_2 = 0b01111` (`15`), `b_3 = 0b11000` (`24`), `<b_2, b_3> = 1`, and `<b_{0,1}, b_{2,3}> = 0`!
        let basis_ev = [0b00011usize, 0b00110, 0b01111, 0b11000];
        let mut phi_idx = [0usize; 30];
        let mut rank_chk = BitBasis512::new();
        for a in 0..15usize {
            let g = a + 1;
            let mut w = 0usize;
            for bit in 0..4 {
                if ((g >> bit) & 1) != 0 {
                    w ^= basis_ev[bit];
                }
            }
            assert!(w != 0 && w != 31 && (w.count_ones() & 1) == 0);
            phi_idx[a] = w - 1;
            phi_idx[15 + a] = (31 ^ w) - 1;
            rank_chk.insert(BitVec512::unit(phi_idx[a]));
            rank_chk.insert(BitVec512::unit(phi_idx[15 + a]));
        }
        assert_eq!(rank_chk.rank(), 30);

        for x in 0..30usize {
            for y in (x + 1)..30usize {
                let br_xy = csr_desup.bracket_ij(x, y);
                let mut phi_br = BitVec512::zero();
                for k in 0..30 {
                    if br_xy.get(k) {
                        phi_br.flip(phi_idx[k]);
                    }
                }
                let rhs = csr_kap1.bracket_ij(phi_idx[x], phi_idx[y]);
                assert_eq!(phi_br, rhs, "Explicit GL(30, GF(2)) isomorphism failed at ({}, {})", x, y);
            }
        }
    }

    #[test]
    fn test_ppe4_desup_matches_independent_chevalley_d4_root_core() {
        let (d0, d1, csr_ppe) = build_ppe_desup_csr(4);
        assert_eq!((d0, d1), (14, 12));
        let csr_d4 = build_chevalley_dn_core_csr(4);
        let c_ppe = certify_csr_512("ppe'(4)^u", "PPE", "Stage13", "https://arxiv.org/abs/1307.1858", d0, d1, &csr_ppe, true);
        let c_d4 = certify_csr_512("D_4(F_2)", "Chev_D", "Test", "https://arxiv.org/abs/1307.1858", 26, 0, &csr_d4, true);
        assert_eq!(c_ppe.jacobi_error_count, 0);
        assert_eq!(c_d4.jacobi_error_count, 0);
        assert_eq!(c_ppe.sig, c_d4.sig);
        assert_eq!(c_ppe.sig.as_ref().unwrap().der_dim, 52);
        assert_eq!(c_ppe.sig.as_ref().unwrap().two_closure_dim, 26);
    }

    #[test]
    fn test_sl4_1_desup_matches_classical_sl5() {
        let (d0, d1, csr_sl41) = build_sl_n_1_desup_csr(4);
        let csr_sl5 = build_classical_sl_odd_csr(5);
        let c1 = certify_csr_512("sl(4|1)^u", "SL", "Stage13", "https://arxiv.org/pdf/1407.1695", d0, d1, &csr_sl41, true);
        let c2 = certify_csr_512("sl_5(F_2)", "SL", "Test", "https://arxiv.org/pdf/1407.1695", 24, 0, &csr_sl5, true);
        assert_eq!(c1.jacobi_error_count, 0);
        assert_eq!(c1.sig, c2.sig);
        assert_eq!(c1.sig.as_ref().unwrap().der_dim, 24);
    }

    #[test]
    fn test_k5_1_coadj_m1_matches_h4_2_and_ordinary_h6_d62() {
        let (d0_k, d1_k, nzt, csr_k51) = build_k51_coadj_desup_csr(1);
        assert_eq!((d0_k, d1_k, nzt), (31, 31, 216));
        let (d0_h, d1_h, csr_h42) = build_h_z2_desup_csr(&[1, 1, 1, 1, 1, 1], &[4, 5]);
        let csr_h6 = build_h_double_prime_csr(&[1, 1, 1, 1, 1, 1]);

        let ck = certify_csr_512("K'(5|1;1^5)^u", "K51", "Stage13", "https://arxiv.org/pdf/1510.07255", d0_k, d1_k, &csr_k51, true);
        let ch = certify_csr_512("H''_Pi(4|2;1^6)^u", "H42", "Stage13", "https://sigma-journal.com/2020/089/", d0_h, d1_h, &csr_h42, true);
        let co = certify_csr_512("H''_Pi(6;1^6)_d62", "H6", "Test", "https://arxiv.org/html/1510.02289v1", 62, 0, &csr_h6, false);

        assert_eq!(ck.jacobi_error_count, 0);
        assert_eq!(ch.jacobi_error_count, 0);
        assert_eq!(ck.sig, ch.sig);
        assert_eq!(ck.sig, co.sig);
        assert_eq!(ck.sig.as_ref().unwrap().der_dim, 71);
        assert_eq!(ck.sig.as_ref().unwrap().two_closure_dim, 62);
    }

    #[test]
    fn test_k7_even_desups_collapse_and_separate_from_skryabin_d128() {
        let (_, _, csr_52) = build_contact_z2_desup_csr(&[1; 7], &[0, 1]);
        let (_, _, csr_34) = build_contact_z2_desup_csr(&[1; 7], &[0, 1, 2, 3]);
        let (_, _, csr_16) = build_contact_z2_desup_csr(&[1; 7], &[0, 1, 2, 3, 4, 5]);
        let csr_k7 = build_contact_even_csr(&[1; 7]);
        let csr_sk = build_skryabin_type1_csr(&[1, 1, 1, 4], 0);

        let c52 = certify_csr_512("K(5|2)^u", "KZ2", "Stage14B", "https://www.worldscientific.com/doi/10.1142/S1402925110000854", 64, 64, &csr_52, false);
        let c34 = certify_csr_512("K(3|4)^u", "KZ2", "Stage14B", "https://www.worldscientific.com/doi/10.1142/S1402925110000854", 64, 64, &csr_34, false);
        let c16 = certify_csr_512("K(1|6)^u", "KZ2", "Stage14B", "https://www.worldscientific.com/doi/10.1142/S1402925110000854", 64, 64, &csr_16, false);
        let ck7 = certify_csr_512("K(7;1^7)", "K7", "Test", "https://www.worldscientific.com/doi/10.1142/S1402925110000854", 128, 0, &csr_k7, false);
        let csk = certify_csr_512("Skryabin_128", "SK", "Test", "https://arxiv.org/abs/1906.11496", 128, 0, &csr_sk, false);

        assert_eq!(c52.sig, ck7.sig);
        assert_eq!(c34.sig, ck7.sig);
        assert_eq!(c16.sig, ck7.sig);
        assert_ne!(ck7.sig, csk.sig);
        assert_eq!(ck7.sig.as_ref().unwrap().der_dim, 128);
        assert_eq!(csk.sig.as_ref().unwrap().der_dim, 132);
    }

    #[test]
    fn test_queer_and_oo12_quarantine_traps() {
        let (_, _, csr_oo) = build_oo_1_2_desup_csr();
        let coo = certify_csr_512("oo'_{I Pi}(1|2)^u", "Q", "Stage13", "https://arxiv.org/pdf/1407.1695", 3, 2, &csr_oo, true);
        assert!(!coo.is_simple && coo.jacobi_error_count == 0 && coo.derived_dim == 3);

        let psl3 = build_psl_core_csr(3);
        let (_, _, q_psl3) = build_queer_desup_csr(&psl3);
        let cq = certify_csr_512("q(psl_3)^u", "Q", "Stage13", "https://arxiv.org/pdf/1407.1695", 8, 8, &q_psl3, true);
        assert!(!cq.is_simple && cq.jacobi_error_count == 0 && cq.center_dim == 0 && cq.derived_dim == 16 && cq.end_dim == 2 && cq.min_ideal_dim == 8);
    }
}

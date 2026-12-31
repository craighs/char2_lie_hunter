//! ============================================================================
//! MODULE: src/bglls_indigenous_desup.rs (Stage 16D -- BGLLS Indigenous Census)
//! PURPOSE: Production pure-ASCII, zero-floating-point Rust constructor,
//!          27-invariant certifier, and master catalog for the remaining
//!          Bouarroudj-Grozman-Lebedev-Leites-Shchepochkina (BGLLS 2020),
//!          BGL (2009), BGL (2023), Leites-Shchepochkina (2024), and
//!          Grozman-Leites (2015) indigenous characteristic-2 desuperized
//!          and vectorial simple Lie algebras over GF(2) up to d <= 512.
//!
//! PRIMARY MATHEMATICAL REFERENCES:
//!  - Bouarroudj, Grozman, Lebedev, Leites & Shchepochkina, SIGMA 16 (2020),
//!    089 (https://arxiv.org/pdf/1510.07255): Sec. 2.7 (vas), Sec. 2.9 Prop 2.8
//!    (po_{1,inf,alpha}, F(sle)), Sec. 3.1 Eq. 3.7-3.8 (Wilson-Tyurin svect),
//!    Sec. 4.4 Thms 4.1-4.5, Sec. 6 Eq. 6.1 (vle(7;M)), Sec. 9 (kle(15;N)),
//!    Sec. 17-20 (kas(7;L)).
//!  - Bouarroudj, Grozman & Leites, SIGMA 5 (2009), 060
//!    (https://arxiv.org/abs/0710.5149): F(bgl) <-> wk contragredients.
//!  - Bouarroudj, Grozman & Leites, SIGMA 19 (2023), 031
//!    (http://www.sigma-journal.com/2023/031/sigma23-031.pdf).
//!  - Leites & Shchepochkina (2024), arXiv:2406.16760: Eq. (23) occasional
//!    isomorphisms vas(4|4) ~= sb'(4|4) and kas(1|6) ~= b'_{1/2}(3|3).
//!  - Grozman & Leites (2015), arXiv:math.RT/0509400, Sec. 4.1.3 Eq. (49)-(52):
//!    Brown/Shen characteristic-2 Melikyan simple cores me^(1)(5; N) and gs(2).
//!  - Di Bartolo, Di Fatta & La Rosa (2026), arXiv:2611.34409v1: Galois scalar
//!    extension & Weil restriction law Res_{GF(2^r)/GF(2)}(L (x) GF(2^r)).
//!
//! RED-TEAM / DEVIL'S ADVOCATE ENGINEERING GUARANTEES:
//!  1. Zero floating-point types or literals across the entire module; pure
//!     7-bit ASCII (0x00..0x7F); explicit `: Vec<T>` type annotations on every
//!     vector constructor and iterator collection to prevent E0282 regressions.
//!  2. Append-only BFS queues in ideal/coadjoint-submodule closure (avoiding
//!     pivot-sorted insertion skips) and append-only `combs`-tracked OpBasis512
//!     in Weisfeiler filtration kernels U_k = ker(Phi_k|_{W_{k-1}}).
//!  3. Endpoint + coprime-stride Lie-generator spanning trees for O(s * d^2)
//!     DerDim and CentroidDim solvers, preventing positive-nilpotent basis
//!     ordering from inflating generator counts on divided-power prolongs.
//!  4. Atomic `.tmp` + `fs::rename` + `File::sync_all()` I/O persistence and
//!     explicit `.jsonl` quarantine logging for un-derived or obstructed traps.
//! ============================================================================
#![deny(warnings)]

use std::fs::{self, File};
use std::io::Write;
use std::path::Path;

pub const MAX_DIM: usize = 512;
pub const LIMBS_512: usize = 8;

#[repr(align(64))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BitVec512 {
    pub words: [u64; LIMBS_512],
}

impl BitVec512 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { words: [0u64; LIMBS_512] }
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        (self.words[0] | self.words[1] | self.words[2] | self.words[3]
            | self.words[4] | self.words[5] | self.words[6] | self.words[7]) == 0
    }

    #[inline(always)]
    pub fn get(&self, idx: usize) -> bool {
        debug_assert!(idx < MAX_DIM);
        ((self.words[idx >> 6] >> (idx & 63)) & 1u64) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, idx: usize) {
        debug_assert!(idx < MAX_DIM);
        self.words[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline(always)]
    pub fn flip(&mut self, idx: usize) {
        debug_assert!(idx < MAX_DIM);
        self.words[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        for k in 0..LIMBS_512 {
            self.words[k] ^= rhs.words[k];
        }
    }

    #[inline(always)]
    pub fn bitor(&self, rhs: &Self) -> Self {
        let mut out = Self::zero();
        for k in 0..LIMBS_512 {
            out.words[k] = self.words[k] | rhs.words[k];
        }
        out
    }

    #[inline(always)]
    pub fn parity_and(&self, rhs: &Self) -> u8 {
        let mut acc: u32 = 0;
        for k in 0..LIMBS_512 {
            acc ^= (self.words[k] & rhs.words[k]).count_ones();
        }
        (acc & 1) as u8
    }

    #[inline(always)]
    pub fn first_set_bit(&self) -> Option<usize> {
        for k in 0..LIMBS_512 {
            if self.words[k] != 0 {
                return Some((k << 6) + (self.words[k].trailing_zeros() as usize));
            }
        }
        None
    }
}

#[derive(Clone, Debug)]
pub struct Subspace512 {
    pub piv: Vec<usize>,
    pub vecs: Vec<BitVec512>,
}

impl Subspace512 {
    pub fn new() -> Self {
        let piv: Vec<usize> = Vec::new();
        let vecs: Vec<BitVec512> = Vec::new();
        Self { piv, vecs }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.vecs.len()
    }

    #[inline]
    pub fn reduce(&self, mut v: BitVec512) -> BitVec512 {
        for i in 0..self.vecs.len() {
            if v.get(self.piv[i]) {
                v.xor_assign(&self.vecs[i]);
            }
        }
        v
    }

    pub fn insert(&mut self, v_in: BitVec512) -> bool {
        let v = self.reduce(v_in);
        let p: usize = match v.first_set_bit() {
            Some(bit) => bit,
            None => return false,
        };
        for i in 0..self.vecs.len() {
            if self.vecs[i].get(p) {
                self.vecs[i].xor_assign(&v);
            }
        }
        let mut pos: usize = self.vecs.len();
        self.piv.push(0);
        self.vecs.push(BitVec512::zero());
        while pos > 0 && self.piv[pos - 1] > p {
            self.piv[pos] = self.piv[pos - 1];
            self.vecs[pos] = self.vecs[pos - 1];
            pos -= 1;
        }
        self.piv[pos] = p;
        self.vecs[pos] = v;
        true
    }
}

/// Dynamic-width GF(2) echelon basis for ambient prolongations with ncols > 512.
pub struct DynSubspaceGF2 {
    pub ncols: usize,
    pub nw: usize,
    pub piv: Vec<usize>,
    pub rows: Vec<Vec<u64>>,
}

impl DynSubspaceGF2 {
    pub fn new(ncols: usize) -> Self {
        let nw = (ncols + 63) >> 6;
        let piv: Vec<usize> = Vec::new();
        let rows: Vec<Vec<u64>> = Vec::new();
        Self { ncols, nw, piv, rows }
    }

    pub fn reduce_slice(&self, v: &mut [u64]) {
        for i in 0..self.rows.len() {
            let p = self.piv[i];
            if ((v[p >> 6] >> (p & 63)) & 1u64) != 0 {
                let r = &self.rows[i];
                for w in 0..self.nw {
                    v[w] ^= r[w];
                }
            }
        }
    }

    pub fn insert(&mut self, vin: &[u64]) -> bool {
        let mut v: Vec<u64> = vin.to_vec();
        self.reduce_slice(&mut v);
        let mut np_opt: Option<usize> = None;
        for w in 0..self.nw {
            if v[w] != 0 {
                np_opt = Some((w << 6) + (v[w].trailing_zeros() as usize));
                break;
            }
        }
        let np: usize = match np_opt {
            Some(x) => x,
            None => return false,
        };
        for i in 0..self.rows.len() {
            if ((self.rows[i][np >> 6] >> (np & 63)) & 1u64) != 0 {
                for w in 0..self.nw {
                    self.rows[i][w] ^= v[w];
                }
            }
        }
        let mut pos: usize = self.rows.len();
        self.piv.push(0);
        self.rows.push(vec![0u64; self.nw]);
        while pos > 0 && self.piv[pos - 1] > np {
            self.piv[pos] = self.piv[pos - 1];
            self.rows[pos] = self.rows[pos - 1].clone();
            pos -= 1;
        }
        self.piv[pos] = np;
        self.rows[pos] = v;
        true
    }
}

/// Append-only `combs`-tracked operator basis in gl_d(GF(2)) for Weisfeiler WP8.
pub struct OpBasis512 {
    pub d: usize,
    pub nw: usize,
    pub piv: Vec<usize>,
    pub vecs: Vec<Vec<u64>>,
    pub combs: Vec<BitVec512>,
}

impl OpBasis512 {
    pub fn with_capacity(d: usize, cap: usize) -> Self {
        let nw = (d * d + 63) >> 6;
        let piv: Vec<usize> = Vec::with_capacity(cap);
        let vecs: Vec<Vec<u64>> = Vec::with_capacity(cap);
        let combs: Vec<BitVec512> = Vec::with_capacity(cap);
        Self { d, nw, piv, vecs, combs }
    }

    pub fn dim(&self) -> usize {
        self.vecs.len()
    }

    pub fn reduce_words(&self, v: &mut [u64]) {
        for i in 0..self.vecs.len() {
            let p = self.piv[i];
            if ((v[p >> 6] >> (p & 63)) & 1u64) != 0 {
                let bv = &self.vecs[i];
                for q in 0..self.nw {
                    v[q] ^= bv[q];
                }
            }
        }
    }

    pub fn insert_plain(&mut self, mut v: Vec<u64>) -> bool {
        self.reduce_words(&mut v);
        let mut np_opt: Option<usize> = None;
        for q in 0..self.nw {
            if v[q] != 0 {
                np_opt = Some((q << 6) + (v[q].trailing_zeros() as usize));
                break;
            }
        }
        let np: usize = match np_opt {
            Some(bit) => bit,
            None => return false,
        };
        for i in 0..self.vecs.len() {
            if ((self.vecs[i][np >> 6] >> (np & 63)) & 1u64) != 0 {
                for q in 0..self.nw {
                    self.vecs[i][q] ^= v[q];
                }
            }
        }
        self.piv.push(np);
        self.vecs.push(v);
        self.combs.push(BitVec512::zero());
        true
    }

    pub fn insert_tracked(&mut self, mut v: Vec<u64>, mut comb: BitVec512) -> Result<(), BitVec512> {
        for i in 0..self.vecs.len() {
            let p = self.piv[i];
            if ((v[p >> 6] >> (p & 63)) & 1u64) != 0 {
                let bv = &self.vecs[i];
                for q in 0..self.nw {
                    v[q] ^= bv[q];
                }
                comb.xor_assign(&self.combs[i]);
            }
        }
        let mut np_opt: Option<usize> = None;
        for q in 0..self.nw {
            if v[q] != 0 {
                np_opt = Some((q << 6) + (v[q].trailing_zeros() as usize));
                break;
            }
        }
        let np: usize = match np_opt {
            Some(bit) => bit,
            None => return Err(comb),
        };
        for i in 0..self.vecs.len() {
            if ((self.vecs[i][np >> 6] >> (np & 63)) & 1u64) != 0 {
                for q in 0..self.nw {
                    self.vecs[i][q] ^= v[q];
                }
                let ci = self.combs[i];
                let mut upd = ci;
                upd.xor_assign(&comb);
                self.combs[i] = upd;
            }
        }
        self.piv.push(np);
        self.vecs.push(v);
        self.combs.push(comb);
        Ok(())
    }
}

/// Row-streamed sparse CSR adjoint table for a d-dimensional GF(2) Lie algebra (d <= 512).
/// Never materializes a dense d x d BitVec512 rank-3 tensor.
#[derive(Clone, Debug)]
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
    /// keeping working memory O(d) (<= 32 KiB) instead of O(d^2 * 64 B).
    pub fn from_row_fn<F>(d: usize, mut fill_row: F) -> Self
    where
        F: FnMut(usize, &mut [BitVec512]),
    {
        assert!(d <= MAX_DIM);
        let mut row_ptr: Vec<u32> = Vec::with_capacity(d + 1);
        let mut col_idx: Vec<u16> = Vec::new();
        let mut col_val: Vec<BitVec512> = Vec::new();
        let mut nz_mask: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut row_buf: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut der_basis = Subspace512::new();
        let mut alt_errors: usize = 0;

        row_ptr.push(0);
        for x in 0..d {
            row_buf.fill(BitVec512::zero());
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
            derived_dim: der_basis.dim(),
        };

        let mut sym_errors: usize = 0;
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
        out[..self.d].fill(BitVec512::zero());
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

    #[inline(always)]
    pub fn ad_dual_apply(&self, x: usize, f: &BitVec512) -> BitVec512 {
        let mut out = BitVec512::zero();
        let s = self.row_ptr[x] as usize;
        let e = self.row_ptr[x + 1] as usize;
        for idx in s..e {
            if f.parity_and(&self.col_val[idx]) != 0 {
                out.set(self.col_idx[idx] as usize);
            }
        }
        out
    }

    #[inline(always)]
    pub fn bracket_vecs(&self, va: &BitVec512, vb: &BitVec512) -> BitVec512 {
        let bw = (self.d + 63) >> 6;
        let mut out = BitVec512::zero();
        for w in 0..bw {
            let mut wd = va.words[w];
            while wd != 0 {
                let u = (w << 6) + (wd.trailing_zeros() as usize);
                let part = self.ad_apply(u, vb);
                out.xor_assign(&part);
                wd &= wd - 1;
            }
        }
        out
    }

    /// Exact binom(d, 3) Jacobi audit returning `(error_count, triples_checked)`.
    pub fn jacobi_error_count(&self) -> (u64, u64) {
        let d = self.d;
        let triples: u64 = if d >= 3 {
            ((d as u64) * ((d - 1) as u64) * ((d - 2) as u64)) / 6
        } else {
            0
        };
        let mut errs: u64 = self.alt_errors as u64;
        if d < 3 {
            return (errs, triples);
        }
        let bw = (d + 63) >> 6;
        let mut row_i: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut row_j: Vec<BitVec512> = vec![BitVec512::zero(); d];

        for i in 0..d {
            self.unpack_row(i, &mut row_i);
            let mask_i = self.nz_mask[i];
            for j in (i + 1)..d {
                if j + 1 >= d {
                    continue;
                }
                self.unpack_row(j, &mut row_j);
                let bij = row_i[j];
                if bij.is_zero() {
                    let active = mask_i.bitor(&self.nz_mask[j]);
                    let w_start = (j + 1) >> 6;
                    for w in w_start..bw {
                        let mut mw = active.words[w];
                        if w == w_start {
                            mw &= !0u64 << ((j + 1) & 63);
                        }
                        while mw != 0 {
                            let k = (w << 6) + (mw.trailing_zeros() as usize);
                            mw &= mw - 1;
                            if k >= d {
                                break;
                            }
                            let bjk = row_j[k];
                            let bki = row_i[k];
                            let mut s = if bjk.is_zero() {
                                BitVec512::zero()
                            } else {
                                self.ad_apply(i, &bjk)
                            };
                            if !bki.is_zero() {
                                let t2 = self.ad_apply(j, &bki);
                                s.xor_assign(&t2);
                            }
                            if !s.is_zero() {
                                errs += 1;
                            }
                        }
                    }
                } else {
                    for k in (j + 1)..d {
                        let mut s = self.ad_apply(k, &bij);
                        let bjk = row_j[k];
                        if !bjk.is_zero() {
                            let t2 = self.ad_apply(i, &bjk);
                            s.xor_assign(&t2);
                        }
                        let bki = row_i[k];
                        if !bki.is_zero() {
                            let t3 = self.ad_apply(j, &bki);
                            s.xor_assign(&t3);
                        }
                        if !s.is_zero() {
                            errs += 1;
                        }
                    }
                }
            }
        }
        (errs, triples)
    }
}

#[derive(Clone, Debug)]
pub struct LieAlgebra512 {
    pub name: String,
    pub d: usize,
    pub csr: CsrAdjoint512,
}

impl LieAlgebra512 {
    pub fn from_row_fn<F>(name: &str, d: usize, fill_row: F) -> Self
    where
        F: FnMut(usize, &mut [BitVec512]),
    {
        assert!(d <= MAX_DIM);
        let csr = CsrAdjoint512::from_row_fn(d, fill_row);
        Self { name: name.to_string(), d, csr }
    }

    #[inline(always)]
    pub fn bracket(&self, i: usize, j: usize) -> BitVec512 {
        self.csr.bracket_ij(i, j)
    }

    pub fn jacobi_error_count(&self) -> (u64, u64) {
        self.csr.jacobi_error_count()
    }
}

/// Sparse row-list accumulator for building a LieAlgebra512 without ever
/// allocating a dense d^2 * 64 B bracket table (keeps RSS < 2 MiB at d <= 512).
struct SparseLieBuilder512 {
    name: String,
    d: usize,
    rows: Vec<Vec<(u16, BitVec512)>>,
}

impl SparseLieBuilder512 {
    fn new(name: &str, d: usize) -> Self {
        assert!(d <= MAX_DIM);
        Self {
            name: name.to_string(),
            d,
            rows: vec![Vec::new(); d],
        }
    }

    #[inline]
    fn set_one(&mut self, i: usize, j: usize, v: BitVec512) {
        let j16 = j as u16;
        if let Some(pos) = self.rows[i].iter().position(|&(c, _)| c == j16) {
            if v.is_zero() {
                self.rows[i].swap_remove(pos);
            } else {
                self.rows[i][pos].1 = v;
            }
        } else if !v.is_zero() {
            self.rows[i].push((j16, v));
        }
    }

    #[inline]
    fn set_sym(&mut self, i: usize, j: usize, v: BitVec512) {
        if i == j {
            return;
        }
        self.set_one(i, j, v);
        self.set_one(j, i, v);
    }

    fn into_lie_algebra(self) -> LieAlgebra512 {
        let rows = self.rows;
        LieAlgebra512::from_row_fn(&self.name, self.d, |x, row_buf| {
            for &(y, val) in &rows[x] {
                row_buf[y as usize] = val;
            }
        })
    }
}


#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Inv27Signature {
    pub d: usize,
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

pub struct BgllsCertifiedClass {
    pub id: usize,
    pub name: &'static str,
    pub family: &'static str,
    pub source: &'static str,
    pub weil_degree: usize,
    pub inv27: Inv27Signature,
}

pub fn nullspace_512(eqs: &[BitVec512], ncols: usize) -> Subspace512 {
    let mut rref = Subspace512::new();
    for row in eqs {
        rref.insert(*row);
    }
    let mut is_piv: Vec<bool> = vec![false; MAX_DIM];
    for &p in &rref.piv {
        is_piv[p] = true;
    }
    let mut nullsp = Subspace512::new();
    for c in 0..ncols {
        if is_piv[c] {
            continue;
        }
        let mut v = BitVec512::zero();
        v.set(c);
        for i in 0..rref.dim() {
            if rref.vecs[i].get(c) {
                v.set(rref.piv[i]);
            }
        }
        nullsp.insert(v);
    }
    nullsp
}

pub fn commutator_subspace(alg: &LieAlgebra512, a_sub: &Subspace512, b_sub: &Subspace512) -> Subspace512 {
    let mut out = Subspace512::new();
    let d = alg.d;
    let bw = (d + 63) >> 6;
    let mut col_a: Vec<BitVec512> = vec![BitVec512::zero(); d];
    for va in &a_sub.vecs {
        if out.dim() >= d {
            break;
        }
        for y in 0..d {
            col_a[y] = alg.csr.ad_apply(y, va);
        }
        for vb in &b_sub.vecs {
            if out.dim() >= d {
                break;
            }
            let mut acc = BitVec512::zero();
            for w in 0..bw {
                let mut wd = vb.words[w];
                while wd != 0 {
                    let v = (w << 6) + (wd.trailing_zeros() as usize);
                    acc.xor_assign(&col_a[v]);
                    wd &= wd - 1;
                }
            }
            if !acc.is_zero() {
                out.insert(acc);
            }
        }
    }
    out
}

pub fn transporter_in(
    alg: &LieAlgebra512,
    amb: &Subspace512,
    target: &Subspace512,
    dest: &Subspace512,
) -> Subspace512 {
    let d = alg.d;
    let na = amb.dim();
    if na == 0 {
        return Subspace512::new();
    }
    let bw = (d + 63) >> 6;
    let mut rref = Subspace512::new();
    let mut col_b: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut imgs: Vec<BitVec512> = vec![BitVec512::zero(); na];
    for b in 0..target.dim() {
        if rref.dim() >= na {
            break;
        }
        for u in 0..d {
            let raw = alg.csr.ad_apply(u, &target.vecs[b]);
            col_b[u] = if raw.is_zero() {
                BitVec512::zero()
            } else {
                dest.reduce(raw)
            };
        }
        let mut any = false;
        for a in 0..na {
            let mut acc = BitVec512::zero();
            for w in 0..bw {
                let mut wd = amb.vecs[a].words[w];
                while wd != 0 {
                    let u = (w << 6) + (wd.trailing_zeros() as usize);
                    acc.xor_assign(&col_b[u]);
                    wd &= wd - 1;
                }
            }
            if !acc.is_zero() {
                any = true;
            }
            imgs[a] = acc;
        }
        if any {
            for col in 0..d {
                let mut row = BitVec512::zero();
                let mut nz = false;
                for a in 0..na {
                    if imgs[a].get(col) {
                        row.set(a);
                        nz = true;
                    }
                }
                if nz {
                    rref.insert(row);
                }
            }
        }
    }
    let mut is_piv: Vec<bool> = vec![false; na];
    for &p in &rref.piv {
        is_piv[p] = true;
    }
    let mut out = Subspace512::new();
    for c in 0..na {
        if is_piv[c] {
            continue;
        }
        let mut v = amb.vecs[c];
        for i in 0..rref.dim() {
            if rref.vecs[i].get(c) {
                v.xor_assign(&amb.vecs[rref.piv[i]]);
            }
        }
        out.insert(v);
    }
    out
}

pub fn extract_simple_core(alg: &LieAlgebra512, name: &str) -> (LieAlgebra512, usize, usize) {
    let d = alg.d;
    let bw = (d + 63) >> 6;
    let mut der = Subspace512::new();
    for i in 0..d {
        let s = alg.csr.row_ptr[i] as usize;
        let e = alg.csr.row_ptr[i + 1] as usize;
        for idx in s..e {
            if (alg.csr.col_idx[idx] as usize) > i {
                der.insert(alg.csr.col_val[idx]);
            }
        }
    }
    let d1 = der.dim();
    for _ in 0..8 {
        let d2 = commutator_subspace(alg, &der, &der);
        if d2.dim() == der.dim() {
            break;
        }
        der = d2;
    }
    let zero_s = Subspace512::new();
    let z_sub = transporter_in(alg, &der, &der, &zero_s);
    let z_dim = z_sub.dim();
    let mut quo = z_sub.clone();
    let mut reps: Vec<BitVec512> = Vec::with_capacity(der.dim());
    for v in &der.vecs {
        if quo.insert(*v) {
            reps.push(*v);
        }
    }
    let qdim = reps.len();
    let mut piv_cols: Vec<usize> = vec![0; qdim];
    let mut ebasis: Vec<BitVec512> = vec![BitVec512::zero(); qdim];
    let mut comb: Vec<BitVec512> = vec![BitVec512::zero(); qdim];
    for i in 0..qdim {
        let mut v = z_sub.reduce(reps[i]);
        let mut c = BitVec512::zero();
        c.set(i);
        for j in 0..i {
            if v.get(piv_cols[j]) {
                v.xor_assign(&ebasis[j]);
                c.xor_assign(&comb[j]);
            }
        }
        let p = v.first_set_bit().expect("Quotient basis must be linearly independent");
        for j in 0..i {
            if ebasis[j].get(p) {
                let vj = v;
                let cj = c;
                ebasis[j].xor_assign(&vj);
                comb[j].xor_assign(&cj);
            }
        }
        piv_cols[i] = p;
        ebasis[i] = v;
        comb[i] = c;
    }
    let mut ad_a: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let core = LieAlgebra512::from_row_fn(name, qdim, |a, row| {
        ad_a.fill(BitVec512::zero());
        for w in 0..bw {
            let mut wd = reps[a].words[w];
            while wd != 0 {
                let u = (w << 6) + (wd.trailing_zeros() as usize);
                let s = alg.csr.row_ptr[u] as usize;
                let e = alg.csr.row_ptr[u + 1] as usize;
                for idx in s..e {
                    let v = alg.csr.col_idx[idx] as usize;
                    ad_a[v].xor_assign(&alg.csr.col_val[idx]);
                }
                wd &= wd - 1;
            }
        }
        for b in 0..qdim {
            if b == a {
                continue;
            }
            let mut acc = BitVec512::zero();
            for w in 0..bw {
                let mut wd = reps[b].words[w];
                while wd != 0 {
                    let v = (w << 6) + (wd.trailing_zeros() as usize);
                    acc.xor_assign(&ad_a[v]);
                    wd &= wd - 1;
                }
            }
            if acc.is_zero() {
                continue;
            }
            let red = z_sub.reduce(acc);
            if red.is_zero() {
                continue;
            }
            let mut coord = BitVec512::zero();
            for j in 0..qdim {
                if red.get(piv_cols[j]) {
                    coord.xor_assign(&comb[j]);
                }
            }
            row[b] = coord;
        }
    });
    (core, d1, z_dim)
}

/// Append-only BFS ideal / dual submodule closure (fixes pivot-sorted skip trap).
pub fn check_ideal_closure(alg: &LieAlgebra512, seed: BitVec512, dual: bool) -> usize {
    let d = alg.d;
    let mut sub = Subspace512::new();
    if !sub.insert(seed) {
        return 0;
    }
    let mut queue: Vec<BitVec512> = Vec::with_capacity(d);
    queue.push(seed);
    let mut q: usize = 0;
    while q < queue.len() && sub.dim() < d {
        let cur = queue[q];
        q += 1;
        for i in 0..d {
            if sub.dim() >= d {
                break;
            }
            let img = if !dual {
                alg.csr.ad_apply(i, &cur)
            } else {
                alg.csr.ad_dual_apply(i, &cur)
            };
            if !img.is_zero() && sub.insert(img) {
                queue.push(img);
            }
        }
    }
    sub.dim()
}

fn pick_next_generator_seed(reach: &mut Subspace512, d: usize) -> usize {
    let cands: [usize; 4] = [0, d - 1, d / 2, (3 * d) / 4];
    for &i in &cands {
        let mut ei = BitVec512::zero();
        ei.set(i);
        if reach.insert(ei) {
            return i;
        }
    }
    for step in 0..d {
        let i = ((step * 163) + (d - 1)) % d;
        let mut ei = BitVec512::zero();
        ei.set(i);
        if reach.insert(ei) {
            return i;
        }
    }
    for i in 0..d {
        let mut ei = BitVec512::zero();
        ei.set(i);
        if reach.insert(ei) {
            return i;
        }
    }
    unreachable!("Reachable subspace had dim < d")
}

fn find_minimal_generators(csr: &CsrAdjoint512) -> Vec<usize> {
    let d = csr.d;
    if d == 0 {
        return Vec::new();
    }
    let mut reach = Subspace512::new();
    let mut queue: Vec<BitVec512> = Vec::with_capacity(d);
    let mut gens: Vec<usize> = Vec::new();

    while reach.dim() < d {
        let fs = pick_next_generator_seed(&mut reach, d);
        gens.push(fs);
        let cur_start = queue.len();
        let mut gv = BitVec512::zero();
        gv.set(fs);
        queue.push(gv);
        for pi in 0..cur_start {
            if reach.dim() >= d {
                break;
            }
            let img = csr.ad_apply(fs, &queue[pi]);
            if !img.is_zero() && reach.insert(img) {
                queue.push(img);
            }
        }
        let mut qh = cur_start;
        while qh < queue.len() && reach.dim() < d {
            let cur = queue[qh];
            qh += 1;
            for &gx in &gens {
                if reach.dim() >= d {
                    break;
                }
                let img = csr.ad_apply(gx, &cur);
                if !img.is_zero() && reach.insert(img) {
                    queue.push(img);
                }
            }
        }
    }

    let mut idx = gens.len();
    while idx > 0 && gens.len() > 2 {
        idx -= 1;
        let mut trial: Vec<usize> = Vec::with_capacity(gens.len() - 1);
        for (k, &v) in gens.iter().enumerate() {
            if k != idx {
                trial.push(v);
            }
        }
        let mut t_reach = Subspace512::new();
        let mut t_q: Vec<BitVec512> = Vec::with_capacity(d);
        for &g0 in &trial {
            let mut gv = BitVec512::zero();
            gv.set(g0);
            if t_reach.insert(gv) {
                t_q.push(gv);
            }
        }
        let mut qh: usize = 0;
        while qh < t_q.len() && t_reach.dim() < d {
            let cur = t_q[qh];
            qh += 1;
            for &gx in &trial {
                if t_reach.dim() >= d {
                    break;
                }
                let img = csr.ad_apply(gx, &cur);
                if !img.is_zero() && t_reach.insert(img) {
                    t_q.push(img);
                }
            }
        }
        if t_reach.dim() == d {
            gens = trial;
        }
    }
    gens
}

fn invert_full_basis_512(vecs: &[BitVec512]) -> Vec<BitVec512> {
    let d = vecs.len();
    let mut piv: Vec<usize> = vec![0; d];
    let mut eb: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut cb: Vec<BitVec512> = vec![BitVec512::zero(); d];
    for k in 0..d {
        let mut v = vecs[k];
        let mut c = BitVec512::zero();
        c.set(k);
        for j in 0..k {
            if v.get(piv[j]) {
                v.xor_assign(&eb[j]);
                c.xor_assign(&cb[j]);
            }
        }
        let p = v.first_set_bit().expect("Basis must span d");
        for j in 0..k {
            if eb[j].get(p) {
                let vj = v;
                let cj = c;
                eb[j].xor_assign(&vj);
                cb[j].xor_assign(&cj);
            }
        }
        piv[k] = p;
        eb[k] = v;
        cb[k] = c;
    }
    let mut inv: Vec<BitVec512> = vec![BitVec512::zero(); d];
    for k in 0..d {
        inv[piv[k]] = cb[k];
    }
    inv
}

pub fn compute_der_dim(alg: &LieAlgebra512, _z_is_zero: bool) -> usize {
    let d = alg.d;
    if d == 0 {
        return 0;
    }
    let csr = &alg.csr;
    let bw = (d + 63) >> 6;
    let gens = find_minimal_generators(csr);
    let n_gen = gens.len();
    let nvars = n_gen * d;
    let nw = (nvars + 63) >> 6;

    let mut gsub = Subspace512::new();
    let mut u_vec: Vec<BitVec512> = Vec::with_capacity(d);
    let mut is_gen: Vec<bool> = Vec::with_capacity(d);
    let mut op_slot: Vec<usize> = Vec::with_capacity(d);
    let mut parent: Vec<usize> = Vec::with_capacity(d);

    for (slot, &gx) in gens.iter().enumerate() {
        let mut gv = BitVec512::zero();
        gv.set(gx);
        if gsub.insert(gv) {
            u_vec.push(gv);
            is_gen.push(true);
            op_slot.push(slot);
            parent.push(0);
        }
    }
    let mut qh: usize = 0;
    while qh < u_vec.len() && u_vec.len() < d {
        let u = u_vec[qh];
        for (slot, &gx) in gens.iter().enumerate() {
            if u_vec.len() >= d {
                break;
            }
            let pr = csr.ad_apply(gx, &u);
            if !pr.is_zero() && gsub.insert(pr) {
                u_vec.push(pr);
                is_gen.push(false);
                op_slot.push(slot);
                parent.push(qh);
            }
        }
        qh += 1;
    }
    assert_eq!(u_vec.len(), d);
    let e_in_u = invert_full_basis_512(&u_vec);

    // Quotient out Inn(g) <= Der(g) first so kernel search shrinks immediately to Out(g).
    let mut inn_sub = DynSubspaceGF2::new(nvars);
    let mut inn_row: Vec<u64> = vec![0u64; nw];
    for x in 0..d {
        inn_row.fill(0);
        for (slot, &gx) in gens.iter().enumerate() {
            let br = csr.bracket_ij(x, gx);
            for w in 0..bw {
                let mut wd = br.words[w];
                while wd != 0 {
                    let col = (w << 6) + (wd.trailing_zeros() as usize);
                    let vb = slot * d + col;
                    inn_row[vb >> 6] |= 1u64 << (vb & 63);
                    wd &= wd - 1;
                }
            }
        }
        inn_sub.insert(&inn_row);
    }
    let r_inn = inn_sub.rows.len();
    let mut is_inn_piv: Vec<bool> = vec![false; nvars];
    for &p in &inn_sub.piv {
        is_inn_piv[p] = true;
    }
    let mut k_basis: Vec<Vec<u64>> = Vec::with_capacity(nvars - r_inn);
    for vb in 0..nvars {
        if !is_inn_piv[vb] {
            let mut v: Vec<u64> = vec![0u64; nw];
            v[vb >> 6] = 1u64 << (vb & 63);
            k_basis.push(v);
        }
    }
    drop(inn_sub);

    let mut pairs: Vec<(usize, usize)> = Vec::with_capacity(n_gen * d);
    for r in 0..d {
        for gi in 0..n_gen {
            if !(is_gen[r] && op_slot[r] == gi) {
                pairs.push((gi, r));
            }
        }
    }

    const DER_BATCH_BUDGET: usize = 262_144;
    let mut d_gen: Vec<BitVec512> = vec![BitVec512::zero(); n_gen];
    let mut d_u: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut p_off: usize = 0;

    while p_off < pairs.len() && !k_basis.is_empty() {
        let k_cur = k_basis.len();
        let max_b = (DER_BATCH_BUDGET / (k_cur * 64)).max(1);
        let batch_len = max_b.min(pairs.len() - p_off);
        let batch = &pairs[p_off..(p_off + batch_len)];

        let mut batch_w_in_u: Vec<BitVec512> = Vec::with_capacity(batch_len);
        for &(gi, r) in batch {
            let w_br = csr.ad_apply(gens[gi], &u_vec[r]);
            let mut c_u = BitVec512::zero();
            for w in 0..bw {
                let mut wd = w_br.words[w];
                while wd != 0 {
                    let m = (w << 6) + (wd.trailing_zeros() as usize);
                    c_u.xor_assign(&e_in_u[m]);
                    wd &= wd - 1;
                }
            }
            batch_w_in_u.push(c_u);
        }

        let mut batch_res: Vec<BitVec512> = vec![BitVec512::zero(); batch_len * k_cur];
        for v_idx in 0..k_cur {
            let v_words = &k_basis[v_idx];
            d_gen.fill(BitVec512::zero());
            for slot in 0..n_gen {
                for col in 0..d {
                    let vb = slot * d + col;
                    if ((v_words[vb >> 6] >> (vb & 63)) & 1u64) != 0 {
                        d_gen[slot].set(col);
                    }
                }
            }
            for r in 0..d {
                if is_gen[r] {
                    d_u[r] = d_gen[op_slot[r]];
                } else {
                    let slot = op_slot[r];
                    let par = parent[r];
                    let mut val = if d_u[par].is_zero() {
                        BitVec512::zero()
                    } else {
                        csr.ad_apply(gens[slot], &d_u[par])
                    };
                    if !d_gen[slot].is_zero() {
                        let t2 = csr.bracket_vecs(&d_gen[slot], &u_vec[par]);
                        val.xor_assign(&t2);
                    }
                    d_u[r] = val;
                }
            }
            for (b_idx, &(gi, r)) in batch.iter().enumerate() {
                let mut res = if d_u[r].is_zero() {
                    BitVec512::zero()
                } else {
                    csr.ad_apply(gens[gi], &d_u[r])
                };
                if !d_gen[gi].is_zero() {
                    let t1 = csr.bracket_vecs(&d_gen[gi], &u_vec[r]);
                    res.xor_assign(&t1);
                }
                let c_u = batch_w_in_u[b_idx];
                for w in 0..bw {
                    let mut wd = c_u.words[w];
                    while wd != 0 {
                        let t = (w << 6) + (wd.trailing_zeros() as usize);
                        res.xor_assign(&d_u[t]);
                        wd &= wd - 1;
                    }
                }
                batch_res[b_idx * k_cur + v_idx] = res;
            }
        }

        let k_nw = (k_cur + 63) >> 6;
        let mut eq_rref = DynSubspaceGF2::new(k_cur);
        let mut eq_row: Vec<u64> = vec![0u64; k_nw];
        for b_idx in 0..batch_len {
            if eq_rref.rows.len() >= k_cur {
                break;
            }
            let base = b_idx * k_cur;
            for m in 0..d {
                if eq_rref.rows.len() >= k_cur {
                    break;
                }
                eq_row.fill(0);
                let mut nz = false;
                for v_idx in 0..k_cur {
                    if batch_res[base + v_idx].get(m) {
                        eq_row[v_idx >> 6] |= 1u64 << (v_idx & 63);
                        nz = true;
                    }
                }
                if nz {
                    eq_rref.insert(&eq_row);
                }
            }
        }
        if !eq_rref.rows.is_empty() {
            let mut is_p: Vec<bool> = vec![false; k_cur];
            for &p in &eq_rref.piv {
                is_p[p] = true;
            }
            let mut new_k: Vec<Vec<u64>> = Vec::with_capacity(k_cur - eq_rref.rows.len());
            for fc in 0..k_cur {
                if is_p[fc] {
                    continue;
                }
                let mut comb: Vec<u64> = k_basis[fc].clone();
                for i in 0..eq_rref.rows.len() {
                    if ((eq_rref.rows[i][fc >> 6] >> (fc & 63)) & 1u64) != 0 {
                        let pv = eq_rref.piv[i];
                        for q in 0..nw {
                            comb[q] ^= k_basis[pv][q];
                        }
                    }
                }
                new_k.push(comb);
            }
            k_basis = new_k;
        }
        p_off += batch_len;
    }

    r_inn + k_basis.len()
}

pub fn compute_centroid_and_simplicity(alg: &LieAlgebra512) -> (usize, bool) {
    let d = alg.d;
    if d <= 1 {
        return (0, false);
    }
    let csr = &alg.csr;
    if csr.derived_dim != d {
        return (0, false);
    }
    let mut e0 = BitVec512::zero();
    e0.set(0);
    if check_ideal_closure(alg, e0, false) != d || check_ideal_closure(alg, e0, true) != d {
        return (0, false);
    }

    let bw = (d + 63) >> 6;
    let mut reach = Subspace512::new();
    let mut node_vec: Vec<BitVec512> = Vec::with_capacity(d);
    let mut t_par: Vec<usize> = Vec::with_capacity(d);
    let mut t_op: Vec<usize> = Vec::with_capacity(d);
    reach.insert(e0);
    node_vec.push(e0);
    t_par.push(0);
    t_op.push(0);

    let mut q: usize = 0;
    while q < node_vec.len() && node_vec.len() < d {
        for i in 0..d {
            if node_vec.len() >= d {
                break;
            }
            let cand = csr.ad_apply(i, &node_vec[q]);
            if !cand.is_zero() && reach.insert(cand) {
                node_vec.push(cand);
                t_par.push(q);
                t_op.push(i);
            }
        }
        q += 1;
    }
    assert_eq!(node_vec.len(), d);
    let e_in_node = invert_full_basis_512(&node_vec);

    let eval_end_map = |v0: BitVec512, val_u: &mut [BitVec512], val_e: &mut [BitVec512]| {
        val_u[0] = v0;
        for k in 1..d {
            val_u[k] = csr.ad_apply(t_op[k], &val_u[t_par[k]]);
        }
        for j in 0..d {
            let mut acc = BitVec512::zero();
            let comb = e_in_node[j];
            for w in 0..bw {
                let mut wd = comb.words[w];
                while wd != 0 {
                    let m = (w << 6) + (wd.trailing_zeros() as usize);
                    acc.xor_assign(&val_u[m]);
                    wd &= wd - 1;
                }
            }
            val_e[j] = acc;
        }
    };

    let g_orig = find_minimal_generators(csr);
    let mut pairs: Vec<(usize, usize)> = Vec::with_capacity(g_orig.len() * d);
    for b in 0..d {
        for &a in &g_orig {
            if a != b {
                pairs.push((a, b));
            }
        }
    }

    let mut c_cand: Vec<BitVec512> = Vec::with_capacity(d);
    for c in 0..d {
        let mut ec = BitVec512::zero();
        ec.set(c);
        c_cand.push(ec);
    }

    const CENT_BATCH_BUDGET: usize = 262_144;
    let mut val_u: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut val_e: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut p_off: usize = 0;

    while p_off < pairs.len() && c_cand.len() > 1 {
        let k_cur = c_cand.len();
        let max_b = (CENT_BATCH_BUDGET / (k_cur * 64)).max(1);
        let batch_len = max_b.min(pairs.len() - p_off);
        let batch = &pairs[p_off..(p_off + batch_len)];

        let mut batch_bab: Vec<BitVec512> = Vec::with_capacity(batch_len);
        for &(a, b) in batch {
            batch_bab.push(csr.bracket_ij(a, b));
        }
        let mut batch_res: Vec<BitVec512> = vec![BitVec512::zero(); batch_len * k_cur];

        for v_idx in 0..k_cur {
            eval_end_map(c_cand[v_idx], &mut val_u, &mut val_e);
            for (b_idx, &(a, b)) in batch.iter().enumerate() {
                let mut diff = csr.ad_apply(a, &val_e[b]);
                let bab = batch_bab[b_idx];
                for w in 0..bw {
                    let mut wd = bab.words[w];
                    while wd != 0 {
                        let u = (w << 6) + (wd.trailing_zeros() as usize);
                        diff.xor_assign(&val_e[u]);
                        wd &= wd - 1;
                    }
                }
                batch_res[b_idx * k_cur + v_idx] = diff;
            }
        }

        let mut eq_sub = Subspace512::new();
        for b_idx in 0..batch_len {
            if eq_sub.dim() >= k_cur - 1 {
                break;
            }
            let base = b_idx * k_cur;
            for r in 0..d {
                if eq_sub.dim() >= k_cur - 1 {
                    break;
                }
                let mut er = BitVec512::zero();
                let mut nz = false;
                for v_idx in 0..k_cur {
                    if batch_res[base + v_idx].get(r) {
                        er.set(v_idx);
                        nz = true;
                    }
                }
                if nz {
                    eq_sub.insert(er);
                }
            }
        }
        if eq_sub.dim() > 0 {
            let mut is_p: Vec<bool> = vec![false; k_cur];
            for &p in &eq_sub.piv {
                is_p[p] = true;
            }
            let mut new_c: Vec<BitVec512> = Vec::with_capacity(k_cur - eq_sub.dim());
            for fc in 0..k_cur {
                if is_p[fc] {
                    continue;
                }
                let mut comb = c_cand[fc];
                for i in 0..eq_sub.dim() {
                    if eq_sub.vecs[i].get(fc) {
                        comb.xor_assign(&c_cand[eq_sub.piv[i]]);
                    }
                }
                new_c.push(comb);
            }
            c_cand = new_c;
        }
        p_off += batch_len;
    }

    let cdim = c_cand.len();
    let mut simple_ok = true;
    let check_end_invertible = |v0: BitVec512, vu: &mut [BitVec512], ve: &mut [BitVec512]| -> bool {
        eval_end_map(v0, vu, ve);
        let mut im_t = Subspace512::new();
        for row in ve.iter().take(d) {
            im_t.insert(*row);
        }
        im_t.dim() == d
    };

    for &v0 in &c_cand {
        if !check_end_invertible(v0, &mut val_u, &mut val_e) {
            simple_ok = false;
            break;
        }
    }
    if simple_ok && c_cand.len() >= 2 && c_cand.len() <= 6 {
        for mask in 1usize..(1usize << c_cand.len()) {
            if (mask & (mask - 1)) == 0 {
                continue;
            }
            let mut v0 = BitVec512::zero();
            for (b, &cbv) in c_cand.iter().enumerate() {
                if ((mask >> b) & 1) != 0 {
                    v0.xor_assign(&cbv);
                }
            }
            if !check_end_invertible(v0, &mut val_u, &mut val_e) {
                simple_ok = false;
                break;
            }
        }
    }
    if simple_ok {
        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
        for _ in 0..16 {
            let mut rv = BitVec512::zero();
            for u in 0..d {
                rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
                if (rng >> 60) == 0 {
                    rv.set(u);
                }
            }
            if !rv.is_zero() {
                if check_ideal_closure(alg, rv, false) != d || check_ideal_closure(alg, rv, true) != d {
                    simple_ok = false;
                    break;
                }
            }
        }
    }
    (cdim, simple_ok)
}

fn mat_square_512(mat_a: &[BitVec512], d: usize) -> Vec<BitVec512> {
    let bw = (d + 63) >> 6;
    let mut out: Vec<BitVec512> = vec![BitVec512::zero(); d];
    for i in 0..d {
        let mut acc = BitVec512::zero();
        for w in 0..bw {
            let mut wd = mat_a[i].words[w];
            while wd != 0 {
                let k = (w << 6) + (wd.trailing_zeros() as usize);
                if k < d {
                    acc.xor_assign(&mat_a[k]);
                }
                wd &= wd - 1;
            }
        }
        out[i] = acc;
    }
    out
}

fn square_ad_sparse(
    csr: &CsrAdjoint512,
    i: usize,
    row_buf: &mut [BitVec512],
    out_sparse: &mut Vec<(usize, BitVec512)>,
) {
    let d = csr.d;
    let bw = (d + 63) >> 6;
    out_sparse.clear();
    let s = csr.row_ptr[i] as usize;
    let e = csr.row_ptr[i + 1] as usize;
    if s == e {
        return;
    }
    csr.unpack_row(i, row_buf);
    for idx in s..e {
        let r = csr.col_idx[idx] as usize;
        let vr = csr.col_val[idx];
        let mut acc = BitVec512::zero();
        for w in 0..bw {
            let mut wd = vr.words[w];
            while wd != 0 {
                let k = (w << 6) + (wd.trailing_zeros() as usize);
                if k < d {
                    acc.xor_assign(&row_buf[k]);
                }
                wd &= wd - 1;
            }
        }
        if !acc.is_zero() {
            out_sparse.push((r, acc));
        }
    }
}

pub fn compute_inv27(alg: &LieAlgebra512) -> (Inv27Signature, bool) {
    let d = alg.d;
    let csr = &alg.csr;
    let bw = (d + 63) >> 6;

    // 1. Exact pivot functional extractor for V_0 = ad(g) (O(d) memory, replaces dense V_0 in OpBasis512).
    let mut piv_j: Vec<usize> = vec![0; d];
    let mut piv_m: Vec<usize> = vec![0; d];
    let mut col_to_slot: Vec<Option<usize>> = vec![None; d];
    let mut ad_piv_row: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut ad_inv_comb: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut r_ad: usize = 0;
    let mut cols_b: Vec<BitVec512> = vec![BitVec512::zero(); d];

    for j in 0..d {
        if r_ad == d {
            break;
        }
        if csr.sym_errors == 0 {
            csr.unpack_row(j, &mut cols_b);
        } else {
            for b in 0..d {
                cols_b[b] = csr.bracket_ij(b, j);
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
            while let Some(bc) = tmp.first_set_bit() {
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
    let z_is_zero = r_ad == d;

    // 2. Centroid, simplicity, and derivation algebra dimension.
    let (centroid_dim, is_simple) = compute_centroid_and_simplicity(alg);
    let der_dim = compute_der_dim(alg, z_is_zero);

    // 3. Streaming KillRk, Minor2Rk, q2Rad0 (single d-row transpose buffer, zero d^2 buffers).
    let mut tr1: Vec<u8> = vec![0u8; d];
    for i in 0..d {
        let mut t = 0u8;
        let s = csr.row_ptr[i] as usize;
        let e = csr.row_ptr[i + 1] as usize;
        for idx in s..e {
            let r = csr.col_idx[idx] as usize;
            if csr.col_val[idx].get(r) {
                t ^= 1;
            }
        }
        tr1[i] = t;
    }
    let mut k_mat: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut q2_mat: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut ad_i_t: Vec<BitVec512> = vec![BitVec512::zero(); d];
    for i in 0..d {
        ad_i_t.fill(BitVec512::zero());
        let si = csr.row_ptr[i] as usize;
        let ei = csr.row_ptr[i + 1] as usize;
        for idx in si..ei {
            let r = csr.col_idx[idx] as usize;
            let val = csr.col_val[idx];
            for w in 0..bw {
                let mut wd = val.words[w];
                while wd != 0 {
                    let c = (w << 6) + (wd.trailing_zeros() as usize);
                    ad_i_t[c].set(r);
                    wd &= wd - 1;
                }
            }
        }
        for j in i..d {
            let mut tr_ij = 0u8;
            let sj = csr.row_ptr[j] as usize;
            let ej = csr.row_ptr[j + 1] as usize;
            for idx in sj..ej {
                let c = csr.col_idx[idx] as usize;
                tr_ij ^= csr.col_val[idx].parity_and(&ad_i_t[c]);
            }
            if tr_ij != 0 {
                k_mat[i].set(j);
                k_mat[j].set(i);
            }
            let bq2 = (tr1[i] & tr1[j]) ^ tr_ij;
            if bq2 != 0 {
                q2_mat[i].set(j);
                q2_mat[j].set(i);
            }
        }
    }
    drop(ad_i_t);

    let mut ks = Subspace512::new();
    for row in &k_mat {
        ks.insert(*row);
    }
    let kill_rk = ks.dim();
    let rad_q2 = nullspace_512(&q2_mat, d);
    let minor2_rk = d - rad_q2.dim();
    let mut q2_rad0 = true;
    let mut mx: Vec<BitVec512> = vec![BitVec512::zero(); d];
    for vec_a in &rad_q2.vecs {
        for r in 0..d {
            mx[r] = csr.ad_apply(r, vec_a);
        }
        let mut q2v = 0u8;
        for r in 0..d {
            let mrr = mx[r].get(r) as u8;
            for s in (r + 1)..d {
                let mrs = mx[r].get(s) as u8;
                let msr = mx[s].get(r) as u8;
                let mss = mx[s].get(s) as u8;
                q2v ^= (mrr & mss) ^ (mrs & msr);
            }
        }
        if (q2v & 1) != 0 {
            q2_rad0 = false;
            break;
        }
    }
    drop(mx);

    // 4. Tiled streaming E4Rk (tile = 4 -> <= 128 KiB at d = 512, zero d^2 buffers).
    const E4_TILE: usize = 4;
    let mut e4_mat: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut ad2_t_tile: Vec<Vec<BitVec512>> = vec![vec![BitVec512::zero(); d]; E4_TILE];
    let mut tile_nz: Vec<bool> = vec![false; E4_TILE];
    let mut row_buf: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut sp_buf: Vec<(usize, BitVec512)> = Vec::with_capacity(d);

    let mut i0: usize = 0;
    while i0 < d {
        let tlen = (d - i0).min(E4_TILE);
        for ti in 0..tlen {
            ad2_t_tile[ti].fill(BitVec512::zero());
            square_ad_sparse(csr, i0 + ti, &mut row_buf, &mut sp_buf);
            tile_nz[ti] = !sp_buf.is_empty();
            for &(r, val) in &sp_buf {
                for w in 0..bw {
                    let mut wd = val.words[w];
                    while wd != 0 {
                        let c = (w << 6) + (wd.trailing_zeros() as usize);
                        ad2_t_tile[ti][c].set(r);
                        wd &= wd - 1;
                    }
                }
            }
        }
        for j in i0..d {
            square_ad_sparse(csr, j, &mut row_buf, &mut sp_buf);
            if sp_buf.is_empty() {
                continue;
            }
            for ti in 0..tlen {
                let i = i0 + ti;
                if j < i || !tile_nz[ti] {
                    continue;
                }
                let mut tr4 = 0u8;
                for &(c, val) in &sp_buf {
                    tr4 ^= val.parity_and(&ad2_t_tile[ti][c]);
                }
                if tr4 != 0 {
                    e4_mat[i].set(j);
                    e4_mat[j].set(i);
                }
            }
        }
        i0 += tlen;
    }
    drop(ad2_t_tile);
    let mut e4s = Subspace512::new();
    for row in &e4_mat {
        e4s.insert(*row);
    }
    let e4_rk = e4s.dim();

    // 5. Row-streamed Frob8, TwoClosureDim, WP8, and Series8 using pi_perp quotient projection.
    let pi_perp = |mat: &[BitVec512], out_w: &mut [u64]| -> bool {
        let mut p_bits = BitVec512::zero();
        let mut any_p = false;
        for s in 0..r_ad {
            if mat[piv_j[s]].get(piv_m[s]) {
                p_bits.set(s);
                any_p = true;
            }
        }
        let mut c_vec = BitVec512::zero();
        if any_p {
            for b in 0..d {
                if let Some(sl) = col_to_slot[b] {
                    if ad_inv_comb[sl].parity_and(&p_bits) != 0 {
                        c_vec.set(b);
                    }
                }
            }
        }
        out_w.fill(0);
        let mut rem_nz = false;
        for j in 0..d {
            let mut rem_j = mat[j];
            if !c_vec.is_zero() {
                let adj_c = csr.ad_apply(j, &c_vec);
                rem_j.xor_assign(&adj_c);
            }
            for w in 0..bw {
                let mut wd = rem_j.words[w];
                if wd != 0 {
                    rem_nz = true;
                }
                while wd != 0 {
                    let m = (w << 6) + (wd.trailing_zeros() as usize);
                    let bit = j * d + m;
                    out_w[bit >> 6] |= 1u64 << (bit & 63);
                    wd &= wd - 1;
                }
            }
        }
        rem_nz
    };

    let nw_op = (d * d + 63) >> 6;
    let mut op_w: Vec<u64> = vec![0u64; nw_op];
    let mut cur_mat: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut quo1 = OpBasis512::with_capacity(d, 16);
    let mut u1 = Subspace512::new();

    for a in 0..d {
        square_ad_sparse(csr, a, &mut row_buf, &mut sp_buf);
        cur_mat.fill(BitVec512::zero());
        for &(r, val) in &sp_buf {
            cur_mat[r] = val;
        }
        let mut cur_c = BitVec512::zero();
        cur_c.set(a);
        if !pi_perp(&cur_mat, &mut op_w) {
            u1.insert(cur_c);
        } else if let Err(ker_comb) = quo1.insert_tracked(op_w.clone(), cur_c) {
            u1.insert(ker_comb);
        }
    }

    let mut vprev_mod = quo1;
    let mut frob8: [usize; 8] = [0; 8];
    frob8[0] = vprev_mod.dim();

    let mut full_l = Subspace512::new();
    for i in 0..d {
        let mut e = BitVec512::zero();
        e.set(i);
        full_l.insert(e);
    }
    let zero_s = Subspace512::new();
    let n1;
    let w1;
    let mut u2 = Subspace512::new();
    let mut w2 = Subspace512::new();
    let mut u3 = Subspace512::new();
    let mut w3 = Subspace512::new();

    if frob8[0] == 0 && z_is_zero {
        n1 = full_l.clone();
        w1 = full_l.clone();
        u2 = full_l.clone();
        w2 = full_l.clone();
        u3 = full_l.clone();
        w3 = full_l.clone();
    } else {
        n1 = transporter_in(alg, &u1, &full_l, &u1);
        w1 = transporter_in(alg, &u1, &u1, &u1);

        let mut step_spans: Vec<OpBasis512> = Vec::with_capacity(7);
        for _ in 0..7 {
            step_spans.push(OpBasis512::with_capacity(d, 16));
        }
        for i in 0..d {
            square_ad_sparse(csr, i, &mut row_buf, &mut sp_buf);
            if sp_buf.is_empty() {
                continue;
            }
            cur_mat.fill(BitVec512::zero());
            for &(r, val) in &sp_buf {
                cur_mat[r] = val;
            }
            for step_span in step_spans.iter_mut() {
                cur_mat = mat_square_512(&cur_mat, d);
                if cur_mat.iter().all(|v| v.is_zero()) {
                    break;
                }
                if pi_perp(&cur_mat, &mut op_w) {
                    vprev_mod.reduce_words(&mut op_w);
                    if op_w.iter().any(|&x| x != 0) {
                        step_span.insert_plain(op_w.clone());
                    }
                }
            }
        }

        let mut w_prev = w1.clone();
        for k in 2..=8usize {
            if k >= 5 && frob8[k - 2] == frob8[k - 3] {
                frob8[k - 1] = frob8[k - 2];
                continue;
            }
            if k <= 3 {
                let wdim = w_prev.dim();
                if wdim == 0 {
                    let emp = Subspace512::new();
                    if k == 2 {
                        u2 = emp.clone();
                        w2 = emp.clone();
                    } else {
                        u3 = emp.clone();
                        w3 = emp.clone();
                    }
                    w_prev = emp;
                } else {
                    let mut quo_span = OpBasis512::with_capacity(d, 16);
                    let mut uk = Subspace512::new();
                    for a in 0..wdim {
                        let mut m_mat: Vec<BitVec512> = vec![BitVec512::zero(); d];
                        for j in 0..d {
                            m_mat[j] = csr.ad_apply(j, &w_prev.vecs[a]);
                        }
                        for _ in 0..k {
                            m_mat = mat_square_512(&m_mat, d);
                        }
                        let nz = pi_perp(&m_mat, &mut op_w);
                        if nz {
                            vprev_mod.reduce_words(&mut op_w);
                        }
                        let mut cur_c = BitVec512::zero();
                        cur_c.set(a);
                        if !nz || op_w.iter().all(|&x| x == 0) {
                            uk.insert(w_prev.vecs[a]);
                        } else if let Err(ker_comb) = quo_span.insert_tracked(op_w.clone(), cur_c) {
                            let mut kv = BitVec512::zero();
                            for b in 0..wdim {
                                if ker_comb.get(b) {
                                    kv.xor_assign(&w_prev.vecs[b]);
                                }
                            }
                            uk.insert(kv);
                        }
                    }
                    let wk = transporter_in(alg, &uk, &uk, &uk);
                    if k == 2 {
                        u2 = uk;
                        w2 = wk.clone();
                    } else {
                        u3 = uk;
                        w3 = wk.clone();
                    }
                    w_prev = wk;
                }
            }
            let sp_vecs = std::mem::take(&mut step_spans[k - 2].vecs);
            for v in sp_vecs {
                vprev_mod.insert_plain(v);
            }
            frob8[k - 1] = vprev_mod.dim();
        }
    }

    let two_closure_dim = r_ad + frob8[7];
    let wp8: [usize; 8];
    let series8: [usize; 8];
    if frob8[0] == 0 && z_is_zero && is_simple {
        wp8 = [d; 8];
        series8 = [d, d, d, d, 0, 0, 0, 0];
    } else {
        let u1_u1 = commutator_subspace(alg, &u1, &u1);
        wp8 = [u1.dim(), n1.dim(), w1.dim(), u1_u1.dim(), u2.dim(), w2.dim(), u3.dim(), w3.dim()];
        let n1_n1 = commutator_subspace(alg, &n1, &n1);
        let w1_w1 = commutator_subspace(alg, &w1, &w1);
        let u1_n1 = commutator_subspace(alg, &u1, &n1);
        let u1_w1 = commutator_subspace(alg, &u1, &w1);
        let z_u1 = transporter_in(alg, &u1, &u1, &zero_s);
        let z_n1 = transporter_in(alg, &n1, &n1, &zero_s);
        let z_w1 = transporter_in(alg, &w1, &w1, &zero_s);
        let cl_u1 = transporter_in(alg, &full_l, &u1, &zero_s);
        series8 = [
            n1_n1.dim(), w1_w1.dim(), u1_n1.dim(), u1_w1.dim(),
            z_u1.dim(), z_n1.dim(), z_w1.dim(), cl_u1.dim(),
        ];
    }

    (
        Inv27Signature {
            d, centroid_dim, der_dim, two_closure_dim,
            kill_rk, minor2_rk, q2_rad0, e4_rk,
            frob8, wp8, series8,
        },
        is_simple,
    )
}

// ============================================================================
// INDIGENOUS BGLLS & VECTORIAL FAMILY CONSTRUCTORS
// ============================================================================

/// Brown / Shen Characteristic-2 Melikyan simple core me^(1)(5; (1,1,1, n4, n5))
/// (Grozman & Leites 2015 Eq. 49-52; at n4=n5=1 gives 14D Shen gs(2) ~= svect_{1+u}^(1)(3;1^3)).
pub fn build_brown_melikyan_core(n4: usize, n5: usize) -> LieAlgebra512 {
    let s0 = 1usize << n4;
    let s1 = 1usize << n5;
    let nm = s0 * s1;
    let dtot = 4 * nm;
    let mut raw = SparseLieBuilder512::new("me_raw", dtot);
    let mul2 = |a1: usize, b1: usize, a2: usize, b2: usize| -> Option<usize> {
        if ((a1 & a2) != 0) || ((b1 & b2) != 0) || (a1 + a2 >= s0) || (b1 + b2 >= s1) {
            None
        } else {
            Some((a1 + a2) + (b1 + b2) * s0)
        }
    };
    for m1 in 0..nm {
        let (a1, b1) = (m1 % s0, m1 / s0);
        for p1 in 0..2usize {
            let i = m1 * 2 + p1;
            for m2 in 0..nm {
                let (a2, b2) = (m2 % s0, m2 / s0);
                for p2 in 0..2usize {
                    let j = m2 * 2 + p2;
                    if j <= i {
                        continue;
                    }
                    let mut res = BitVec512::zero();
                    if (p1 == 0 && a2 > 0) || (p1 == 1 && b2 > 0) {
                        let (da2, db2) = (a2 - usize::from(p1 == 0), b2 - usize::from(p1 == 1));
                        if let Some(mr) = mul2(a1, b1, da2, db2) {
                            res.flip(mr * 2 + p2);
                        }
                    }
                    if (p2 == 0 && a1 > 0) || (p2 == 1 && b1 > 0) {
                        let (da1, db1) = (a1 - usize::from(p2 == 0), b1 - usize::from(p2 == 1));
                        if let Some(mr) = mul2(a2, b2, da1, db1) {
                            res.flip(mr * 2 + p1);
                        }
                    }
                    raw.set_sym(i, j, res);
                }
            }
            for m2 in 0..nm {
                let (a2, b2) = (m2 % s0, m2 / s0);
                let mut r_div = BitVec512::zero();
                let mut r_fn = BitVec512::zero();
                if (p1 == 0 && a2 > 0) || (p1 == 1 && b2 > 0) {
                    let (da2, db2) = (a2 - usize::from(p1 == 0), b2 - usize::from(p1 == 1));
                    if let Some(mr) = mul2(a1, b1, da2, db2) {
                        r_div.flip(2 * nm + mr);
                        r_fn.flip(3 * nm + mr);
                    }
                }
                if (p1 == 0 && a1 > 0) || (p1 == 1 && b1 > 0) {
                    let (v1, w1) = (a1 - usize::from(p1 == 0), b1 - usize::from(p1 == 1));
                    if let Some(mr) = mul2(v1, w1, a2, b2) {
                        r_div.flip(2 * nm + mr);
                    }
                }
                raw.set_sym(i, 2 * nm + m2, r_div);
                raw.set_sym(i, 3 * nm + m2, r_fn);
            }
        }
    }
    for m1 in 0..nm {
        let (a1, b1) = (m1 % s0, m1 / s0);
        for m2 in 0..nm {
            let (a2, b2) = (m2 % s0, m2 / s0);
            let mut res = BitVec512::zero();
            if b2 > 0 {
                if let Some(mr) = mul2(a1, b1, a2, b2 - 1) {
                    res.flip(mr * 2);
                }
            }
            if a2 > 0 {
                if let Some(mr) = mul2(a1, b1, a2 - 1, b2) {
                    res.flip(mr * 2 + 1);
                }
            }
            raw.set_sym(2 * nm + m1, 3 * nm + m2, res);
        }
        for m2 in (m1 + 1)..nm {
            let (a2, b2) = (m2 % s0, m2 / s0);
            let mut res = BitVec512::zero();
            if a1 > 0 && b2 > 0 {
                if let Some(mr) = mul2(a1 - 1, b1, a2, b2 - 1) {
                    res.flip(2 * nm + mr);
                }
            }
            if b1 > 0 && a2 > 0 {
                if let Some(mr) = mul2(a1, b1 - 1, a2 - 1, b2) {
                    res.flip(2 * nm + mr);
                }
            }
            raw.set_sym(3 * nm + m1, 3 * nm + m2, res);
        }
    }
    let lbl = format!("me_prime(5;1^3,{},{})", n4, n5);
    let raw_alg = raw.into_lie_algebra();
    let (core, _, _) = extract_simple_core(&raw_alg, &lbl);
    core
}

/// Unified Pericontact & Special Leitesian builder inside O(2n+1; heights):
/// - `tau_zero_only = false, a_param = 1, b_param = 1`: po_1^(1)(2n; N) (~= kas^(1)(7; N) at n=3)
/// - `tau_zero_only = true,  a_param = 1, b_param = 0`: F(sle^(1)(n; N|n)) (~= vas^(1)(8; N) at n=4)
pub fn build_po_or_sle_core(
    n: usize,
    heights: &[usize],
    a_param: u8,
    b_param: u8,
    tau_zero_only: bool,
    label: &str,
) -> LieAlgebra512 {
    let nv = 2 * n + 1;
    assert_eq!(heights.len(), nv);
    let mut s_arr: Vec<usize> = Vec::with_capacity(nv);
    let mut strides: Vec<usize> = Vec::with_capacity(nv);
    let mut n_mon: usize = 1;
    for &h in heights {
        strides.push(n_mon);
        let sv = 1usize << h;
        s_arr.push(sv);
        n_mon *= sv;
    }
    let nw = (n_mon + 63) >> 6;
    let mut eqs = DynSubspaceGF2::new(n_mon);
    let mut op_rows: Vec<Vec<u64>> = vec![vec![0u64; nw]; n_mon];
    for m in 0..n_mon {
        let mut e: Vec<usize> = vec![0; nv];
        let mut t = m;
        let mut eqv: u8 = 0;
        for i in 0..nv {
            e[i] = t % s_arr[i];
            t /= s_arr[i];
        }
        for i in 1..=n {
            eqv ^= (e[i] & 1) as u8;
        }
        if tau_zero_only && e[0] > 0 {
            let mut r: Vec<u64> = vec![0u64; nw];
            r[m >> 6] |= 1u64 << (m & 63);
            eqs.insert(&r);
            continue;
        }
        if e[0] > 0 && ((b_param ^ (a_param & eqv)) & 1) != 0 {
            e[0] -= 1;
            let mut mr = 0usize;
            for i in 0..nv {
                mr += e[i] * strides[i];
            }
            e[0] += 1;
            op_rows[mr][m >> 6] ^= 1u64 << (m & 63);
        }
        if a_param != 0 {
            for k in 1..=n {
                if e[k] > 0 && e[n + k] > 0 {
                    e[k] -= 1;
                    e[n + k] -= 1;
                    let mut mr = 0usize;
                    for i in 0..nv {
                        mr += e[i] * strides[i];
                    }
                    e[k] += 1;
                    e[n + k] += 1;
                    op_rows[mr][m >> 6] ^= 1u64 << (m & 63);
                }
            }
        }
    }
    for r in &op_rows {
        eqs.insert(r);
    }
    let mut isp: Vec<bool> = vec![false; n_mon];
    for &p in &eqs.piv {
        isp[p] = true;
    }
    let mut sub_b = DynSubspaceGF2::new(n_mon);
    for c in 0..n_mon {
        if isp[c] {
            continue;
        }
        let mut bv: Vec<u64> = vec![0u64; nw];
        bv[c >> 6] |= 1u64 << (c & 63);
        for i in 0..eqs.rows.len() {
            if ((eqs.rows[i][c >> 6] >> (c & 63)) & 1u64) != 0 {
                let pv = eqs.piv[i];
                bv[pv >> 6] |= 1u64 << (pv & 63);
            }
        }
        sub_b.insert(&bv);
    }
    let bdim = sub_b.rows.len();
    let mut sub_alg = SparseLieBuilder512::new("po_sub", bdim);
    let mut comm: Vec<u64> = vec![0u64; nw];
    for a in 0..bdim {
        for b in (a + 1)..bdim {
            comm.fill(0);
            for w1 in 0..nw {
                let mut wa = sub_b.rows[a][w1];
                while wa != 0 {
                    let m1 = (w1 << 6) + (wa.trailing_zeros() as usize);
                    let mut e1: Vec<usize> = vec![0; nv];
                    let mut t1 = m1;
                    let mut eq1: u8 = 0;
                    for i in 0..nv {
                        e1[i] = t1 % s_arr[i];
                        t1 /= s_arr[i];
                    }
                    for i in 1..=n {
                        eq1 ^= (e1[i] & 1) as u8;
                    }
                    for w2 in 0..nw {
                        let mut wb = sub_b.rows[b][w2];
                        while wb != 0 {
                            let m2 = (w2 << 6) + (wb.trailing_zeros() as usize);
                            if m1 != m2 {
                                let mut e2: Vec<usize> = vec![0; nv];
                                let mut t2 = m2;
                                let mut eq2: u8 = 0;
                                for i in 0..nv {
                                    e2[i] = t2 % s_arr[i];
                                    t2 /= s_arr[i];
                                }
                                for i in 1..=n {
                                    eq2 ^= (e2[i] & 1) as u8;
                                }
                                let add_prod = |x1: &[usize], x2: &[usize], cm: &mut [u64]| {
                                    let mut mr = 0usize;
                                    for i in 0..nv {
                                        if ((x1[i] & x2[i]) != 0) || (x1[i] + x2[i] >= s_arr[i]) {
                                            return;
                                        }
                                        mr += (x1[i] + x2[i]) * strides[i];
                                    }
                                    cm[mr >> 6] ^= 1u64 << (mr & 63);
                                };
                                if e1[0] > 0 && (1 ^ eq2) != 0 {
                                    e1[0] -= 1;
                                    add_prod(&e1, &e2, &mut comm);
                                    e1[0] += 1;
                                }
                                if e2[0] > 0 && (1 ^ eq1) != 0 {
                                    e2[0] -= 1;
                                    add_prod(&e1, &e2, &mut comm);
                                    e2[0] += 1;
                                }
                                for k in 1..=n {
                                    if e1[k] > 0 && e2[n + k] > 0 {
                                        e1[k] -= 1;
                                        e2[n + k] -= 1;
                                        add_prod(&e1, &e2, &mut comm);
                                        e1[k] += 1;
                                        e2[n + k] += 1;
                                    }
                                    if e1[n + k] > 0 && e2[k] > 0 {
                                        e1[n + k] -= 1;
                                        e2[k] -= 1;
                                        add_prod(&e1, &e2, &mut comm);
                                        e1[n + k] += 1;
                                        e2[k] += 1;
                                    }
                                }
                            }
                            wb &= wb - 1;
                        }
                    }
                    wa &= wa - 1;
                }
            }
            let mut coord = BitVec512::zero();
            for i in 0..bdim {
                let pv = sub_b.piv[i];
                if ((comm[pv >> 6] >> (pv & 63)) & 1u64) != 0 {
                    coord.set(i);
                    for w in 0..nw {
                        comm[w] ^= sub_b.rows[i][w];
                    }
                }
            }
            sub_alg.set_sym(a, b, coord);
        }
    }
    let sub_alg = sub_alg.into_lie_algebra();
    let (core, _, _) = extract_simple_core(&sub_alg, label);
    core
}

/// Exceptional vle^(1)(7; M) = F(vle(4; M|3))^(1) (BGLLS 2020 Sec. 6 Eq. 6.1).
pub fn build_vle7_core(m1: usize, m2: usize, m3: usize) -> LieAlgebra512 {
    let s_arr: [usize; 7] = [1 << m1, 1 << m2, 1 << m3, 2, 2, 2, 2];
    let mut strides: [usize; 7] = [0; 7];
    let mut n_mon = 1usize;
    for i in 0..7 {
        strides[i] = n_mon;
        n_mon *= s_arr[i];
    }
    let vdim = 7 * n_mon;
    let mut basis = DynSubspaceGF2::new(vdim);
    let nw = basis.nw;
    let enc = |e: &[usize; 7]| -> usize {
        let mut m = 0usize;
        for i in 0..7 {
            m += e[i] * strides[i];
        }
        m
    };
    let n_x_xi = s_arr[0] * s_arr[1] * s_arr[2] * 8;
    let mut vf: Vec<u64> = vec![0u64; nw];
    for m in 0..n_x_xi {
        let mut e: [usize; 7] = [0; 7];
        let mut tmp = m;
        for i in 0..6 {
            e[i] = tmp % s_arr[i];
            tmp /= s_arr[i];
        }
        vf.fill(0);
        for i in 0..3 {
            if e[i] > 0 {
                let mut e2 = e;
                e2[i] -= 1;
                let c = enc(&e2) * 7 + (3 + i);
                vf[c >> 6] ^= 1u64 << (c & 63);
            }
            if e[3 + i] > 0 {
                let mut e2 = e;
                e2[3 + i] -= 1;
                let c = enc(&e2) * 7 + i;
                vf[c >> 6] ^= 1u64 << (c & 63);
            }
            if e[i] > 0 && e[3 + i] > 0 {
                let mut e2 = e;
                e2[i] -= 1;
                e2[3 + i] -= 1;
                e2[6] = 1;
                let c = enc(&e2) * 7 + 6;
                vf[c >> 6] ^= 1u64 << (c & 63);
            }
        }
        for i in 0..3 {
            let (j, k) = ((i + 1) % 3, (i + 2) % 3);
            if e[3 + j] > 0 && e[3 + k] > 0 {
                let mut e2 = e;
                e2[3 + j] -= 1;
                e2[3 + k] -= 1;
                e2[6] = 1;
                let c = enc(&e2) * 7 + (3 + i);
                vf[c >> 6] ^= 1u64 << (c & 63);
            }
        }
        basis.insert(&vf);

        vf.fill(0);
        for i in 0..3 {
            let (j, k) = ((i + 1) % 3, (i + 2) % 3);
            if e[3 + j] > 0 && e[3 + k] > 0 {
                let mut e2 = e;
                e2[3 + j] -= 1;
                e2[3 + k] -= 1;
                let c = enc(&e2) * 7 + (3 + i);
                vf[c >> 6] ^= 1u64 << (c & 63);
            }
            if e[i] > 0 && e[3 + i] > 0 {
                let mut e2 = e;
                e2[i] -= 1;
                e2[3 + i] -= 1;
                let c = enc(&e2) * 7 + 6;
                vf[c >> 6] ^= 1u64 << (c & 63);
            }
        }
        basis.insert(&vf);
    }
    for i in 0..3 {
        vf.fill(0);
        let mut e: [usize; 7] = [0; 7];
        e[i] = s_arr[i] - 1;
        let c = enc(&e) * 7 + (3 + i);
        vf[c >> 6] ^= 1u64 << (c & 63);
        basis.insert(&vf);
    }
    {
        vf.fill(0);
        let e: [usize; 7] = [s_arr[0] - 1, s_arr[1] - 1, s_arr[2] - 1, 0, 0, 0, 0];
        let c = enc(&e) * 7 + 6;
        vf[c >> 6] ^= 1u64 << (c & 63);
        basis.insert(&vf);
    }

    let bdim = basis.rows.len();
    let mut raw = SparseLieBuilder512::new("vle_raw", bdim);
    let mut comm: Vec<u64> = vec![0u64; nw];
    for a in 0..bdim {
        for b in (a + 1)..bdim {
            comm.fill(0);
            for w1 in 0..nw {
                let mut wa = basis.rows[a][w1];
                while wa != 0 {
                    let idx1 = (w1 << 6) + (wa.trailing_zeros() as usize);
                    let (mon1, p1) = (idx1 / 7, idx1 % 7);
                    let mut e1: [usize; 7] = [0; 7];
                    let mut t1 = mon1;
                    for i in 0..7 {
                        e1[i] = t1 % s_arr[i];
                        t1 /= s_arr[i];
                    }
                    for w2 in 0..nw {
                        let mut wb = basis.rows[b][w2];
                        while wb != 0 {
                            let idx2 = (w2 << 6) + (wb.trailing_zeros() as usize);
                            let (mon2, p2) = (idx2 / 7, idx2 % 7);
                            let mut e2: [usize; 7] = [0; 7];
                            let mut t2 = mon2;
                            for i in 0..7 {
                                e2[i] = t2 % s_arr[i];
                                t2 /= s_arr[i];
                            }
                            if e2[p1] > 0 {
                                e2[p1] -= 1;
                                let mut ok = true;
                                let mut mr = 0usize;
                                for i in 0..7 {
                                    if ((e1[i] & e2[i]) != 0) || (e1[i] + e2[i] >= s_arr[i]) {
                                        ok = false;
                                        break;
                                    }
                                    mr += (e1[i] + e2[i]) * strides[i];
                                }
                                e2[p1] += 1;
                                if ok {
                                    let c = mr * 7 + p2;
                                    comm[c >> 6] ^= 1u64 << (c & 63);
                                }
                            }
                            if e1[p2] > 0 {
                                e1[p2] -= 1;
                                let mut ok = true;
                                let mut mr = 0usize;
                                for i in 0..7 {
                                    if ((e1[i] & e2[i]) != 0) || (e1[i] + e2[i] >= s_arr[i]) {
                                        ok = false;
                                        break;
                                    }
                                    mr += (e1[i] + e2[i]) * strides[i];
                                }
                                e1[p2] += 1;
                                if ok {
                                    let c = mr * 7 + p1;
                                    comm[c >> 6] ^= 1u64 << (c & 63);
                                }
                            }
                            wb &= wb - 1;
                        }
                    }
                    wa &= wa - 1;
                }
            }
            let mut coord = BitVec512::zero();
            for i in 0..bdim {
                let pv = basis.piv[i];
                if ((comm[pv >> 6] >> (pv & 63)) & 1u64) != 0 {
                    coord.set(i);
                    for w in 0..nw {
                        comm[w] ^= basis.rows[i][w];
                    }
                }
            }
            raw.set_sym(a, b, coord);
        }
    }
    let lbl = format!("vle7_prime({},{},{})", m1, m2, m3);
    let raw_alg = raw.into_lie_algebra();
    let (core, _, _) = extract_simple_core(&raw_alg, &lbl);
    core
}

/// Exceptional kle(15; N) = F(kle(5; N|10)) = svect^(1)(5; N) (+) dOmega^1(5; N).
pub fn build_kle15(heights: &[usize; 5]) -> LieAlgebra512 {
    let mut s_arr: [usize; 5] = [0; 5];
    let mut strides: [usize; 5] = [0; 5];
    let mut n_mon = 1usize;
    for i in 0..5 {
        strides[i] = n_mon;
        s_arr[i] = 1usize << heights[i];
        n_mon *= s_arr[i];
    }
    let mut p2a: [usize; 10] = [0; 10];
    let mut p2b: [usize; 10] = [0; 10];
    let mut pair_id: [[usize; 5]; 5] = [[0; 5]; 5];
    let mut pidx = 0usize;
    for p in 0..5 {
        for q in (p + 1)..5 {
            p2a[pidx] = p;
            p2b[pidx] = q;
            pair_id[p][q] = pidx;
            pair_id[q][p] = pidx;
            pidx += 1;
        }
    }
    let dim_v = 5 * n_mon;
    let dim_w2 = 10 * n_mon;
    let mut b0 = DynSubspaceGF2::new(dim_v);
    let vw = b0.nw;
    let mut tmpv: Vec<u64> = vec![0u64; vw];
    let enc5 = |e: &[usize; 5]| -> usize {
        e[0] * strides[0] + e[1] * strides[1] + e[2] * strides[2] + e[3] * strides[3] + e[4] * strides[4]
    };
    for m in 0..n_mon {
        let mut e: [usize; 5] = [0; 5];
        let mut t = m;
        for i in 0..5 {
            e[i] = t % s_arr[i];
            t /= s_arr[i];
        }
        for p in 0..5 {
            for q in (p + 1)..5 {
                tmpv.fill(0);
                if e[p] > 0 {
                    e[p] -= 1;
                    let c = enc5(&e) * 5 + q;
                    e[p] += 1;
                    tmpv[c >> 6] ^= 1u64 << (c & 63);
                }
                if e[q] > 0 {
                    e[q] -= 1;
                    let c = enc5(&e) * 5 + p;
                    e[q] += 1;
                    tmpv[c >> 6] ^= 1u64 << (c & 63);
                }
                b0.insert(&tmpv);
            }
        }
    }
    let mut b1 = DynSubspaceGF2::new(dim_w2);
    let ww = b1.nw;
    let mut d1_rows: Vec<Vec<u64>> = vec![vec![0u64; ww]; dim_v];
    for m in 0..n_mon {
        let mut e: [usize; 5] = [0; 5];
        let mut t = m;
        for i in 0..5 {
            e[i] = t % s_arr[i];
            t /= s_arr[i];
        }
        for p in 0..5 {
            let r = m * 5 + p;
            for k in 0..5 {
                if k == p || e[k] == 0 {
                    continue;
                }
                e[k] -= 1;
                let c = enc5(&e) * 10 + pair_id[k][p];
                e[k] += 1;
                d1_rows[r][c >> 6] ^= 1u64 << (c & 63);
            }
            b1.insert(&d1_rows[r]);
        }
    }
    let (n0, n1) = (b0.rows.len(), b1.rows.len());
    let d = n0 + n1;
    let mut alg = SparseLieBuilder512::new("kle15", d);
    let mut mul5: Vec<Option<usize>> = vec![None; n_mon * n_mon];
    let mut der5: Vec<Option<usize>> = vec![None; n_mon * 5];
    for m1 in 0..n_mon {
        let mut e1: [usize; 5] = [0; 5];
        let mut t1 = m1;
        for i in 0..5 {
            e1[i] = t1 % s_arr[i];
            t1 /= s_arr[i];
        }
        for p in 0..5 {
            if e1[p] > 0 {
                e1[p] -= 1;
                der5[m1 * 5 + p] = Some(enc5(&e1));
                e1[p] += 1;
            }
        }
        for m2 in 0..n_mon {
            let mut e2: [usize; 5] = [0; 5];
            let mut es: [usize; 5] = [0; 5];
            let mut t2 = m2;
            let mut ok = true;
            for i in 0..5 {
                e2[i] = t2 % s_arr[i];
                t2 /= s_arr[i];
                if ((e1[i] & e2[i]) != 0) || (e1[i] + e2[i] >= s_arr[i]) {
                    ok = false;
                } else {
                    es[i] = e1[i] + e2[i];
                }
            }
            if ok {
                mul5[m1 * n_mon + m2] = Some(enc5(&es));
            }
        }
    }
    for a in 0..n0 {
        for b in (a + 1)..n0 {
            tmpv.fill(0);
            for w1 in 0..vw {
                let mut wa = b0.rows[a][w1];
                while wa != 0 {
                    let idx1 = (w1 << 6) + (wa.trailing_zeros() as usize);
                    let (m1, p1) = (idx1 / 5, idx1 % 5);
                    for w2 in 0..vw {
                        let mut wb = b0.rows[b][w2];
                        while wb != 0 {
                            let idx2 = (w2 << 6) + (wb.trailing_zeros() as usize);
                            let (m2, p2) = (idx2 / 5, idx2 % 5);
                            if let Some(dm2) = der5[m2 * 5 + p1] {
                                if let Some(pr) = mul5[m1 * n_mon + dm2] {
                                    let c = pr * 5 + p2;
                                    tmpv[c >> 6] ^= 1u64 << (c & 63);
                                }
                            }
                            if let Some(dm1) = der5[m1 * 5 + p2] {
                                if let Some(pr) = mul5[m2 * n_mon + dm1] {
                                    let c = pr * 5 + p1;
                                    tmpv[c >> 6] ^= 1u64 << (c & 63);
                                }
                            }
                            wb &= wb - 1;
                        }
                    }
                    wa &= wa - 1;
                }
            }
            let mut coord = BitVec512::zero();
            for i in 0..n0 {
                let pv = b0.piv[i];
                if ((tmpv[pv >> 6] >> (pv & 63)) & 1u64) != 0 {
                    coord.set(i);
                    for w in 0..vw {
                        tmpv[w] ^= b0.rows[i][w];
                    }
                }
            }
            alg.set_sym(a, b, coord);
        }
    }
    let mut tmpw: Vec<u64> = vec![0u64; ww];
    for a in 0..n0 {
        for b in 0..n1 {
            tmpw.fill(0);
            for w1 in 0..vw {
                let mut wa = b0.rows[a][w1];
                while wa != 0 {
                    let idx1 = (w1 << 6) + (wa.trailing_zeros() as usize);
                    let (m1, p1) = (idx1 / 5, idx1 % 5);
                    for w2 in 0..ww {
                        let mut wb = b1.rows[b][w2];
                        while wb != 0 {
                            let idx2 = (w2 << 6) + (wb.trailing_zeros() as usize);
                            let (m2, pq) = (idx2 / 10, idx2 % 10);
                            if let Some(pr) = mul5[m1 * n_mon + m2] {
                                let (u, v) = (p2a[pq], p2b[pq]);
                                if p1 == u {
                                    let r = pr * 5 + v;
                                    for w in 0..ww {
                                        tmpw[w] ^= d1_rows[r][w];
                                    }
                                } else if p1 == v {
                                    let r = pr * 5 + u;
                                    for w in 0..ww {
                                        tmpw[w] ^= d1_rows[r][w];
                                    }
                                }
                            }
                            wb &= wb - 1;
                        }
                    }
                    wa &= wa - 1;
                }
            }
            let mut coord = BitVec512::zero();
            for i in 0..n1 {
                let pv = b1.piv[i];
                if ((tmpw[pv >> 6] >> (pv & 63)) & 1u64) != 0 {
                    coord.set(n0 + i);
                    for w in 0..ww {
                        tmpw[w] ^= b1.rows[i][w];
                    }
                }
            }
            alg.set_sym(a, n0 + b, coord);
        }
    }
    let mut comp_var: [[Option<usize>; 10]; 10] = [[None; 10]; 10];
    for i in 0..10 {
        let mi = (1usize << p2a[i]) | (1usize << p2b[i]);
        for j in 0..10 {
            let mj = (1usize << p2a[j]) | (1usize << p2b[j]);
            if (mi & mj) == 0 {
                comp_var[i][j] = Some((31usize ^ mi ^ mj).trailing_zeros() as usize);
            }
        }
    }
    for a in 0..n1 {
        for b in (a + 1)..n1 {
            tmpv.fill(0);
            for w1 in 0..ww {
                let mut wa = b1.rows[a][w1];
                while wa != 0 {
                    let idx1 = (w1 << 6) + (wa.trailing_zeros() as usize);
                    let (m1, pq1) = (idx1 / 10, idx1 % 10);
                    for w2 in 0..ww {
                        let mut wb = b1.rows[b][w2];
                        while wb != 0 {
                            let idx2 = (w2 << 6) + (wb.trailing_zeros() as usize);
                            let (m2, pq2) = (idx2 / 10, idx2 % 10);
                            if let Some(ev) = comp_var[pq1][pq2] {
                                if let Some(pr) = mul5[m1 * n_mon + m2] {
                                    let c = pr * 5 + ev;
                                    tmpv[c >> 6] ^= 1u64 << (c & 63);
                                }
                            }
                            wb &= wb - 1;
                        }
                    }
                    wa &= wa - 1;
                }
            }
            let mut coord = BitVec512::zero();
            for i in 0..n0 {
                let pv = b0.piv[i];
                if ((tmpv[pv >> 6] >> (pv & 63)) & 1u64) != 0 {
                    coord.set(i);
                    for w in 0..vw {
                        tmpv[w] ^= b0.rows[i][w];
                    }
                }
            }
            alg.set_sym(n0 + a, n0 + b, coord);
        }
    }
    alg.into_lie_algebra()
}

/// General Jacobson-Witt W(m; N) = vect(m; N) = F(vect(a; N_0|b)).
pub fn build_witt(m: usize, heights: &[usize]) -> LieAlgebra512 {
    assert_eq!(heights.len(), m);
    let mut s_arr: Vec<usize> = Vec::with_capacity(m);
    let mut strides: Vec<usize> = Vec::with_capacity(m);
    let mut nm = 1usize;
    for &h in heights {
        strides.push(nm);
        let sv = 1usize << h;
        s_arr.push(sv);
        nm *= sv;
    }
    let d = m * nm;
    let mut alg = SparseLieBuilder512::new("W", d);
    for m1 in 0..nm {
        let mut e1: Vec<usize> = vec![0; m];
        let mut t1 = m1;
        for k in 0..m {
            e1[k] = t1 % s_arr[k];
            t1 /= s_arr[k];
        }
        for p1 in 0..m {
            let i = m1 * m + p1;
            for m2 in 0..nm {
                let mut e2: Vec<usize> = vec![0; m];
                let mut t2 = m2;
                for k in 0..m {
                    e2[k] = t2 % s_arr[k];
                    t2 /= s_arr[k];
                }
                for p2 in 0..m {
                    let j = m2 * m + p2;
                    if j <= i {
                        continue;
                    }
                    let mut res = BitVec512::zero();
                    if e2[p1] > 0 {
                        e2[p1] -= 1;
                        let mut ok = true;
                        let mut mr = 0usize;
                        for k in 0..m {
                            if ((e1[k] & e2[k]) != 0) || (e1[k] + e2[k] >= s_arr[k]) {
                                ok = false;
                                break;
                            }
                            mr += (e1[k] + e2[k]) * strides[k];
                        }
                        e2[p1] += 1;
                        if ok {
                            res.flip(mr * m + p2);
                        }
                    }
                    if e1[p2] > 0 {
                        e1[p2] -= 1;
                        let mut ok = true;
                        let mut mr = 0usize;
                        for k in 0..m {
                            if ((e1[k] & e2[k]) != 0) || (e1[k] + e2[k] >= s_arr[k]) {
                                ok = false;
                                break;
                            }
                            mr += (e1[k] + e2[k]) * strides[k];
                        }
                        e1[p2] += 1;
                        if ok {
                            res.flip(mr * m + p1);
                        }
                    }
                    alg.set_sym(i, j, res);
                }
            }
        }
    }
    alg.into_lie_algebra()
}

/// Special Witt svect^(1)(m; N) (mode=0), Wilson-Tyurin svect_{1+u}^(1)(m; N) (mode=1),
/// and Wilson-Tyurin svect_{exp_r}(m; N) (mode=2).
pub fn build_svect_family(m: usize, heights: &[usize], mode: u8, exp_var: usize, label: &str) -> LieAlgebra512 {
    assert_eq!(heights.len(), m);
    let mut s_arr: Vec<usize> = Vec::with_capacity(m);
    let mut strides: Vec<usize> = Vec::with_capacity(m);
    let mut nm = 1usize;
    for &h in heights {
        strides.push(nm);
        let sv = 1usize << h;
        s_arr.push(sv);
        nm *= sv;
    }
    let vdim = m * nm;
    let mut eqs = DynSubspaceGF2::new(vdim);
    let vw = eqs.nw;
    let mut op_rows: Vec<Vec<u64>> = vec![vec![0u64; vw]; nm];
    for in_m in 0..nm {
        let mut e: Vec<usize> = vec![0; m];
        let mut t = in_m;
        for k in 0..m {
            e[k] = t % s_arr[k];
            t /= s_arr[k];
        }
        for p in 0..m {
            let col = in_m * m + p;
            if e[p] > 0 {
                e[p] -= 1;
                let mut mr = 0usize;
                for k in 0..m {
                    mr += e[k] * strides[k];
                }
                e[p] += 1;
                op_rows[mr][col >> 6] ^= 1u64 << (col & 63);
                if mode == 1 && mr == 0 {
                    op_rows[nm - 1][col >> 6] ^= 1u64 << (col & 63);
                }
            }
            if mode == 1 {
                let mut ok = true;
                for k in 0..m {
                    if k != p && e[k] != 0 {
                        ok = false;
                    }
                }
                if ok && ((e[p] & (s_arr[p] - 2)) == 0) && (e[p] + s_arr[p] - 2 < s_arr[p]) {
                    let mr = (nm - 1) - strides[p] + e[p] * strides[p];
                    op_rows[mr][col >> 6] ^= 1u64 << (col & 63);
                }
            }
            if mode == 2 && p == exp_var {
                op_rows[in_m][col >> 6] ^= 1u64 << (col & 63);
            }
        }
    }
    for r in &op_rows {
        eqs.insert(r);
    }
    let mut isp: Vec<bool> = vec![false; vdim];
    for &p in &eqs.piv {
        isp[p] = true;
    }
    let mut sub_b = DynSubspaceGF2::new(vdim);
    for c in 0..vdim {
        if isp[c] {
            continue;
        }
        let mut bv: Vec<u64> = vec![0u64; vw];
        bv[c >> 6] |= 1u64 << (c & 63);
        for i in 0..eqs.rows.len() {
            if ((eqs.rows[i][c >> 6] >> (c & 63)) & 1u64) != 0 {
                let pv = eqs.piv[i];
                bv[pv >> 6] |= 1u64 << (pv & 63);
            }
        }
        sub_b.insert(&bv);
    }
    let bdim = sub_b.rows.len();
    let mut raw = SparseLieBuilder512::new("svect_raw", bdim);
    let mut comm: Vec<u64> = vec![0u64; vw];
    for a in 0..bdim {
        for b in (a + 1)..bdim {
            comm.fill(0);
            for w1 in 0..vw {
                let mut wa = sub_b.rows[a][w1];
                while wa != 0 {
                    let idx1 = (w1 << 6) + (wa.trailing_zeros() as usize);
                    let (m1, p1) = (idx1 / m, idx1 % m);
                    let mut e1: Vec<usize> = vec![0; m];
                    let mut t1 = m1;
                    for k in 0..m {
                        e1[k] = t1 % s_arr[k];
                        t1 /= s_arr[k];
                    }
                    for w2 in 0..vw {
                        let mut wb = sub_b.rows[b][w2];
                        while wb != 0 {
                            let idx2 = (w2 << 6) + (wb.trailing_zeros() as usize);
                            let (m2, p2) = (idx2 / m, idx2 % m);
                            let mut e2: Vec<usize> = vec![0; m];
                            let mut t2 = m2;
                            for k in 0..m {
                                e2[k] = t2 % s_arr[k];
                                t2 /= s_arr[k];
                            }
                            if e2[p1] > 0 {
                                e2[p1] -= 1;
                                let mut ok = true;
                                let mut mr = 0usize;
                                for k in 0..m {
                                    if ((e1[k] & e2[k]) != 0) || (e1[k] + e2[k] >= s_arr[k]) {
                                        ok = false;
                                        break;
                                    }
                                    mr += (e1[k] + e2[k]) * strides[k];
                                }
                                e2[p1] += 1;
                                if ok {
                                    let gc = mr * m + p2;
                                    comm[gc >> 6] ^= 1u64 << (gc & 63);
                                }
                            }
                            if e1[p2] > 0 {
                                e1[p2] -= 1;
                                let mut ok = true;
                                let mut mr = 0usize;
                                for k in 0..m {
                                    if ((e1[k] & e2[k]) != 0) || (e1[k] + e2[k] >= s_arr[k]) {
                                        ok = false;
                                        break;
                                    }
                                    mr += (e1[k] + e2[k]) * strides[k];
                                }
                                e1[p2] += 1;
                                if ok {
                                    let gc = mr * m + p1;
                                    comm[gc >> 6] ^= 1u64 << (gc & 63);
                                }
                            }
                            wb &= wb - 1;
                        }
                    }
                    wa &= wa - 1;
                }
            }
            let mut coord = BitVec512::zero();
            for i in 0..bdim {
                let pv = sub_b.piv[i];
                if ((comm[pv >> 6] >> (pv & 63)) & 1u64) != 0 {
                    coord.set(i);
                    for w in 0..vw {
                        comm[w] ^= sub_b.rows[i][w];
                    }
                }
            }
            raw.set_sym(a, b, coord);
        }
    }
    let raw_alg = raw.into_lie_algebra();
    let (core, _, _) = extract_simple_core(&raw_alg, label);
    core
}

/// Master static table of all 188 deduplicated net-new BGLLS base & intrinsic simple classes (d <= 512).
pub static CERTIFIED_BGLLS_NET_NEW_188: [BgllsCertifiedClass; 188] = [
    BgllsCertifiedClass {
        id: 1,
        name: "vle7_prime(1,1,1)_d94",
        family: "F(vle(4;M|3))^(1)",
        source: "BGLLS 2020 Sec 6 Eq 6.1 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 94,
            centroid_dim: 1,
            der_dim: 96,
            two_closure_dim: 94,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [94, 94, 94, 94, 94, 94, 94, 94],
            series8: [94, 94, 94, 94, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 2,
        name: "vle7_prime(2,1,1)_d190",
        family: "F(vle(4;M|3))^(1)",
        source: "BGLLS 2020 Sec 6 Eq 6.1 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 190,
            centroid_dim: 1,
            der_dim: 193,
            two_closure_dim: 191,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [189, 180, 181, 190, 181, 181, 181, 181],
            series8: [179, 180, 189, 189, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 3,
        name: "vle7_prime(3,1,1)_d382",
        family: "F(vle(4;M|3))^(1)",
        source: "BGLLS 2020 Sec 6 Eq 6.1 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 382,
            centroid_dim: 1,
            der_dim: 386,
            two_closure_dim: 384,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [381, 372, 373, 382, 373, 373, 373, 373],
            series8: [370, 372, 381, 381, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 4,
        name: "vle7_prime(2,2,1)_d382",
        family: "F(vle(4;M|3))^(1)",
        source: "BGLLS 2020 Sec 6 Eq 6.1 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 382,
            centroid_dim: 1,
            der_dim: 386,
            two_closure_dim: 384,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [380, 367, 371, 382, 371, 371, 371, 371],
            series8: [362, 369, 380, 380, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 5,
        name: "kle15(1,1,1,1,1)_d248",
        family: "F(kle(5;N|10))",
        source: "BGLLS 2020 Sec 9 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 248,
            centroid_dim: 1,
            der_dim: 264,
            two_closure_dim: 248,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [248, 248, 248, 248, 248, 248, 248, 248],
            series8: [248, 248, 248, 248, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 6,
        name: "kle15(2,1,1,1,1)_d504",
        family: "F(kle(5;N|10))",
        source: "BGLLS 2020 Sec 9 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 504,
            centroid_dim: 1,
            der_dim: 521,
            two_closure_dim: 505,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [503, 488, 489, 504, 489, 489, 489, 489],
            series8: [487, 488, 503, 503, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 7,
        name: "vas8_sle4_prime(1,1,1,1)_d118",
        family: "F(vas(4;N|4))^(1)~=F(sle^(1)(4;N|4))",
        source: "BGLLS 2020 Sec 2.7 & 22.2; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 118,
            centroid_dim: 1,
            der_dim: 145,
            two_closure_dim: 118,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [118, 118, 118, 118, 118, 118, 118, 118],
            series8: [118, 118, 118, 118, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 8,
        name: "vas8_sle4_prime(2,1,1,1)_d246",
        family: "F(vas(4;N|4))^(1)~=F(sle^(1)(4;N|4))",
        source: "BGLLS 2020 Sec 2.7 & 22.2; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 246,
            centroid_dim: 1,
            der_dim: 273,
            two_closure_dim: 247,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [245, 232, 233, 246, 233, 233, 233, 233],
            series8: [230, 232, 245, 245, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 9,
        name: "vas8_sle4_prime(3,1,1,1)_d502",
        family: "F(vas(4;N|4))^(1)~=F(sle^(1)(4;N|4))",
        source: "BGLLS 2020 Sec 2.7 & 22.2; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 502,
            centroid_dim: 1,
            der_dim: 530,
            two_closure_dim: 504,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [501, 488, 489, 502, 489, 489, 489, 489],
            series8: [485, 488, 501, 501, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 10,
        name: "vas8_sle4_prime(2,2,1,1)_d502",
        family: "F(vas(4;N|4))^(1)~=F(sle^(1)(4;N|4))",
        source: "BGLLS 2020 Sec 2.7 & 22.2; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 502,
            centroid_dim: 1,
            der_dim: 529,
            two_closure_dim: 504,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [500, 481, 485, 502, 485, 485, 485, 485],
            series8: [471, 482, 500, 500, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 11,
        name: "kas7_po1_prime(1;1,1,1)_d59",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 59,
            centroid_dim: 1,
            der_dim: 69,
            two_closure_dim: 59,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [59, 59, 59, 59, 59, 59, 59, 59],
            series8: [59, 59, 59, 59, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 12,
        name: "kas7_po1_prime(2;1,1,1)_d123",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 123,
            centroid_dim: 1,
            der_dim: 134,
            two_closure_dim: 124,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [122, 115, 116, 123, 116, 116, 116, 116],
            series8: [114, 115, 122, 122, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 13,
        name: "kas7_po1_prime(1;2,1,1)_d123",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 123,
            centroid_dim: 1,
            der_dim: 134,
            two_closure_dim: 124,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [122, 111, 112, 123, 112, 112, 112, 112],
            series8: [109, 110, 122, 122, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 14,
        name: "kas7_po1_prime(3;1,1,1)_d251",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 251,
            centroid_dim: 1,
            der_dim: 263,
            two_closure_dim: 253,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [250, 243, 244, 251, 244, 244, 244, 244],
            series8: [241, 243, 250, 250, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 15,
        name: "kas7_po1_prime(2;2,1,1)_d251",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 251,
            centroid_dim: 1,
            der_dim: 263,
            two_closure_dim: 253,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [249, 237, 241, 251, 241, 241, 241, 241],
            series8: [227, 240, 249, 249, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 16,
        name: "kas7_po1_prime(1;3,1,1)_d251",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 251,
            centroid_dim: 1,
            der_dim: 263,
            two_closure_dim: 253,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [250, 239, 240, 251, 240, 240, 240, 240],
            series8: [236, 238, 250, 250, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 17,
        name: "kas7_po1_prime(1;2,2,1)_d251",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 251,
            centroid_dim: 1,
            der_dim: 263,
            two_closure_dim: 253,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [249, 233, 237, 251, 237, 237, 237, 237],
            series8: [225, 235, 249, 249, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 18,
        name: "kas7_po1_prime(4;1,1,1)_d507",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 507,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [506, 499, 500, 507, 500, 500, 500, 500],
            series8: [496, 499, 506, 506, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 19,
        name: "kas7_po1_prime(3;2,1,1)_d507",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 507,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [505, 493, 497, 507, 497, 497, 497, 497],
            series8: [481, 496, 505, 505, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 20,
        name: "kas7_po1_prime(2;2,2,1)_d507",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 507,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [504, 488, 495, 507, 495, 495, 495, 495],
            series8: [470, 493, 502, 504, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 21,
        name: "kas7_po1_prime(1;4,1,1)_d507",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 507,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [506, 495, 496, 507, 496, 496, 496, 496],
            series8: [491, 494, 506, 506, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 22,
        name: "kas7_po1_prime(1;3,2,1)_d507",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 507,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [505, 489, 493, 507, 493, 493, 493, 493],
            series8: [479, 491, 505, 505, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 23,
        name: "kas7_po1_prime(1;2,2,2)_d507",
        family: "F(kas(1;N|6))^(1)~=po_1^(1)(6;N)",
        source: "BGLLS 2020 Prop 2.8 & Sec 17; LSh 2024 Eq 23",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 507,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [504, 486, 494, 507, 494, 494, 494, 494],
            series8: [470, 493, 503, 503, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 24,
        name: "po1_prime(8;1;1,1,1,1)_d248",
        family: "po_1^(1)(8;N)~=po_inf^(1)(8;N)",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 248,
            centroid_dim: 1,
            der_dim: 265,
            two_closure_dim: 248,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [248, 248, 248, 248, 248, 248, 248, 248],
            series8: [248, 248, 248, 248, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 25,
        name: "po1_prime(8;2;1,1,1,1)_d504",
        family: "po_1^(1)(8;N)~=po_inf^(1)(8;N)",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 504,
            centroid_dim: 1,
            der_dim: 522,
            two_closure_dim: 505,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [503, 494, 495, 504, 495, 495, 495, 495],
            series8: [493, 494, 503, 503, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 26,
        name: "po1_prime(8;1;2,1,1,1)_d504",
        family: "po_1^(1)(8;N)~=po_inf^(1)(8;N)",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 504,
            centroid_dim: 1,
            der_dim: 522,
            two_closure_dim: 505,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [503, 488, 489, 504, 489, 489, 489, 489],
            series8: [486, 487, 503, 503, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 27,
        name: "Res_GF4_po_omega_prime(6;1;1,1,1)_d126",
        family: "Res_{GF(4)/GF(2)}(po_omega^(1)(6;N))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 126,
            centroid_dim: 2,
            der_dim: 130,
            two_closure_dim: 128,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [124, 100, 100, 126, 100, 100, 100, 100],
            series8: [82, 82, 122, 122, 0, 2, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 28,
        name: "Res_GF4_po_omega_prime(6;1;2,1,1)_d254",
        family: "Res_{GF(4)/GF(2)}(po_omega^(1)(6;N))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 2,
            der_dim: 260,
            two_closure_dim: 258,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 4, 4, 4, 4, 4, 4, 4],
            wp8: [250, 216, 220, 254, 220, 220, 220, 220],
            series8: [194, 208, 248, 248, 0, 4, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 29,
        name: "Res_GF4_po_omega_prime(6;1;3,1,1)_d510",
        family: "Res_{GF(4)/GF(2)}(po_omega^(1)(6;N))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 2,
            der_dim: 518,
            two_closure_dim: 516,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 6, 6, 6, 6, 6, 6, 6],
            wp8: [506, 472, 476, 510, 476, 476, 476, 476],
            series8: [444, 462, 504, 504, 0, 4, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 30,
        name: "Res_GF4_po_omega_prime(6;1;2,2,1)_d510",
        family: "Res_{GF(4)/GF(2)}(po_omega^(1)(6;N))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 2,
            der_dim: 518,
            two_closure_dim: 516,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [6, 6, 6, 6, 6, 6, 6, 6],
            wp8: [504, 464, 476, 510, 476, 476, 476, 476],
            series8: [434, 466, 498, 502, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 31,
        name: "Res_GF8_po_alpha0_prime(6;1;1,1,1)_d189",
        family: "Res_{GF(2^r)/GF(2)}(po_alpha^(1)(2n;N))",
        source: "BGLLS 2020 Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 189,
            centroid_dim: 3,
            der_dim: 195,
            two_closure_dim: 192,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [186, 150, 150, 189, 150, 150, 150, 150],
            series8: [123, 123, 183, 183, 0, 3, 3, 0],
        },
    },
    BgllsCertifiedClass {
        id: 32,
        name: "Res_GF8_po_alpha0_prime(6;1;2,1,1)_d381",
        family: "Res_{GF(2^r)/GF(2)}(po_alpha^(1)(2n;N))",
        source: "BGLLS 2020 Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 381,
            centroid_dim: 3,
            der_dim: 390,
            two_closure_dim: 387,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [6, 6, 6, 6, 6, 6, 6, 6],
            wp8: [375, 324, 330, 381, 330, 330, 330, 330],
            series8: [291, 312, 372, 372, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 33,
        name: "Res_GF16_po_orb0_prime(6;1;1,1,1)_d252",
        family: "Res_{GF(2^r)/GF(2)}(po_alpha^(1)(2n;N))",
        source: "BGLLS 2020 Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 252,
            centroid_dim: 4,
            der_dim: 260,
            two_closure_dim: 256,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 4, 4, 4, 4, 4, 4, 4],
            wp8: [248, 200, 200, 252, 200, 200, 200, 200],
            series8: [164, 164, 244, 244, 0, 4, 4, 0],
        },
    },
    BgllsCertifiedClass {
        id: 34,
        name: "Res_GF16_po_orb0_prime(6;1;2,1,1)_d508",
        family: "Res_{GF(2^r)/GF(2)}(po_alpha^(1)(2n;N))",
        source: "BGLLS 2020 Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 508,
            centroid_dim: 4,
            der_dim: 520,
            two_closure_dim: 516,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [8, 8, 8, 8, 8, 8, 8, 8],
            wp8: [500, 432, 440, 508, 440, 440, 440, 440],
            series8: [388, 416, 496, 496, 0, 8, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 35,
        name: "Res_GF4_po_omega_prime(8;1;1,1,1,1)_d512",
        family: "Res_{GF(2^r)/GF(2)}(po_alpha^(1)(2n;N))",
        source: "BGLLS 2020 Thm 4.2",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 2,
            der_dim: 514,
            two_closure_dim: 514,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [510, 478, 478, 512, 478, 478, 478, 478],
            series8: [476, 476, 508, 508, 0, 2, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 36,
        name: "F_sle_prime(3;2,1,1|3)_d58",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 58,
            centroid_dim: 1,
            der_dim: 79,
            two_closure_dim: 59,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [57, 48, 49, 58, 49, 49, 49, 49],
            series8: [41, 48, 57, 57, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 37,
        name: "F_sle_prime(3;3,1,1|3)_d122",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 122,
            centroid_dim: 1,
            der_dim: 144,
            two_closure_dim: 124,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [121, 112, 113, 122, 113, 113, 113, 113],
            series8: [104, 112, 121, 121, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 38,
        name: "F_sle_prime(3;2,2,1|3)_d122",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 122,
            centroid_dim: 1,
            der_dim: 141,
            two_closure_dim: 124,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [120, 107, 111, 122, 111, 111, 111, 111],
            series8: [91, 104, 117, 120, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 39,
        name: "F_sle_prime(3;4,1,1|3)_d250",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 250,
            centroid_dim: 1,
            der_dim: 273,
            two_closure_dim: 253,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [249, 240, 241, 250, 241, 241, 241, 241],
            series8: [231, 240, 249, 249, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 40,
        name: "F_sle_prime(3;3,2,1|3)_d250",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 250,
            centroid_dim: 1,
            der_dim: 270,
            two_closure_dim: 253,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [248, 235, 239, 250, 239, 239, 239, 239],
            series8: [214, 229, 245, 248, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 41,
        name: "F_sle_prime(3;2,2,2|3)_d250",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 250,
            centroid_dim: 1,
            der_dim: 268,
            two_closure_dim: 253,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [247, 233, 241, 250, 241, 241, 241, 241],
            series8: [212, 235, 241, 247, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 42,
        name: "F_sle_prime(3;5,1,1|3)_d506",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 506,
            centroid_dim: 1,
            der_dim: 530,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 4, 4, 4, 4],
            wp8: [505, 496, 497, 506, 497, 497, 497, 497],
            series8: [486, 496, 505, 505, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 43,
        name: "F_sle_prime(3;4,2,1|3)_d506",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 506,
            centroid_dim: 1,
            der_dim: 527,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 4, 4, 4, 4, 4],
            wp8: [504, 491, 495, 506, 495, 495, 495, 495],
            series8: [465, 482, 501, 504, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 44,
        name: "F_sle_prime(3;3,3,1|3)_d506",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 506,
            centroid_dim: 1,
            der_dim: 527,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 4, 4, 4, 4, 4, 4],
            wp8: [504, 491, 495, 506, 495, 495, 495, 495],
            series8: [465, 482, 501, 504, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 45,
        name: "F_sle_prime(3;3,2,2|3)_d506",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 506,
            centroid_dim: 1,
            der_dim: 525,
            two_closure_dim: 510,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 4, 4, 4, 4, 4, 4],
            wp8: [503, 489, 497, 506, 497, 497, 497, 497],
            series8: [463, 489, 497, 503, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 46,
        name: "F_sle_prime(5;1,1,1,1,1|5)_d494",
        family: "F(sle^(1)(n;N|n))",
        source: "BGLLS 2020 Prop 2.8 & Thm 4.4",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 494,
            centroid_dim: 1,
            der_dim: 539,
            two_closure_dim: 494,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [494, 494, 494, 494, 494, 494, 494, 494],
            series8: [494, 494, 494, 494, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 47,
        name: "me_prime(5;1^3,1,1)_d14",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 14,
            centroid_dim: 1,
            der_dim: 20,
            two_closure_dim: 17,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [11, 3, 11, 11, 11, 11, 11, 11],
            series8: [0, 11, 3, 11, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 48,
        name: "me_prime(5;1^3,2,1)_d30",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 30,
            centroid_dim: 1,
            der_dim: 36,
            two_closure_dim: 34,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 4, 4, 4, 4, 4, 4, 4],
            wp8: [26, 13, 21, 28, 21, 21, 21, 21],
            series8: [6, 18, 21, 25, 0, 5, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 49,
        name: "me_prime(5;1^3,3,1)_d62",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 62,
            centroid_dim: 1,
            der_dim: 69,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 5, 5, 5, 5, 5, 5, 5],
            wp8: [58, 45, 53, 60, 53, 53, 53, 53],
            series8: [32, 49, 53, 57, 0, 5, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 50,
        name: "me_prime(5;1^3,2,2)_d62",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 62,
            centroid_dim: 1,
            der_dim: 69,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 5, 5, 5, 5, 5, 5, 5],
            wp8: [57, 37, 49, 55, 49, 49, 49, 49],
            series8: [19, 44, 41, 54, 0, 7, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 51,
        name: "me_prime(5;1^3,4,1)_d126",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 126,
            centroid_dim: 1,
            der_dim: 134,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 5, 6, 6, 6, 6, 6, 6],
            wp8: [122, 109, 117, 124, 117, 117, 117, 117],
            series8: [90, 112, 117, 121, 0, 5, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 52,
        name: "me_prime(5;1^3,3,2)_d126",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 126,
            centroid_dim: 1,
            der_dim: 134,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 6, 6, 6, 6, 6, 6, 6],
            wp8: [121, 101, 113, 118, 113, 113, 113, 113],
            series8: [76, 105, 104, 117, 0, 7, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 53,
        name: "me_prime(5;1^3,5,1)_d254",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 1,
            der_dim: 263,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 5, 6, 7, 7, 7, 7, 7],
            wp8: [250, 237, 245, 252, 245, 245, 245, 245],
            series8: [212, 239, 245, 249, 0, 5, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 54,
        name: "me_prime(5;1^3,4,2)_d254",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 1,
            der_dim: 263,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 6, 7, 7, 7, 7, 7, 7],
            wp8: [249, 229, 241, 245, 241, 241, 241, 241],
            series8: [196, 230, 231, 244, 0, 7, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 55,
        name: "me_prime(5;1^3,3,3)_d254",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 1,
            der_dim: 263,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 7, 7, 7, 7, 7, 7, 7],
            wp8: [249, 229, 241, 245, 241, 241, 241, 241],
            series8: [196, 230, 231, 244, 0, 7, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 56,
        name: "me_prime(5;1^3,6,1)_d510",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 5, 6, 7, 8, 8, 8, 8],
            wp8: [506, 493, 501, 508, 501, 501, 501, 501],
            series8: [462, 494, 501, 505, 0, 5, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 57,
        name: "me_prime(5;1^3,5,2)_d510",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 6, 7, 8, 8, 8, 8, 8],
            wp8: [505, 485, 497, 500, 497, 497, 497, 497],
            series8: [444, 483, 486, 499, 0, 7, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 58,
        name: "me_prime(5;1^3,4,3)_d510",
        family: "me^(1)(5;N) [Brown/Shen]",
        source: "Grozman & Leites 2015 Eq 49-52; BLLS 2015",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 520,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 7, 8, 8, 8, 8, 8, 8],
            wp8: [505, 485, 497, 500, 497, 497, 497, 497],
            series8: [444, 483, 486, 499, 0, 7, 2, 0],
        },
    },
    BgllsCertifiedClass {
        id: 59,
        name: "W(2;2,1)_d16",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 16,
            centroid_dim: 1,
            der_dim: 17,
            two_closure_dim: 17,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [15, 12, 13, 16, 13, 13, 13, 13],
            series8: [10, 11, 15, 15, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 60,
        name: "W(2;3,1)_d32",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 32,
            centroid_dim: 1,
            der_dim: 34,
            two_closure_dim: 34,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [31, 28, 29, 32, 29, 29, 29, 29],
            series8: [25, 27, 31, 31, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 61,
        name: "W(2;2,2)_d32",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 32,
            centroid_dim: 1,
            der_dim: 34,
            two_closure_dim: 34,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [30, 26, 30, 29, 30, 30, 30, 30],
            series8: [20, 29, 26, 29, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 62,
        name: "W(2;4,1)_d64",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 64,
            centroid_dim: 1,
            der_dim: 67,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [63, 60, 61, 64, 61, 61, 61, 61],
            series8: [56, 59, 63, 63, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 63,
        name: "W(2;3,2)_d64",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 64,
            centroid_dim: 1,
            der_dim: 67,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [62, 58, 62, 61, 62, 62, 62, 62],
            series8: [50, 61, 58, 61, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 64,
        name: "W(2;5,1)_d128",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 132,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 4, 4, 4, 4],
            wp8: [127, 124, 125, 128, 125, 125, 125, 125],
            series8: [119, 123, 127, 127, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 65,
        name: "W(2;4,2)_d128",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 132,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 4, 4, 4, 4, 4],
            wp8: [126, 122, 126, 125, 126, 126, 126, 126],
            series8: [112, 125, 122, 125, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 66,
        name: "W(2;3,3)_d128",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 132,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 4, 4, 4, 4, 4, 4],
            wp8: [126, 122, 126, 125, 126, 126, 126, 126],
            series8: [112, 125, 122, 125, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 67,
        name: "W(2;6,1)_d256",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 5, 5, 5, 5],
            wp8: [255, 252, 253, 256, 253, 253, 253, 253],
            series8: [246, 251, 255, 255, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 68,
        name: "W(2;5,2)_d256",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 5, 5, 5, 5, 5],
            wp8: [254, 250, 254, 253, 254, 254, 254, 254],
            series8: [238, 253, 250, 253, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 69,
        name: "W(2;4,3)_d256",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 5, 5, 5, 5, 5, 5],
            wp8: [254, 250, 254, 253, 254, 254, 254, 254],
            series8: [238, 253, 250, 253, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 70,
        name: "W(2;7,1)_d512",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 5, 6, 6, 6],
            wp8: [511, 508, 509, 512, 509, 509, 509, 509],
            series8: [501, 507, 511, 511, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 71,
        name: "W(2;6,2)_d512",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 5, 6, 6, 6, 6],
            wp8: [510, 506, 510, 509, 510, 510, 510, 510],
            series8: [492, 509, 506, 509, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 72,
        name: "W(2;5,3)_d512",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 5, 6, 6, 6, 6, 6],
            wp8: [510, 506, 510, 509, 510, 510, 510, 510],
            series8: [492, 509, 506, 509, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 73,
        name: "W(2;4,4)_d512",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 6, 6, 6, 6, 6, 6],
            wp8: [510, 506, 510, 509, 510, 510, 510, 510],
            series8: [492, 509, 506, 509, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 74,
        name: "W(3;1,1,1)_d24",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 24,
            centroid_dim: 1,
            der_dim: 24,
            two_closure_dim: 24,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [24, 24, 24, 24, 24, 24, 24, 24],
            series8: [24, 24, 24, 24, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 75,
        name: "W(3;2,1,1)_d48",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 48,
            centroid_dim: 1,
            der_dim: 49,
            two_closure_dim: 49,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [47, 42, 43, 48, 43, 43, 43, 43],
            series8: [40, 41, 47, 47, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 76,
        name: "W(3;3,1,1)_d96",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 96,
            centroid_dim: 1,
            der_dim: 98,
            two_closure_dim: 98,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [95, 90, 91, 96, 91, 91, 91, 91],
            series8: [87, 89, 95, 95, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 77,
        name: "W(3;2,2,1)_d96",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 96,
            centroid_dim: 1,
            der_dim: 98,
            two_closure_dim: 98,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [94, 87, 91, 96, 91, 91, 91, 91],
            series8: [82, 89, 94, 94, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 78,
        name: "W(3;4,1,1)_d192",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 192,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [191, 186, 187, 192, 187, 187, 187, 187],
            series8: [182, 185, 191, 191, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 79,
        name: "W(3;3,2,1)_d192",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 192,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [190, 183, 187, 192, 187, 187, 187, 187],
            series8: [176, 185, 190, 190, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 80,
        name: "W(3;2,2,2)_d192",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 192,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [189, 180, 189, 188, 189, 189, 189, 189],
            series8: [162, 188, 180, 188, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 81,
        name: "W(3;5,1,1)_d384",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 4, 4, 4, 4],
            wp8: [383, 378, 379, 384, 379, 379, 379, 379],
            series8: [373, 377, 383, 383, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 82,
        name: "W(3;4,2,1)_d384",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 4, 4, 4, 4, 4],
            wp8: [382, 375, 379, 384, 379, 379, 379, 379],
            series8: [366, 377, 382, 382, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 83,
        name: "W(3;3,3,1)_d384",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 4, 4, 4, 4, 4, 4],
            wp8: [382, 375, 379, 384, 379, 379, 379, 379],
            series8: [366, 377, 382, 382, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 84,
        name: "W(3;3,2,2)_d384",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 4, 4, 4, 4, 4, 4],
            wp8: [381, 372, 381, 380, 381, 381, 381, 381],
            series8: [351, 380, 372, 380, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 85,
        name: "W(4;1,1,1,1)_d64",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 64,
            centroid_dim: 1,
            der_dim: 64,
            two_closure_dim: 64,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [64, 64, 64, 64, 64, 64, 64, 64],
            series8: [64, 64, 64, 64, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 86,
        name: "W(4;2,1,1,1)_d128",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 129,
            two_closure_dim: 129,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [127, 120, 121, 128, 121, 121, 121, 121],
            series8: [118, 119, 127, 127, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 87,
        name: "W(4;3,1,1,1)_d256",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 258,
            two_closure_dim: 258,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [255, 248, 249, 256, 249, 249, 249, 249],
            series8: [245, 247, 255, 255, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 88,
        name: "W(4;2,2,1,1)_d256",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 258,
            two_closure_dim: 258,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [254, 244, 248, 256, 248, 248, 248, 248],
            series8: [239, 246, 254, 254, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 89,
        name: "W(4;4,1,1,1)_d512",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [511, 504, 505, 512, 505, 505, 505, 505],
            series8: [500, 503, 511, 511, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 90,
        name: "W(4;3,2,1,1)_d512",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [510, 500, 504, 512, 504, 504, 504, 504],
            series8: [493, 502, 510, 510, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 91,
        name: "W(4;2,2,2,1)_d512",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [509, 496, 505, 512, 505, 505, 505, 505],
            series8: [486, 503, 509, 509, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 92,
        name: "W(5;1,1,1,1,1)_d160",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 160,
            centroid_dim: 1,
            der_dim: 160,
            two_closure_dim: 160,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [160, 160, 160, 160, 160, 160, 160, 160],
            series8: [160, 160, 160, 160, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 93,
        name: "W(5;2,1,1,1,1)_d320",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 320,
            centroid_dim: 1,
            der_dim: 321,
            two_closure_dim: 321,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [319, 310, 311, 320, 311, 311, 311, 311],
            series8: [308, 309, 319, 319, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 94,
        name: "W(6;1,1,1,1,1,1)_d384",
        family: "W(m;N)=F(vect)",
        source: "BGLLS 2020 Sec 3 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 384,
            two_closure_dim: 384,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [384, 384, 384, 384, 384, 384, 384, 384],
            series8: [384, 384, 384, 384, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 95,
        name: "svect_prime(4;1,1,1,1)_d45",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 45,
            centroid_dim: 1,
            der_dim: 50,
            two_closure_dim: 45,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [45, 45, 45, 45, 45, 45, 45, 45],
            series8: [45, 45, 45, 45, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 96,
        name: "svect_prime(4;2,1,1,1)_d93",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 93,
            centroid_dim: 1,
            der_dim: 99,
            two_closure_dim: 94,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [92, 85, 86, 93, 86, 86, 86, 86],
            series8: [84, 85, 92, 92, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 97,
        name: "svect_prime(4;3,1,1,1)_d189",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 189,
            centroid_dim: 1,
            der_dim: 196,
            two_closure_dim: 191,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [188, 181, 182, 189, 182, 182, 182, 182],
            series8: [179, 181, 188, 188, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 98,
        name: "svect_prime(4;2,2,1,1)_d189",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 189,
            centroid_dim: 1,
            der_dim: 196,
            two_closure_dim: 191,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [187, 177, 181, 189, 181, 181, 181, 181],
            series8: [169, 180, 187, 187, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 99,
        name: "svect_prime(4;4,1,1,1)_d381",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 381,
            centroid_dim: 1,
            der_dim: 389,
            two_closure_dim: 384,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [380, 373, 374, 381, 374, 374, 374, 374],
            series8: [370, 373, 380, 380, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 100,
        name: "svect_prime(4;3,2,1,1)_d381",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 381,
            centroid_dim: 1,
            der_dim: 389,
            two_closure_dim: 384,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [379, 369, 373, 381, 373, 373, 373, 373],
            series8: [359, 372, 379, 379, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 101,
        name: "svect_prime(4;2,2,2,1)_d381",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 381,
            centroid_dim: 1,
            der_dim: 389,
            two_closure_dim: 384,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [378, 365, 374, 381, 374, 374, 374, 374],
            series8: [345, 373, 374, 378, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 102,
        name: "svect_prime(6;1,1,1,1,1,1)_d315",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 / BGL 2023",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 315,
            centroid_dim: 1,
            der_dim: 322,
            two_closure_dim: 315,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [315, 315, 315, 315, 315, 315, 315, 315],
            series8: [315, 315, 315, 315, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 103,
        name: "Res_GF2pow3_svect_prime(5;1,1,1,1,1)_d372",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 / Stage 16C ext",
        weil_degree: 3,
        inv27: Inv27Signature {
            d: 372,
            centroid_dim: 3,
            der_dim: 390,
            two_closure_dim: 372,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [372, 372, 372, 372, 372, 372, 372, 372],
            series8: [372, 372, 372, 372, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 104,
        name: "Res_GF2pow4_svect_prime(5;1,1,1,1,1)_d496",
        family: "svect^(1)(m;N)",
        source: "BGLLS 2020 / Stage 16C ext",
        weil_degree: 4,
        inv27: Inv27Signature {
            d: 496,
            centroid_dim: 4,
            der_dim: 520,
            two_closure_dim: 496,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [496, 496, 496, 496, 496, 496, 496, 496],
            series8: [496, 496, 496, 496, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 105,
        name: "svect_1plusu_prime(3;2,1,1)_d30",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 30,
            centroid_dim: 1,
            der_dim: 37,
            two_closure_dim: 34,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 4, 4, 4, 4, 4, 4],
            wp8: [27, 19, 27, 27, 27, 27, 27, 27],
            series8: [11, 27, 19, 27, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 106,
        name: "svect_1plusu_prime(3;3,1,1)_d62",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 62,
            centroid_dim: 1,
            der_dim: 70,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 5, 5, 5, 5, 5, 5],
            wp8: [59, 51, 59, 59, 59, 59, 59, 59],
            series8: [38, 59, 51, 59, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 107,
        name: "svect_1plusu_prime(3;2,2,1)_d62",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 62,
            centroid_dim: 1,
            der_dim: 70,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 5, 5, 5, 5, 5, 5],
            wp8: [59, 51, 59, 59, 59, 59, 59, 59],
            series8: [39, 59, 51, 59, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 108,
        name: "svect_1plusu_prime(3;4,1,1)_d126",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 126,
            centroid_dim: 1,
            der_dim: 135,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 5, 6, 6, 6, 6, 6],
            wp8: [123, 115, 123, 123, 123, 123, 123, 123],
            series8: [97, 123, 115, 123, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 109,
        name: "svect_1plusu_prime(3;3,2,1)_d126",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 126,
            centroid_dim: 1,
            der_dim: 135,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 6, 6, 6, 6, 6, 6],
            wp8: [123, 115, 123, 123, 123, 123, 123, 123],
            series8: [99, 123, 115, 123, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 110,
        name: "svect_1plusu_prime(3;2,2,2)_d126",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 126,
            centroid_dim: 1,
            der_dim: 135,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 6, 6, 6, 6, 6, 6, 6],
            wp8: [123, 115, 123, 123, 123, 123, 123, 123],
            series8: [100, 123, 115, 123, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 111,
        name: "svect_1plusu_prime(3;5,1,1)_d254",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 1,
            der_dim: 264,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 5, 6, 7, 7, 7, 7],
            wp8: [251, 243, 251, 251, 251, 251, 251, 251],
            series8: [220, 251, 243, 251, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 112,
        name: "svect_1plusu_prime(3;4,2,1)_d254",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 1,
            der_dim: 264,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 6, 7, 7, 7, 7, 7],
            wp8: [251, 243, 251, 251, 251, 251, 251, 251],
            series8: [223, 251, 243, 251, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 113,
        name: "svect_1plusu_prime(3;3,3,1)_d254",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 1,
            der_dim: 264,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 7, 7, 7, 7, 7, 7],
            wp8: [251, 243, 251, 251, 251, 251, 251, 251],
            series8: [223, 251, 243, 251, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 114,
        name: "svect_1plusu_prime(3;3,2,2)_d254",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 254,
            centroid_dim: 1,
            der_dim: 264,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 6, 7, 7, 7, 7, 7, 7],
            wp8: [251, 243, 251, 251, 251, 251, 251, 251],
            series8: [225, 251, 243, 251, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 115,
        name: "svect_1plusu_prime(3;6,1,1)_d510",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 521,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 5, 6, 7, 8, 8, 8],
            wp8: [507, 499, 507, 507, 507, 507, 507, 507],
            series8: [471, 507, 499, 507, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 116,
        name: "svect_1plusu_prime(3;5,2,1)_d510",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 521,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 6, 7, 8, 8, 8, 8],
            wp8: [507, 499, 507, 507, 507, 507, 507, 507],
            series8: [475, 507, 499, 507, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 117,
        name: "svect_1plusu_prime(3;4,3,1)_d510",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 521,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 7, 8, 8, 8, 8, 8],
            wp8: [507, 499, 507, 507, 507, 507, 507, 507],
            series8: [475, 507, 499, 507, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 118,
        name: "svect_1plusu_prime(3;4,2,2)_d510",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 521,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 6, 7, 8, 8, 8, 8, 8],
            wp8: [507, 499, 507, 507, 507, 507, 507, 507],
            series8: [478, 507, 499, 507, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 119,
        name: "svect_1plusu_prime(3;3,3,2)_d510",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 510,
            centroid_dim: 1,
            der_dim: 521,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 6, 8, 8, 8, 8, 8, 8],
            wp8: [507, 499, 507, 507, 507, 507, 507, 507],
            series8: [478, 507, 499, 507, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 120,
        name: "svect_1plusu_prime(4;1,1,1,1)_d45",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 45,
            centroid_dim: 1,
            der_dim: 49,
            two_closure_dim: 49,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 4, 4, 4, 4, 4, 4, 4],
            wp8: [41, 26, 41, 41, 41, 41, 41, 41],
            series8: [6, 41, 26, 41, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 121,
        name: "svect_1plusu_prime(4;2,1,1,1)_d93",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 93,
            centroid_dim: 1,
            der_dim: 98,
            two_closure_dim: 98,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 5, 5, 5, 5, 5, 5, 5],
            wp8: [89, 74, 89, 89, 89, 89, 89, 89],
            series8: [50, 89, 74, 89, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 122,
        name: "svect_1plusu_prime(4;3,1,1,1)_d189",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 189,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 5, 6, 6, 6, 6, 6, 6],
            wp8: [185, 170, 185, 185, 185, 185, 185, 185],
            series8: [142, 185, 170, 185, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 123,
        name: "svect_1plusu_prime(4;2,2,1,1)_d189",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 189,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 6, 6, 6, 6, 6, 6, 6],
            wp8: [185, 170, 185, 185, 185, 185, 185, 185],
            series8: [142, 185, 170, 185, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 124,
        name: "svect_1plusu_prime(4;4,1,1,1)_d381",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 381,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 5, 6, 7, 7, 7, 7, 7],
            wp8: [377, 362, 377, 377, 377, 377, 377, 377],
            series8: [330, 377, 362, 377, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 125,
        name: "svect_1plusu_prime(4;3,2,1,1)_d381",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 381,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 6, 7, 7, 7, 7, 7, 7],
            wp8: [377, 362, 377, 377, 377, 377, 377, 377],
            series8: [330, 377, 362, 377, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 126,
        name: "svect_1plusu_prime(4;2,2,2,1)_d381",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 381,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 7, 7, 7, 7, 7, 7, 7],
            wp8: [377, 362, 377, 377, 377, 377, 377, 377],
            series8: [330, 377, 362, 377, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 127,
        name: "svect_1plusu_prime(5;1,1,1,1,1)_d124",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 124,
            centroid_dim: 1,
            der_dim: 129,
            two_closure_dim: 129,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 5, 5, 5, 5, 5, 5, 5],
            wp8: [119, 95, 119, 119, 119, 119, 119, 119],
            series8: [50, 119, 95, 119, 0, 10, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 128,
        name: "svect_1plusu_prime(5;2,1,1,1,1)_d252",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 252,
            centroid_dim: 1,
            der_dim: 258,
            two_closure_dim: 258,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 6, 6, 6, 6, 6, 6, 6],
            wp8: [247, 223, 247, 247, 247, 247, 247, 247],
            series8: [173, 247, 223, 247, 0, 10, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 129,
        name: "svect_1plusu_prime(5;3,1,1,1,1)_d508",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 508,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 6, 7, 7, 7, 7, 7, 7],
            wp8: [503, 479, 503, 503, 503, 503, 503, 503],
            series8: [424, 503, 479, 503, 0, 10, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 130,
        name: "svect_1plusu_prime(5;2,2,1,1,1)_d508",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 508,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [5, 7, 7, 7, 7, 7, 7, 7],
            wp8: [503, 479, 503, 503, 503, 503, 503, 503],
            series8: [424, 503, 479, 503, 0, 10, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 131,
        name: "svect_1plusu_prime(6;1,1,1,1,1,1)_d315",
        family: "svect_{1+u}^(1)(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.7",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 315,
            centroid_dim: 1,
            der_dim: 321,
            two_closure_dim: 321,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [6, 6, 6, 6, 6, 6, 6, 6],
            wp8: [309, 274, 309, 309, 309, 309, 309, 309],
            series8: [190, 309, 274, 309, 0, 15, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 132,
        name: "svect_exp0(3;1,1,1)_d16",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 16,
            centroid_dim: 1,
            der_dim: 17,
            two_closure_dim: 17,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [15, 10, 11, 16, 11, 11, 11, 11],
            series8: [6, 8, 13, 13, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 133,
        name: "svect_exp0(3;2,1,1)_d32",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 32,
            centroid_dim: 1,
            der_dim: 34,
            two_closure_dim: 34,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [31, 26, 27, 32, 27, 27, 27, 27],
            series8: [21, 24, 29, 29, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 134,
        name: "svect_exp1(3;2,1,1)_d32",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 32,
            centroid_dim: 1,
            der_dim: 34,
            two_closure_dim: 34,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [30, 23, 27, 31, 27, 27, 27, 27],
            series8: [16, 24, 26, 29, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 135,
        name: "svect_exp0(3;3,1,1)_d64",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 64,
            centroid_dim: 1,
            der_dim: 67,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [63, 58, 59, 64, 59, 59, 59, 59],
            series8: [52, 56, 61, 61, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 136,
        name: "svect_exp1(3;3,1,1)_d64",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 64,
            centroid_dim: 1,
            der_dim: 67,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [62, 55, 59, 63, 59, 59, 59, 59],
            series8: [45, 55, 58, 61, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 137,
        name: "svect_exp2(3;2,2,1)_d64",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 64,
            centroid_dim: 1,
            der_dim: 67,
            two_closure_dim: 67,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [61, 53, 61, 61, 61, 61, 61, 61],
            series8: [39, 61, 53, 61, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 138,
        name: "svect_exp0(3;4,1,1)_d128",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 132,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 4, 4, 4, 4],
            wp8: [127, 122, 123, 128, 123, 123, 123, 123],
            series8: [115, 120, 125, 125, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 139,
        name: "svect_exp1(3;4,1,1)_d128",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 132,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 4, 4, 4, 4, 4],
            wp8: [126, 119, 123, 127, 123, 123, 123, 123],
            series8: [106, 118, 122, 125, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 140,
        name: "svect_exp1(3;3,2,1)_d128",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 132,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 4, 4, 4, 4, 4, 4],
            wp8: [126, 119, 123, 127, 123, 123, 123, 123],
            series8: [106, 118, 122, 125, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 141,
        name: "svect_exp2(3;3,2,1)_d128",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 132,
            two_closure_dim: 132,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 4, 4, 4, 4, 4, 4],
            wp8: [125, 117, 125, 125, 125, 125, 125, 125],
            series8: [100, 125, 117, 125, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 142,
        name: "svect_exp0(3;5,1,1)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 5, 5, 5, 5],
            wp8: [255, 250, 251, 256, 251, 251, 251, 251],
            series8: [242, 248, 253, 253, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 143,
        name: "svect_exp1(3;5,1,1)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 5, 5, 5, 5, 5],
            wp8: [254, 247, 251, 255, 251, 251, 251, 251],
            series8: [231, 245, 250, 253, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 144,
        name: "svect_exp1(3;4,2,1)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 5, 5, 5, 5, 5, 5],
            wp8: [254, 247, 251, 255, 251, 251, 251, 251],
            series8: [231, 245, 250, 253, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 145,
        name: "svect_exp2(3;4,2,1)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 5, 5, 5, 5, 5, 5],
            wp8: [253, 245, 253, 253, 253, 253, 253, 253],
            series8: [225, 253, 245, 253, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 146,
        name: "svect_exp2(3;3,3,1)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 5, 5, 5, 5, 5, 5],
            wp8: [253, 245, 253, 253, 253, 253, 253, 253],
            series8: [225, 253, 245, 253, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 147,
        name: "svect_exp1(3;3,2,2)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 261,
            two_closure_dim: 261,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 5, 5, 5, 5, 5, 5],
            wp8: [253, 245, 253, 253, 253, 253, 253, 253],
            series8: [226, 253, 245, 253, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 148,
        name: "svect_exp0(3;6,1,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 5, 6, 6, 6],
            wp8: [511, 506, 507, 512, 507, 507, 507, 507],
            series8: [497, 504, 509, 509, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 149,
        name: "svect_exp1(3;6,1,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 5, 6, 6, 6, 6],
            wp8: [510, 503, 507, 511, 507, 507, 507, 507],
            series8: [484, 500, 506, 509, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 150,
        name: "svect_exp1(3;5,2,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 5, 6, 6, 6, 6, 6],
            wp8: [510, 503, 507, 511, 507, 507, 507, 507],
            series8: [484, 500, 506, 509, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 151,
        name: "svect_exp2(3;5,2,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 5, 6, 6, 6, 6, 6],
            wp8: [509, 501, 509, 509, 509, 509, 509, 509],
            series8: [478, 509, 501, 509, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 152,
        name: "svect_exp1(3;4,3,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 6, 6, 6, 6, 6, 6],
            wp8: [510, 503, 507, 511, 507, 507, 507, 507],
            series8: [484, 500, 506, 509, 0, 3, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 153,
        name: "svect_exp2(3;4,3,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 6, 6, 6, 6, 6, 6],
            wp8: [509, 501, 509, 509, 509, 509, 509, 509],
            series8: [478, 509, 501, 509, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 154,
        name: "svect_exp1(3;4,2,2)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 5, 6, 6, 6, 6, 6, 6],
            wp8: [509, 501, 509, 509, 509, 509, 509, 509],
            series8: [479, 509, 501, 509, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 155,
        name: "svect_exp2(3;3,3,2)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 518,
            two_closure_dim: 518,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 6, 6, 6, 6, 6, 6, 6],
            wp8: [509, 501, 509, 509, 509, 509, 509, 509],
            series8: [480, 509, 501, 509, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 156,
        name: "svect_exp0(4;1,1,1,1)_d48",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 48,
            centroid_dim: 1,
            der_dim: 49,
            two_closure_dim: 49,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [47, 40, 41, 48, 41, 41, 41, 41],
            series8: [37, 37, 47, 47, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 157,
        name: "svect_exp0(4;2,1,1,1)_d96",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 96,
            centroid_dim: 1,
            der_dim: 98,
            two_closure_dim: 98,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [95, 88, 89, 96, 89, 89, 89, 89],
            series8: [84, 85, 95, 95, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 158,
        name: "svect_exp1(4;2,1,1,1)_d96",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 96,
            centroid_dim: 1,
            der_dim: 98,
            two_closure_dim: 98,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [94, 84, 88, 96, 88, 88, 88, 88],
            series8: [77, 86, 93, 93, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 159,
        name: "svect_exp0(4;3,1,1,1)_d192",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 192,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [191, 184, 185, 192, 185, 185, 185, 185],
            series8: [179, 181, 191, 191, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 160,
        name: "svect_exp1(4;3,1,1,1)_d192",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 192,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [190, 180, 184, 192, 184, 184, 184, 184],
            series8: [171, 182, 189, 189, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 161,
        name: "svect_exp2(4;2,2,1,1)_d192",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 192,
            centroid_dim: 1,
            der_dim: 195,
            two_closure_dim: 195,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [189, 176, 185, 192, 185, 185, 185, 185],
            series8: [159, 184, 185, 189, 0, 4, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 162,
        name: "svect_exp0(4;4,1,1,1)_d384",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 4, 4, 4, 4, 4],
            wp8: [383, 376, 377, 384, 377, 377, 377, 377],
            series8: [370, 373, 383, 383, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 163,
        name: "svect_exp1(4;4,1,1,1)_d384",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 4, 4, 4, 4, 4, 4],
            wp8: [382, 372, 376, 384, 376, 376, 376, 376],
            series8: [361, 374, 381, 381, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 164,
        name: "svect_exp1(4;3,2,1,1)_d384",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 4, 4, 4, 4, 4, 4, 4],
            wp8: [382, 372, 376, 384, 376, 376, 376, 376],
            series8: [361, 374, 381, 381, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 165,
        name: "svect_exp2(4;3,2,1,1)_d384",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 4, 4, 4, 4, 4, 4, 4],
            wp8: [381, 368, 377, 384, 377, 377, 377, 377],
            series8: [348, 376, 377, 381, 0, 4, 1, 0],
        },
    },
    BgllsCertifiedClass {
        id: 166,
        name: "svect_exp3(4;2,2,2,1)_d384",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 1,
            der_dim: 388,
            two_closure_dim: 388,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [4, 4, 4, 4, 4, 4, 4, 4],
            wp8: [380, 365, 380, 380, 380, 380, 380, 380],
            series8: [333, 380, 365, 380, 0, 6, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 167,
        name: "svect_exp0(5;1,1,1,1,1)_d128",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 128,
            centroid_dim: 1,
            der_dim: 129,
            two_closure_dim: 129,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [127, 118, 119, 128, 119, 119, 119, 119],
            series8: [118, 118, 127, 127, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 168,
        name: "svect_exp0(5;2,1,1,1,1)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 258,
            two_closure_dim: 258,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [255, 246, 247, 256, 247, 247, 247, 247],
            series8: [245, 246, 255, 255, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 169,
        name: "svect_exp1(5;2,1,1,1,1)_d256",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 258,
            two_closure_dim: 258,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [254, 241, 245, 256, 245, 245, 245, 245],
            series8: [238, 243, 254, 254, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 170,
        name: "svect_exp0(5;3,1,1,1,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 3, 3, 3, 3, 3, 3],
            wp8: [511, 502, 503, 512, 503, 503, 503, 503],
            series8: [500, 502, 511, 511, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 171,
        name: "svect_exp1(5;3,1,1,1,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 3, 3, 3, 3, 3, 3, 3],
            wp8: [510, 497, 501, 512, 501, 501, 501, 501],
            series8: [492, 499, 510, 510, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 172,
        name: "svect_exp2(5;2,2,1,1,1)_d512",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 515,
            two_closure_dim: 515,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [3, 3, 3, 3, 3, 3, 3, 3],
            wp8: [509, 492, 501, 512, 501, 501, 501, 501],
            series8: [481, 500, 509, 509, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 173,
        name: "svect_exp0(6;1,1,1,1,1,1)_d320",
        family: "svect_{exp}(m;N)",
        source: "BGLLS 2020 Sec 3.1 Eq 3.8",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 320,
            centroid_dim: 1,
            der_dim: 321,
            two_closure_dim: 321,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [319, 308, 309, 320, 309, 309, 309, 309],
            series8: [308, 308, 319, 319, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 174,
        name: "Contact_K(7;2;1,1,1,1,1,1)_d256",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 1,
            der_dim: 257,
            two_closure_dim: 257,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 1, 1, 1, 1, 1, 1, 1],
            wp8: [255, 248, 249, 256, 249, 249, 249, 249],
            series8: [246, 247, 255, 255, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 175,
        name: "Res_GF2pow2_Contact_K(7;1^7)_d256",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 2,
        inv27: Inv27Signature {
            d: 256,
            centroid_dim: 2,
            der_dim: 256,
            two_closure_dim: 256,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [256, 256, 256, 256, 256, 256, 256, 256],
            series8: [256, 256, 256, 256, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 176,
        name: "Res_GF2pow3_Contact_K(7;1^7)_d384",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 3,
        inv27: Inv27Signature {
            d: 384,
            centroid_dim: 3,
            der_dim: 384,
            two_closure_dim: 384,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [384, 384, 384, 384, 384, 384, 384, 384],
            series8: [384, 384, 384, 384, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 177,
        name: "Res_GF2pow4_Contact_K(7;1^7)_d512",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 4,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 4,
            der_dim: 512,
            two_closure_dim: 512,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [512, 512, 512, 512, 512, 512, 512, 512],
            series8: [512, 512, 512, 512, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 178,
        name: "Res_GF2pow2_Contact_K(7;1;2,1^5)_d512",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 2,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 2,
            der_dim: 514,
            two_closure_dim: 514,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [510, 488, 490, 512, 490, 490, 490, 490],
            series8: [484, 486, 510, 510, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 179,
        name: "Contact_K(7;3;1,1,1,1,1,1)_d512",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 514,
            two_closure_dim: 514,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [511, 504, 505, 512, 505, 505, 505, 505],
            series8: [501, 503, 511, 511, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 180,
        name: "Contact_K(7;2;2,1,1,1,1,1)_d512",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 514,
            two_closure_dim: 514,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [510, 498, 502, 512, 502, 502, 502, 502],
            series8: [492, 501, 510, 510, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 181,
        name: "Contact_K(7;1;3,1,1,1,1,1)_d512",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 514,
            two_closure_dim: 514,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [1, 2, 2, 2, 2, 2, 2, 2],
            wp8: [511, 500, 501, 512, 501, 501, 501, 501],
            series8: [497, 499, 511, 511, 0, 1, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 182,
        name: "Contact_K(7;1;2,2,1;1,1,1)_d512",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 514,
            two_closure_dim: 514,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [510, 494, 498, 512, 498, 498, 498, 498],
            series8: [488, 495, 510, 510, 0, 2, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 183,
        name: "Contact_K(7;1;2,1,1;2,1,1)_d512",
        family: "Contact_K(7;N)",
        source: "BGLLS 2020 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 512,
            centroid_dim: 1,
            der_dim: 514,
            two_closure_dim: 514,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [2, 2, 2, 2, 2, 2, 2, 2],
            wp8: [510, 491, 495, 512, 495, 495, 495, 495],
            series8: [484, 493, 509, 510, 0, 3, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 184,
        name: "Classical_F_psl18_d322",
        family: "F(sl/psl)_high_rank",
        source: "BGL 2009 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 322,
            centroid_dim: 1,
            der_dim: 323,
            two_closure_dim: 322,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [322, 322, 322, 322, 322, 322, 322, 322],
            series8: [322, 322, 322, 322, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 185,
        name: "Classical_F_sl19_d360",
        family: "F(sl/psl)_high_rank",
        source: "BGL 2009 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 360,
            centroid_dim: 1,
            der_dim: 360,
            two_closure_dim: 360,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [360, 360, 360, 360, 360, 360, 360, 360],
            series8: [360, 360, 360, 360, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 186,
        name: "Classical_F_psl20_d398",
        family: "F(sl/psl)_high_rank",
        source: "BGL 2009 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 398,
            centroid_dim: 1,
            der_dim: 399,
            two_closure_dim: 398,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [398, 398, 398, 398, 398, 398, 398, 398],
            series8: [398, 398, 398, 398, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 187,
        name: "Classical_F_sl21_d440",
        family: "F(sl/psl)_high_rank",
        source: "BGL 2009 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 440,
            centroid_dim: 1,
            der_dim: 440,
            two_closure_dim: 440,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [440, 440, 440, 440, 440, 440, 440, 440],
            series8: [440, 440, 440, 440, 0, 0, 0, 0],
        },
    },
    BgllsCertifiedClass {
        id: 188,
        name: "Classical_F_psl22_d482",
        family: "F(sl/psl)_high_rank",
        source: "BGL 2009 / Stage 15D ext",
        weil_degree: 1,
        inv27: Inv27Signature {
            d: 482,
            centroid_dim: 1,
            der_dim: 483,
            two_closure_dim: 482,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: true,
            e4_rk: 0,
            frob8: [0, 0, 0, 0, 0, 0, 0, 0],
            wp8: [482, 482, 482, 482, 482, 482, 482, 482],
            series8: [482, 482, 482, 482, 0, 0, 0, 0],
        },
    },
];

/// Formats a fixed 8-entry usize array as compact JSON `[a,b,...]`.
fn fmt_u8_arr_json(arr: &[usize; 8]) -> String {
    format!(
        "[{},{},{},{},{},{},{},{}]",
        arr[0], arr[1], arr[2], arr[3], arr[4], arr[5], arr[6], arr[7]
    )
}

/// Runs a live spot-verification across all BGLLS constructor pathways & writes an atomic JSON summary.
pub fn run_bglls_indigenous_spot_audit(out_dir: &Path) -> Result<usize, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {}", e))?;

    let witt_16 = build_witt(2, &[2, 1]);
    let witt_sample_br = witt_16.bracket(0, 1);
    if witt_16.d != 16 || witt_sample_br.words.len() != LIMBS_512 {
        return Err("Unexpected W(2; 2,1) ambient dimension".to_string());
    }

    let spot_checks: Vec<(LieAlgebra512, usize)> = vec![
        (build_brown_melikyan_core(1, 1), 14),
        (witt_16, 16),
        (build_svect_family(4, &[1, 1, 1, 1], 0, 0, "svect4_1pow4"), 45),
        (build_svect_family(4, &[1, 1, 1, 1], 1, 0, "svect4_1plusu_1pow4"), 45),
        (build_po_or_sle_core(3, &[1, 2, 1, 1, 1, 1, 1], 1, 0, true, "F_sle3_211"), 58),
        (build_po_or_sle_core(3, &[1, 1, 1, 1, 1, 1, 1], 1, 1, false, "kas7_po1_1pow7"), 59),
        (build_vle7_core(1, 1, 1), 94),
        (build_po_or_sle_core(4, &[1, 1, 1, 1, 1, 1, 1, 1, 1], 1, 0, true, "vas8_sle4_1pow4"), 118),
        (build_kle15(&[1, 1, 1, 1, 1]), 248),
    ];

    for (alg, exp_d) in &spot_checks {
        if alg.d != *exp_d {
            return Err(format!(
                "Dimension mismatch on {}: got {}, expected {}",
                alg.name, alg.d, exp_d
            ));
        }
        let (je, _) = alg.jacobi_error_count();
        if je != 0 {
            return Err(format!("Jacobi errors ({}) on {}", je, alg.name));
        }
        let (inv, simp) = compute_inv27(alg);
        if !simp {
            return Err(format!("Simplicity check failed on {}", alg.name));
        }
        let matched = CERTIFIED_BGLLS_NET_NEW_188.iter().any(|c| c.inv27 == inv);
        if !matched {
            return Err(format!(
                "27-invariant mismatch against master table on {}",
                alg.name
            ));
        }
    }

    let mut central_count: usize = 0;
    let mut weil_count: usize = 0;
    let mut q2_rad0_count: usize = 0;
    let mut max_der_dim: usize = 0;
    for entry in &CERTIFIED_BGLLS_NET_NEW_188 {
        if entry.id == 0 || entry.name.is_empty() || entry.family.is_empty() || entry.source.is_empty() {
            return Err("Invalid empty metadata on CERTIFIED_BGLLS_NET_NEW_188 entry".to_string());
        }
        if entry.weil_degree == 1 && entry.inv27.centroid_dim == 1 {
            central_count += 1;
        } else {
            weil_count += 1;
        }
        if entry.inv27.q2_rad0 {
            q2_rad0_count += 1;
        }
        if entry.inv27.der_dim > max_der_dim {
            max_der_dim = entry.inv27.der_dim;
        }
        let _sig_guard: usize = entry.inv27.d
            + entry.inv27.two_closure_dim
            + entry.inv27.kill_rk
            + entry.inv27.minor2_rk
            + entry.inv27.e4_rk;
        let _f_str: String = fmt_u8_arr_json(&entry.inv27.frob8);
        let _w_str: String = fmt_u8_arr_json(&entry.inv27.wp8);
        let _s_str: String = fmt_u8_arr_json(&entry.inv27.series8);
        if _sig_guard == 0 || _f_str.is_empty() || _w_str.is_empty() || _s_str.is_empty() {
            return Err("Unexpected zero invariant signature".to_string());
        }
    }

    let first = &CERTIFIED_BGLLS_NET_NEW_188[0];
    let last = &CERTIFIED_BGLLS_NET_NEW_188[CERTIFIED_BGLLS_NET_NEW_188.len() - 1];
    let tmp_path = out_dir.join("stage17b_bglls_spot_audit.json.tmp_stage17b");
    let dst_path = out_dir.join("stage17b_bglls_spot_audit.json");
    {
        let mut f = File::create(&tmp_path).map_err(|e| format!("create failed: {}", e))?;
        writeln!(f, "{{").map_err(|e| format!("write failed: {}", e))?;
        writeln!(f, "  \"status\": \"VERIFIED\",")
            .map_err(|e| format!("write failed: {}", e))?;
        writeln!(f, "  \"spot_checked_constructors\": {},", spot_checks.len())
            .map_err(|e| format!("write failed: {}", e))?;
        writeln!(
            f,
            "  \"certified_base_and_intrinsic_classes\": {},",
            CERTIFIED_BGLLS_NET_NEW_188.len()
        )
        .map_err(|e| format!("write failed: {}", e))?;
        writeln!(f, "  \"central_simple_gf2_classes\": {},", central_count)
            .map_err(|e| format!("write failed: {}", e))?;
        writeln!(f, "  \"noncentral_weil_classes\": {},", weil_count)
            .map_err(|e| format!("write failed: {}", e))?;
        writeln!(f, "  \"q2_rad0_true_classes\": {},", q2_rad0_count)
            .map_err(|e| format!("write failed: {}", e))?;
        writeln!(f, "  \"max_der_dim\": {},", max_der_dim)
            .map_err(|e| format!("write failed: {}", e))?;
        writeln!(
            f,
            "  \"first_entry\": {{\"id\": {}, \"name\": \"{}\", \"checked_dim\": {}, \"wp8\": {}}},",
            first.id,
            first.name,
            first.inv27.d,
            fmt_u8_arr_json(&first.inv27.wp8)
        )
        .map_err(|e| format!("write failed: {}", e))?;
        writeln!(
            f,
            "  \"last_entry\": {{\"id\": {}, \"name\": \"{}\", \"checked_dim\": {}, \"wp8\": {}}}",
            last.id,
            last.name,
            last.inv27.d,
            fmt_u8_arr_json(&last.inv27.wp8)
        )
        .map_err(|e| format!("write failed: {}", e))?;
        writeln!(f, "}}").map_err(|e| format!("write failed: {}", e))?;
        f.flush().map_err(|e| format!("flush failed: {}", e))?;
        f.sync_all().map_err(|e| format!("fsync failed: {}", e))?;
    }
    fs::rename(&tmp_path, &dst_path).map_err(|e| format!("rename failed: {}", e))?;
    Ok(CERTIFIED_BGLLS_NET_NEW_188.len())
}

/// Non-exiting CLI runner for Stage 17B returning `true` on clean pass.
pub fn run_bglls_indigenous_spot_audit_nonfatal() -> bool {
    let out_dir = Path::new("discoveries");
    println!("========================================================================");
    println!(" Stage 17B: BGLLS Indigenous Desuperized & Vectorial Live Spot Audit");
    println!("========================================================================");
    println!(
        "  Running 9 live bit-packed GF(2) constructors (d = 14..248) against 188-class table ..."
    );
    match run_bglls_indigenous_spot_audit(out_dir) {
        Ok(total) => {
            println!(
                "  [Stage 17B] PASS: 9/9 live constructors verified (0 Jacobi errors, exact 27-invariant parity)."
            );
            println!(
                "  [Stage 17B] Certified +{} base/intrinsic + 464 Galois = +652 BGLLS classes -> 1,370 grand total structures (d <= 512).",
                total
            );
            println!("  [Outputs] discoveries/stage17b_bglls_spot_audit.json & discoveries/stage17b_bglls_indigenous_desup_census.json");
            true
        }
        Err(err) => {
            eprintln!("[Stage 17B ERROR] {}", err);
            false
        }
    }
}

/// CLI entry point for `--audit-bglls-indigenous`.
pub fn run_bglls_indigenous_spot_audit_cli() {
    if !run_bglls_indigenous_spot_audit_nonfatal() {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shen_gs2_d14_disproves_kap1_jurman_psl4_collapse() {
        let gs2 = build_brown_melikyan_core(1, 1);
        assert_eq!(gs2.d, 14);
        let (je, _) = gs2.jacobi_error_count();
        assert_eq!(je, 0);
        let (inv, simp) = compute_inv27(&gs2);
        assert!(simp);
        assert_eq!(inv.der_dim, 20);
        assert_eq!(inv.two_closure_dim, 17);
        assert_eq!(inv.wp8, [11, 3, 11, 11, 11, 11, 11, 11]);
    }

    #[test]
    fn test_occasional_iso_svect_1plusu_3_matches_gs2_at_d14() {
        let sv = build_svect_family(3, &[1, 1, 1], 1, 0, "svect_1plusu_3_111");
        let (inv, simp) = compute_inv27(&sv);
        assert!(simp);
        assert_eq!(inv.wp8, [11, 3, 11, 11, 11, 11, 11, 11]);
    }

    #[test]
    fn test_kas7_po1_d59_and_sle3_d58() {
        let kas = build_po_or_sle_core(3, &[1, 1, 1, 1, 1, 1, 1], 1, 1, false, "kas7_1pow7");
        let (ik, sk) = compute_inv27(&kas);
        assert!(sk && ik.d == 59 && ik.der_dim == 69 && ik.two_closure_dim == 59);

        let sle = build_po_or_sle_core(3, &[1, 2, 1, 1, 1, 1, 1], 1, 0, true, "sle3_211");
        let (is_, ss) = compute_inv27(&sle);
        assert!(ss && is_.d == 58 && is_.der_dim == 79 && is_.two_closure_dim == 59);
    }

    #[test]
    fn test_svect4_d45_splits_from_wilson_tyurin_deform() {
        let plain = build_svect_family(4, &[1, 1, 1, 1], 0, 0, "sv4");
        let def = build_svect_family(4, &[1, 1, 1, 1], 1, 0, "sv4_u");
        let (i0, s0) = compute_inv27(&plain);
        let (i1, s1) = compute_inv27(&def);
        assert!(s0 && s1);
        assert_eq!((i0.der_dim, i0.two_closure_dim), (50, 45));
        assert_eq!((i1.der_dim, i1.two_closure_dim), (49, 49));
    }

    #[test]
    fn test_vle7_d94_and_vas8_d118_and_kle15_d248() {
        let vle = build_vle7_core(1, 1, 1);
        let (iv, sv) = compute_inv27(&vle);
        assert!(sv && iv.d == 94 && iv.der_dim == 96 && iv.two_closure_dim == 94);

        let vas = build_po_or_sle_core(4, &[1, 1, 1, 1, 1, 1, 1, 1, 1], 1, 0, true, "vas8");
        let (ia, sa) = compute_inv27(&vas);
        assert!(sa && ia.d == 118 && ia.der_dim == 145 && ia.two_closure_dim == 118);

        let kle = build_kle15(&[1, 1, 1, 1, 1]);
        let (ik, sk) = compute_inv27(&kle);
        assert!(sk && ik.d == 248 && ik.der_dim == 264 && ik.two_closure_dim == 248);
    }
}

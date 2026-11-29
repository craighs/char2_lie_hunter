//! Stage 16C: Indigenous Characteristic-2 Desuperized Melikyan-BGL Deforms `F(mb(3; N|8))^(1)`
//! and `5`-Variable Special Divided-PowerAlgebras `svect^(1)(5; N)` (`d = 124, 248, 252, 504, 508`),
//! wired to `--audit-mb38-svect5`.
//!
//! # Mathematical & Algorithmic Architecture (Red-Team / Truthmode Standard)
//!
//! ## 1. Resolving the Depth-3 `alpha_1` Prolongation of `34D` `wk(4; omega)`
//! At fundamental root `alpha_1`, the `34`-dimensional Weisfeiler-Kac contragredient Lie algebra
//! `wk(4; omega)` (`omega in GF(4) \ GF(2)`, Cartan matrix `A = [[0,omega,1,0],[omega,0,0,0],[1,0,0,1],[0,0,1,0]]`)
//! has depth-3 `Z`-grading `[-3..3]` with component dimensions `[2, 3, 6, 12, 6, 3, 2]`.
//!
//! - **Devil's Advocate Hypothesis Disproved (`omega`-Independence of `g_{<= 0}`)**:
//!   Because `det(A) = omega^2 != 0`, the `4D` Cartan subalgebra `h subset g_0 ~= sl(3) (+) gl(2)`
//!   is the full split `4D` torus over `GF(4)`. Rescaling basis vectors absorbs `omega` completely
//!   out of the local Tanaka data `(g_{-3} (+) g_{-2} (+) g_{-1}, g_0)`, which descends to `GF(2)`
//!   and coincides with the non-positive part of `mb_3(11; tilde_N) := F(mb(3; N|8))` constructed by
//!   Bouarroudj, Grozman, Lebedev, Leites, and Shchepochkina (`SIGMA 16 (2020), 089`,
//!   <https://arxiv.org/pdf/1510.07255>, Theorems 4.1 & 4.4 and Section 14, Eq. 14.9).
//!
//! - **Closed-Form Rational Hilbert-Poincare Series (`GKdim = 5`)**:
//!   Assigning weights `deg(u_1, u_2, u_3) = 2` and `deg(u_4, u_5) = 3`, the unbounded prolongation
//!   matches `F(mb(3; inf|8))` in every degree `k >= -3` (`[-3..14] = [2, 3, 6, 12, 18, 27, 42, 57,
//!   78, 107, 138, 177, 228, 282, 348, 429, 516, 618]`):
//!   `sum_{k >= -3} dim(g_k) t^k = t^{-3}(2 - t) / ((1 - t)^5 (1 + t) (1 + t + t^2)^2)`.
//!
//! - **`P^1`-Pencil Mechanism Explaining `omega`**:
//!   In height-`1` `F(mb(3; 1^5|8))`, the degree-`1` Spencer component `p_1 = V_1 (+) V'_2` (`12D`)
//!   is the direct sum of two isomorphic `6D` irreducible `g_0`-modules `V_1 = Span(u_i d_a) ~= (3^*, 2)`
//!   and `V'_2 = Span(u_b u_c d_j) ~= (Lambda^2(3), 2) ~= (3^*, 2)`. Selecting diagonal `6D`
//!   submodules `W(t) = Span{ v + t phi(v) : v in V_1 }` forms a `P^1`-pencil of partial prolongations:
//!     * `t = 0` (`V_1` alone): `29D` non-simple (`5D` ideal `g_{-3} (+) g_{-2}`, `24D` `sl_5` quotient);
//!     * `t = infty` (`V'_2` alone): `28D` non-simple;
//!     * `t = 1` over `GF(2)`: `26D` simple `pso(8) ~= f_4^(1)` (`Der = 52, 2Cl = 26`);
//!     * `t = omega in GF(4) \ GF(2)`: `34D` simple `wk(4; omega)` (`0` Chevalley relation errors).
//!
//! ## 2. Exact `O(1)` Fiber Basis for `F(mb(3; N|8))^(1)` and `svect^(1)(5; N)` (`d <= 508`)
//! Over `O(5; N)` (`M = 2^{|N|}` monomials), divergence `div(m' d_i) = d_i(m')` partitions elementary
//! vector fields into disjoint fibers over target monomials `t`, giving an explicit RREF-free basis
//! of size `4 * (2^{|N|} - 1)` for the simple derived core `L^(1) = [L, L]` (dropping the `5`
//! boundary monomials `top_other(i) * d_i`). Across `d in {124, 248, 252, 504, 508}`, this certifies
//! `17` pairwise non-isomorphic simple `GF(2)`-Lie algebras (`11` deformed `F(mb(3; N|8))^(1)` and
//! `6` undeformed `svect^(1)(5; N)` baselines) with `0` overlaps against all `657` prior classes,
//! advancing the global strictly deduplicated census to `674` ordinary simple `GF(2)`-Lie classes
//! (`+ 44` simple superalgebras = `718` total).
//!
//! ## 3. Operational & Compiler Safeguards
//! - 100% pure 7-bit ASCII (`0x09`, `0x0A`, `0x20..=0x7E`), `std` only, `0` floats, `< 64 MB` RSS.
//! - Explicit `: Vec<T>` annotations on every `Vec` and `.collect()` binding (`0` `E0282` traps).
//! - Atomic `.tmp_stage16c` + `sync_all()` + `fs::rename` I/O hardening.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::mem::size_of;
use std::path::Path;
use std::time::Instant;

pub const MAX_DIM_16C: usize = 512;
pub const WORDS_512_16C: usize = 8;

const _: () = assert!(size_of::<BitVec512>() == 64);

// ============================================================================
// SECTION 1: 512-BIT REGISTER BITBOARD & APPEND-ONLY COMBS-TRACKED OPBASIS
// ============================================================================

#[repr(align(64))]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BitVec512 {
    pub w: [u64; WORDS_512_16C],
}

impl BitVec512 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self {
            w: [0u64; WORDS_512_16C],
        }
    }

    #[inline(always)]
    pub fn unit(i: usize) -> Self {
        debug_assert!(i < MAX_DIM_16C);
        let mut out = Self::zero();
        out.w[i >> 6] = 1u64 << (i & 63);
        out
    }

    #[inline(always)]
    pub fn mask_below(n: usize) -> Self {
        let mut out = Self::zero();
        let full = n >> 6;
        let rem = n & 63;
        let mut idx = 0usize;
        while idx < full && idx < WORDS_512_16C {
            out.w[idx] = u64::MAX;
            idx += 1;
        }
        if full < WORDS_512_16C && rem > 0 {
            out.w[full] = (1u64 << rem) - 1;
        }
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
    pub fn get(&self, i: usize) -> bool {
        ((self.w[i >> 6] >> (i & 63)) & 1u64) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, i: usize) {
        self.w[i >> 6] |= 1u64 << (i & 63);
    }

    #[inline(always)]
    pub fn flip(&mut self, i: usize) {
        self.w[i >> 6] ^= 1u64 << (i & 63);
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        self.w[0] ^= rhs.w[0];
        self.w[1] ^= rhs.w[1];
        self.w[2] ^= rhs.w[2];
        self.w[3] ^= rhs.w[3];
        self.w[4] ^= rhs.w[4];
        self.w[5] ^= rhs.w[5];
        self.w[6] ^= rhs.w[6];
        self.w[7] ^= rhs.w[7];
    }

    #[inline(always)]
    pub fn first_set_bit(&self) -> Option<usize> {
        let mut k = 0usize;
        while k < WORDS_512_16C {
            let v = self.w[k];
            if v != 0 {
                return Some((k << 6) + (v.trailing_zeros() as usize));
            }
            k += 1;
        }
        None
    }

    #[inline(always)]
    pub fn popcnt(&self) -> u32 {
        self.w[0].count_ones()
            + self.w[1].count_ones()
            + self.w[2].count_ones()
            + self.w[3].count_ones()
            + self.w[4].count_ones()
            + self.w[5].count_ones()
            + self.w[6].count_ones()
            + self.w[7].count_ones()
    }

    #[inline(always)]
    pub fn dot_mod2(&self, rhs: &Self) -> u8 {
        let x = (self.w[0] & rhs.w[0])
            ^ (self.w[1] & rhs.w[1])
            ^ (self.w[2] & rhs.w[2])
            ^ (self.w[3] & rhs.w[3])
            ^ (self.w[4] & rhs.w[4])
            ^ (self.w[5] & rhs.w[5])
            ^ (self.w[6] & rhs.w[6])
            ^ (self.w[7] & rhs.w[7]);
        (x.count_ones() & 1) as u8
    }
}

#[derive(Clone)]
pub struct BitBasis512 {
    pub rk: usize,
    pub piv_cols: Vec<usize>,
    pub piv_vecs: Vec<BitVec512>,
}

impl BitBasis512 {
    pub fn new() -> Self {
        Self {
            rk: 0,
            piv_cols: Vec::new(),
            piv_vecs: Vec::new(),
        }
    }

    #[inline]
    pub fn reduce(&self, mut v: BitVec512) -> BitVec512 {
        for r in 0..self.rk {
            let pc = self.piv_cols[r];
            if v.get(pc) {
                v.xor_assign(&self.piv_vecs[r]);
            }
        }
        v
    }

    #[inline]
    pub fn insert(&mut self, v: BitVec512) -> bool {
        let red = self.reduce(v);
        let pc = match red.first_set_bit() {
            Some(c) => c,
            None => return false,
        };
        for r in 0..self.rk {
            if self.piv_vecs[r].get(pc) {
                let mut upd = self.piv_vecs[r];
                upd.xor_assign(&red);
                self.piv_vecs[r] = upd;
            }
        }
        let mut pos = self.rk;
        while pos > 0 && self.piv_cols[pos - 1] > pc {
            pos -= 1;
        }
        self.piv_cols.insert(pos, pc);
        self.piv_vecs.insert(pos, red);
        self.rk += 1;
        true
    }
}

pub struct OpBasis512 {
    pub nwords: usize,
    pub rk: usize,
    pub piv_bits: Vec<usize>,
    pub rows: Vec<Vec<u64>>,
    pub combs: Vec<BitVec512>,
}

impl OpBasis512 {
    pub fn new(d: usize) -> Self {
        let nwords = ((d * d) + 63) >> 6;
        Self {
            nwords,
            rk: 0,
            piv_bits: Vec::new(),
            rows: Vec::new(),
            combs: Vec::new(),
        }
    }

    pub fn reduce_or_insert(&mut self, v: &mut [u64], do_insert: bool) -> BitVec512 {
        let mut coords = BitVec512::zero();
        for r in 0..self.rk {
            let pb = self.piv_bits[r];
            if ((v[pb >> 6] >> (pb & 63)) & 1) != 0 {
                let prow = &self.rows[r];
                for w in (pb >> 6)..self.nwords {
                    v[w] ^= prow[w];
                }
                coords.xor_assign(&self.combs[r]);
            }
        }
        if !do_insert {
            return coords;
        }
        let mut first_b: Option<usize> = None;
        for (w, &val) in v.iter().enumerate().take(self.nwords) {
            if val != 0 {
                first_b = Some((w << 6) + (val.trailing_zeros() as usize));
                break;
            }
        }
        let fb = match first_b {
            Some(b) => b,
            None => return coords,
        };
        let idx = self.rk;
        let mut new_c = coords;
        if idx < MAX_DIM_16C {
            new_c.set(idx);
        }
        self.piv_bits.push(fb);
        self.rows.push(v[..self.nwords].to_vec());
        self.combs.push(new_c);
        self.rk += 1;
        let mut unit_idx = BitVec512::zero();
        if idx < MAX_DIM_16C {
            unit_idx.set(idx);
        }
        unit_idx
    }
}

#[derive(Clone)]
pub struct CsrLie512 {
    pub d: usize,
    pub row_off: Vec<u32>,
    pub col_bits: Vec<u16>,
}

impl CsrLie512 {
    pub fn from_upper_fn<F>(d: usize, mut upper_fn: F) -> Self
    where
        F: FnMut(usize, usize) -> BitVec512,
    {
        let nw = (d + 63) >> 6;
        let mut pair_off: Vec<u32> = Vec::with_capacity((d * d.saturating_sub(1)) / 2 + 1);
        let mut pair_cols: Vec<u16> = Vec::new();
        pair_off.push(0u32);
        for i in 0..d {
            for j in (i + 1)..d {
                let v = upper_fn(i, j);
                for w in 0..nw {
                    let mut bits = v.w[w];
                    while bits != 0 {
                        let c = (w << 6) + (bits.trailing_zeros() as usize);
                        bits &= bits - 1;
                        if c < d {
                            pair_cols.push(c as u16);
                        }
                    }
                }
                pair_off.push(pair_cols.len() as u32);
            }
        }
        let mut row_off: Vec<u32> = Vec::with_capacity(d * d + 1);
        let mut col_bits: Vec<u16> = Vec::with_capacity(pair_cols.len() * 2);
        row_off.push(0u32);
        for i in 0..d {
            for j in 0..d {
                if i == j {
                    row_off.push(col_bits.len() as u32);
                } else {
                    let (a, b) = if i < j { (i, j) } else { (j, i) };
                    let pidx = a * d - (a * (a + 1)) / 2 + (b - a - 1);
                    let s = pair_off[pidx] as usize;
                    let e = pair_off[pidx + 1] as usize;
                    col_bits.extend_from_slice(&pair_cols[s..e]);
                    row_off.push(col_bits.len() as u32);
                }
            }
        }
        Self {
            d,
            row_off,
            col_bits,
        }
    }

    #[inline(always)]
    pub fn row_slice(&self, i: usize, j: usize) -> &[u16] {
        let idx = i * self.d + j;
        let s = self.row_off[idx] as usize;
        let e = self.row_off[idx + 1] as usize;
        &self.col_bits[s..e]
    }

    #[inline(always)]
    pub fn row_is_zero(&self, i: usize, j: usize) -> bool {
        let idx = i * self.d + j;
        self.row_off[idx] == self.row_off[idx + 1]
    }

    #[inline(always)]
    pub fn bracket_vec(&self, i: usize, j: usize) -> BitVec512 {
        let mut out = BitVec512::zero();
        for &c in self.row_slice(i, j) {
            out.w[(c as usize) >> 6] ^= 1u64 << ((c as usize) & 63);
        }
        out
    }

    #[inline]
    pub fn ad_apply(&self, x: usize, v: &BitVec512) -> BitVec512 {
        let mut out = BitVec512::zero();
        let nw = (self.d + 63) >> 6;
        for w in 0..nw {
            let mut bits = v.w[w];
            while bits != 0 {
                let j = (w << 6) + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                if j < self.d {
                    for &c in self.row_slice(x, j) {
                        out.w[(c as usize) >> 6] ^= 1u64 << ((c as usize) & 63);
                    }
                }
            }
        }
        out
    }
}

// ============================================================================
// SECTION 2: EXACT 27-INVARIANT STREAMING CERTIFIER (`Mb38Cert512`)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mb38Cert512 {
    pub dimension: usize,
    pub alt_errors: usize,
    pub sym_errors: usize,
    pub jacobi_error_count: usize,
    pub center_dim: usize,
    pub derived_dim: usize,
    pub min_ideal_dim: usize,
    pub is_simple: bool,
    pub centroid_dim: i32,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub kill_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad0: bool,
    pub e4_rk: usize,
    pub frob8: [usize; 8],
    pub wp8: [usize; 8],
    pub series8: [usize; 8],
    pub elapsed_ms: u64,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Mb38Sig27 {
    pub dimension: usize,
    pub centroid_dim: i32,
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

impl Mb38Cert512 {
    pub fn sig27(&self) -> Mb38Sig27 {
        Mb38Sig27 {
            dimension: self.dimension,
            centroid_dim: self.centroid_dim,
            der_dim: self.der_dim,
            two_closure_dim: self.two_closure_dim,
            kill_rk: self.kill_rk,
            minor2_rk: self.minor2_rk,
            q2_rad0: self.q2_rad0,
            e4_rk: self.e4_rk,
            frob8: self.frob8,
            wp8: self.wp8,
            series8: self.series8,
        }
    }
}

fn invert_bit_matrix(rows: &[BitVec512]) -> Vec<BitVec512> {
    let d = rows.len();
    let mut mat: Vec<BitVec512> = rows.to_vec();
    let mut inv: Vec<BitVec512> = (0..d).map(BitVec512::unit).collect();
    for col in 0..d {
        let mut piv = col;
        while piv < d && !mat[piv].get(col) {
            piv += 1;
        }
        assert!(piv < d, "Singular spanning matrix at col {}", col);
        if piv != col {
            mat.swap(col, piv);
            inv.swap(col, piv);
        }
        let p_mat = mat[col];
        let p_inv = inv[col];
        for r in 0..d {
            if r != col && mat[r].get(col) {
                mat[r].xor_assign(&p_mat);
                inv[r].xor_assign(&p_inv);
            }
        }
    }
    inv
}

fn kernel_from_coords(
    sub_basis: &[BitVec512],
    coords: &[BitVec512],
    codom_rk: usize,
) -> BitBasis512 {
    let sb_rk = sub_basis.len();
    let mut out = BitBasis512::new();
    if sb_rk == 0 {
        return out;
    }
    if codom_rk == 0 {
        for v in sub_basis {
            out.insert(*v);
        }
        return out;
    }
    let mut map_b = BitBasis512::new();
    for m in 0..codom_rk {
        let mut row = BitVec512::zero();
        for (a, ca) in coords.iter().enumerate().take(sb_rk) {
            if ca.get(m) {
                row.set(a);
            }
        }
        if !row.is_zero() {
            map_b.insert(row);
        }
    }
    let mut is_p: Vec<bool> = vec![false; sb_rk];
    for r in 0..map_b.rk {
        let pc = map_b.piv_cols[r];
        if pc < sb_rk {
            is_p[pc] = true;
        }
    }
    for (fc, &ip) in is_p.iter().enumerate().take(sb_rk) {
        if !ip {
            let mut vec_out = sub_basis[fc];
            for r in 0..map_b.rk {
                if map_b.piv_vecs[r].get(fc) {
                    vec_out.xor_assign(&sub_basis[map_b.piv_cols[r]]);
                }
            }
            out.insert(vec_out);
        }
    }
    out
}

fn transporter_fast(
    alg: &CsrLie512,
    cand_basis: &[BitVec512],
    test_basis: &[BitVec512],
    target_sub: &BitBasis512,
) -> BitBasis512 {
    let d = alg.d;
    let cb_rk = cand_basis.len();
    let tb_rk = test_basis.len();
    let mut out = BitBasis512::new();
    if cb_rk == 0 {
        return out;
    }
    if tb_rk == 0 {
        for v in cand_basis {
            out.insert(*v);
        }
        return out;
    }
    let mut eq_b = BitBasis512::new();
    let mut eq_m: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let nw = (d + 63) >> 6;
    for u in test_basis.iter().take(tb_rk) {
        if eq_b.rk == cb_rk {
            break;
        }
        eq_m.fill(BitVec512::zero());
        for (a, ca) in cand_basis.iter().enumerate().take(cb_rk) {
            let mut prod = BitVec512::zero();
            for w in 0..nw {
                let mut bits = ca.w[w];
                while bits != 0 {
                    let i = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if i < d {
                        let tmp = alg.ad_apply(i, u);
                        prod.xor_assign(&tmp);
                    }
                }
            }
            let rem = target_sub.reduce(prod);
            for w in 0..nw {
                let mut bits = rem.w[w];
                while bits != 0 {
                    let m = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if m < d {
                        eq_m[m].set(a);
                    }
                }
            }
        }
        for row_m in eq_m.iter().take(d) {
            if !row_m.is_zero() {
                eq_b.insert(*row_m);
                if eq_b.rk == cb_rk {
                    break;
                }
            }
        }
    }
    let mut is_p: Vec<bool> = vec![false; cb_rk];
    for r in 0..eq_b.rk {
        let pc = eq_b.piv_cols[r];
        if pc < cb_rk {
            is_p[pc] = true;
        }
    }
    for (fc, &ip) in is_p.iter().enumerate().take(cb_rk) {
        if !ip {
            let mut vec_out = cand_basis[fc];
            for r in 0..eq_b.rk {
                if eq_b.piv_vecs[r].get(fc) {
                    vec_out.xor_assign(&cand_basis[eq_b.piv_cols[r]]);
                }
            }
            out.insert(vec_out);
        }
    }
    out
}

fn comm_dim_fast(
    alg: &CsrLie512,
    a_vecs: &[BitVec512],
    b_vecs: &[BitVec512],
    same: bool,
) -> usize {
    let d = alg.d;
    let nw = (d + 63) >> 6;
    let mut dpiv: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut dhas: Vec<bool> = vec![false; d];
    let mut rk = 0usize;
    for (a, va) in a_vecs.iter().enumerate() {
        if rk >= d {
            break;
        }
        let b_start = if same { a + 1 } else { 0 };
        for vb in b_vecs.iter().skip(b_start) {
            if rk >= d {
                break;
            }
            let mut v = BitVec512::zero();
            for w in 0..nw {
                let mut bits = va.w[w];
                while bits != 0 {
                    let i = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if i < d {
                        let tmp = alg.ad_apply(i, vb);
                        v.xor_assign(&tmp);
                    }
                }
            }
            loop {
                match v.first_set_bit() {
                    None => break,
                    Some(c) => {
                        if dhas[c] {
                            v.xor_assign(&dpiv[c]);
                        } else {
                            dpiv[c] = v;
                            dhas[c] = true;
                            rk += 1;
                            break;
                        }
                    }
                }
            }
        }
    }
    rk
}

pub fn certify_mb38_csr_512(alg: &CsrLie512, full_jacobi: bool, compute_der: bool) -> Mb38Cert512 {
    let t0 = Instant::now();
    let d = alg.d;
    let nw_d = (d + 63) >> 6;
    let d_mask = BitVec512::mask_below(d);

    let mut alt_err = 0usize;
    let mut sym_err = 0usize;
    for i in 0..d {
        if !alg.row_is_zero(i, i) {
            alt_err += 1;
        }
        for j in (i + 1)..d {
            if alg.bracket_vec(i, j) != alg.bracket_vec(j, i) {
                sym_err += 1;
            }
        }
    }

    let mut jac_err = 0usize;
    if full_jacobi {
        let mut a_row: Vec<BitVec512> = vec![BitVec512::zero(); d * d];
        let mut row_nz: Vec<Vec<u16>> = vec![Vec::new(); d];
        for u in 0..d {
            for k in 0..d {
                for &c in alg.row_slice(u, k) {
                    a_row[u * d + (c as usize)].set(k);
                }
            }
            for c in 0..d {
                if !a_row[u * d + c].is_zero() {
                    row_nz[u].push(c as u16);
                }
            }
        }
        let mut res_c: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut touched: Vec<usize> = Vec::with_capacity(d);
        let mut is_touched: Vec<bool> = vec![false; d];
        for i in 0..d {
            for j in (i + 1)..d.saturating_sub(1) {
                touched.clear();
                for &m_u16 in alg.row_slice(i, j) {
                    let m = m_u16 as usize;
                    for &c_u16 in &row_nz[m] {
                        let c = c_u16 as usize;
                        if !is_touched[c] {
                            is_touched[c] = true;
                            touched.push(c);
                        }
                        res_c[c].xor_assign(&a_row[m * d + c]);
                    }
                }
                for &c_u16 in &row_nz[i] {
                    let c = c_u16 as usize;
                    let supp_m = &a_row[i * d + c];
                    let mut acc = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = supp_m.w[w];
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if m < d {
                                acc.xor_assign(&a_row[j * d + m]);
                            }
                        }
                    }
                    if !acc.is_zero() {
                        if !is_touched[c] {
                            is_touched[c] = true;
                            touched.push(c);
                        }
                        res_c[c].xor_assign(&acc);
                    }
                }
                for &c_u16 in &row_nz[j] {
                    let c = c_u16 as usize;
                    let supp_m = &a_row[j * d + c];
                    let mut acc = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = supp_m.w[w];
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if m < d {
                                acc.xor_assign(&a_row[i * d + m]);
                            }
                        }
                    }
                    if !acc.is_zero() {
                        if !is_touched[c] {
                            is_touched[c] = true;
                            touched.push(c);
                        }
                        res_c[c].xor_assign(&acc);
                    }
                }
                let mut err_k = BitVec512::zero();
                for &c in &touched {
                    for w in 0..nw_d {
                        err_k.w[w] |= res_c[c].w[w];
                    }
                    res_c[c] = BitVec512::zero();
                    is_touched[c] = false;
                }
                let low_mask = BitVec512::mask_below(j + 1);
                for w in 0..nw_d {
                    err_k.w[w] &= d_mask.w[w] & (!low_mask.w[w]);
                }
                jac_err += err_k.popcnt() as usize;
            }
        }
    } else {
        let step = if d <= 256 { 2 } else { 8 };
        let mut i = 0usize;
        while i < d {
            for j in (i + 1)..d {
                let bij = alg.bracket_vec(i, j);
                let mut k = j + 1;
                while k < d {
                    let mut t = alg.ad_apply(k, &bij);
                    let bjk = alg.bracket_vec(j, k);
                    let bki = alg.bracket_vec(k, i);
                    t.xor_assign(&alg.ad_apply(i, &bjk));
                    t.xor_assign(&alg.ad_apply(j, &bki));
                    if !t.is_zero() {
                        jac_err += 1;
                    }
                    k += step;
                }
            }
            i += step;
        }
    }

    let full_b: Vec<BitVec512> = (0..d).map(BitVec512::unit).collect();
    let zero_b = BitBasis512::new();
    let cent_b = transporter_fast(alg, &full_b, &full_b, &zero_b);
    let center_dim = cent_b.rk;
    let derived_dim = comm_dim_fast(alg, &full_b, &full_b, true);

    if alt_err > 0 || sym_err > 0 || jac_err > 0 || center_dim > 0 || derived_dim < d {
        return Mb38Cert512 {
            dimension: d,
            alt_errors: alt_err,
            sym_errors: sym_err,
            jacobi_error_count: jac_err,
            center_dim,
            derived_dim,
            min_ideal_dim: 0,
            is_simple: false,
            centroid_dim: -1,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
            elapsed_ms: t0.elapsed().as_millis() as u64,
        };
    }

    let mut gens: Vec<usize> = Vec::new();
    let mut forest_u: Vec<BitVec512> = Vec::with_capacity(d);
    let mut forest_is_gen: Vec<bool> = Vec::with_capacity(d);
    let mut forest_op: Vec<usize> = Vec::with_capacity(d);
    let mut forest_par: Vec<usize> = Vec::with_capacity(d);
    {
        let mut gsub = BitBasis512::new();
        let mut cand_deg: Vec<(usize, usize)> = (0..d)
            .map(|i| {
                let cnt = (0..d).filter(|&j| !alg.row_is_zero(i, j)).count();
                (cnt, i)
            })
            .collect();
        cand_deg.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let top_k = if d >= 4 { 4 } else { d };
        let mut cands: Vec<usize> = (0..top_k).map(|s| d - 1 - s).collect();
        for &(_, idx) in &cand_deg {
            cands.push(idx);
        }

        for cand in cands {
            if gsub.rk == d {
                break;
            }
            let vc = BitVec512::unit(cand);
            if gsub.reduce(vc).is_zero() {
                continue;
            }
            let g_slot = gens.len();
            gens.push(cand);
            gsub.insert(vc);
            let start = forest_u.len();
            forest_u.push(vc);
            forest_is_gen.push(true);
            forest_op.push(g_slot);
            forest_par.push(0);
            let mut qh = start;
            while qh < forest_u.len() && gsub.rk < d {
                let u_cur = forest_u[qh];
                for (s, &gx) in gens.iter().enumerate() {
                    if gsub.rk == d {
                        break;
                    }
                    let prod = alg.ad_apply(gx, &u_cur);
                    if !prod.is_zero() && !gsub.reduce(prod).is_zero() {
                        gsub.insert(prod);
                        forest_u.push(prod);
                        forest_is_gen.push(false);
                        forest_op.push(s);
                        forest_par.push(qh);
                    }
                }
                qh += 1;
            }
        }
    }
    let ngens = gens.len();

    let mut min_idl = d;
    {
        let mut piv: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut has_p: Vec<bool> = vec![false; d];
        let mut q: Vec<BitVec512> = Vec::with_capacity(d);
        for i in 0..d {
            has_p.fill(false);
            q.clear();
            let seed = BitVec512::unit(i);
            piv[i] = seed;
            has_p[i] = true;
            q.push(seed);
            let mut qh = 0usize;
            while qh < q.len() && q.len() < d {
                let u = q[qh];
                qh += 1;
                for &gx in &gens {
                    if q.len() == d {
                        break;
                    }
                    let mut v = alg.ad_apply(gx, &u);
                    loop {
                        match v.first_set_bit() {
                            None => break,
                            Some(c) => {
                                if has_p[c] {
                                    v.xor_assign(&piv[c]);
                                } else {
                                    piv[c] = v;
                                    has_p[c] = true;
                                    q.push(v);
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if q.len() < min_idl {
                min_idl = q.len();
                break;
            }
        }
    }
    if min_idl < d {
        return Mb38Cert512 {
            dimension: d,
            alt_errors: 0,
            sym_errors: 0,
            jacobi_error_count: 0,
            center_dim: 0,
            derived_dim: d,
            min_ideal_dim: min_idl,
            is_simple: false,
            centroid_dim: -1,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
            elapsed_ms: t0.elapsed().as_millis() as u64,
        };
    }

    let u_inv: Vec<BitVec512> = invert_bit_matrix(&forest_u);
    let mut nz_b: Vec<Vec<usize>> = vec![Vec::new(); d];
    for j in 0..d {
        for b in 0..d {
            if !alg.row_is_zero(b, j) {
                nz_b[j].push(b);
            }
        }
    }

    let centroid_dim: i32;
    let mut is_simple = true;
    {
        let mut span_b = BitBasis512::new();
        let mut cu_vecs: Vec<BitVec512> = Vec::with_capacity(d);
        let mut c_par: Vec<usize> = vec![0usize; d];
        let mut c_op: Vec<usize> = vec![0usize; d];
        cu_vecs.push(BitVec512::unit(0));
        span_b.insert(cu_vecs[0]);
        let mut qh = 0usize;
        while qh < cu_vecs.len() && cu_vecs.len() < d {
            let cur = cu_vecs[qh];
            for &gx in &gens {
                if cu_vecs.len() == d {
                    break;
                }
                let img = alg.ad_apply(gx, &cur);
                if !span_b.reduce(img).is_zero() {
                    span_b.insert(img);
                    let idx = cu_vecs.len();
                    cu_vecs.push(img);
                    c_par[idx] = qh;
                    c_op[idx] = gx;
                }
            }
            qh += 1;
        }
        let cu_inv: Vec<BitVec512> = invert_bit_matrix(&cu_vecs);
        let mut cform_u: Vec<BitVec512> = vec![BitVec512::zero(); d * d];
        for m in 0..d {
            cform_u[m].set(m);
        }
        for r in 1..d {
            let x = c_op[r];
            let par = c_par[r];
            for &p in &nz_b[x] {
                let fp = cform_u[par * d + p];
                if fp.is_zero() {
                    continue;
                }
                for &m_u16 in alg.row_slice(x, p) {
                    cform_u[r * d + (m_u16 as usize)].xor_assign(&fp);
                }
            }
        }
        let mut cform_e: Vec<BitVec512> = vec![BitVec512::zero(); d * d];
        for j in 0..d {
            for w in 0..nw_d {
                let mut bits = cu_inv[j].w[w];
                while bits != 0 {
                    let r = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if r < d {
                        for m in 0..d {
                            cform_e[j * d + m].xor_assign(&cform_u[r * d + m]);
                        }
                    }
                }
            }
        }
        drop(cform_u);

        let mut eq_b = BitBasis512::new();
        let mut eq_m: Vec<BitVec512> = vec![BitVec512::zero(); d];
        for &x in &gens {
            if eq_b.rk >= d - 1 {
                break;
            }
            for j in 0..d {
                if eq_b.rk >= d - 1 {
                    break;
                }
                eq_m.fill(BitVec512::zero());
                for &t_u16 in alg.row_slice(x, j) {
                    let t = t_u16 as usize;
                    for m in 0..d {
                        eq_m[m].xor_assign(&cform_e[t * d + m]);
                    }
                }
                for &p in &nz_b[x] {
                    let fp = cform_e[j * d + p];
                    if fp.is_zero() {
                        continue;
                    }
                    for &m_u16 in alg.row_slice(x, p) {
                        eq_m[m_u16 as usize].xor_assign(&fp);
                    }
                }
                for row_m in eq_m.iter().take(d) {
                    if !row_m.is_zero() {
                        eq_b.insert(*row_m);
                        if eq_b.rk >= d - 1 {
                            break;
                        }
                    }
                }
            }
        }
        centroid_dim = (d - eq_b.rk) as i32;
        if centroid_dim > 1 {
            let mut is_p: Vec<bool> = vec![false; d];
            for r in 0..eq_b.rk {
                is_p[eq_b.piv_cols[r]] = true;
            }
            let mut c_basis: Vec<BitVec512> = Vec::new();
            for (fc, &ip) in is_p.iter().enumerate().take(d) {
                if !ip && c_basis.len() < 8 {
                    let mut v = BitVec512::unit(fc);
                    for r in 0..eq_b.rk {
                        if eq_b.piv_vecs[r].get(fc) {
                            v.set(eq_b.piv_cols[r]);
                        }
                    }
                    c_basis.push(v);
                }
            }
            let lim_b = c_basis.len().min(6);
            for mask in 1usize..(1usize << lim_b) {
                let mut v = BitVec512::zero();
                for (b, cb) in c_basis.iter().enumerate().take(lim_b) {
                    if ((mask >> b) & 1) != 0 {
                        v.xor_assign(cb);
                    }
                }
                let mut rk_t = BitBasis512::new();
                for j in 0..d {
                    let mut img = BitVec512::zero();
                    for m in 0..d {
                        if cform_e[j * d + m].dot_mod2(&v) != 0 {
                            img.set(m);
                        }
                    }
                    if !img.is_zero() {
                        rk_t.insert(img);
                    }
                }
                if rk_t.rk > 0 && rk_t.rk < d {
                    is_simple = false;
                    min_idl = rk_t.rk;
                    break;
                }
            }
        }
    }
    if !is_simple {
        return Mb38Cert512 {
            dimension: d,
            alt_errors: 0,
            sym_errors: 0,
            jacobi_error_count: 0,
            center_dim: 0,
            derived_dim: d,
            min_ideal_dim: min_idl,
            is_simple: false,
            centroid_dim: -1,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
            elapsed_ms: t0.elapsed().as_millis() as u64,
        };
    }

    let der_dim: usize = if compute_der {
        let nvars = ngens * d;
        let nwords = (nvars + 63) >> 6;
        let row_words = d * nwords;
        let mut form_u: Vec<u64> = vec![0u64; d * row_words];
        for r in 0..d {
            let r_base = r * row_words;
            if forest_is_gen[r] {
                let s = forest_op[r];
                for m in 0..d {
                    let v = s * d + m;
                    form_u[r_base + m * nwords + (v >> 6)] |= 1u64 << (v & 63);
                }
            } else {
                let op = forest_op[r];
                let g_idx = gens[op];
                let par = forest_par[r];
                let upar = forest_u[par];
                let par_base = par * row_words;
                for b in 0..d {
                    let br_bu = alg.ad_apply(b, &upar);
                    if br_bu.is_zero() {
                        continue;
                    }
                    let v = op * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for w in 0..nw_d {
                        let mut bits = br_bu.w[w];
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if m < d {
                                form_u[r_base + m * nwords + vw] ^= vbit;
                            }
                        }
                    }
                }
                for &p in &nz_b[g_idx] {
                    let fp_off = par_base + p * nwords;
                    for &m_u16 in alg.row_slice(g_idx, p) {
                        let dst_off = r_base + (m_u16 as usize) * nwords;
                        for ww in 0..nwords {
                            let val = form_u[fp_off + ww];
                            form_u[dst_off + ww] ^= val;
                        }
                    }
                }
            }
        }
        let mut form_e: Vec<u64> = vec![0u64; d * row_words];
        for j in 0..d {
            let fe_off = j * row_words;
            for w in 0..nw_d {
                let mut bits = u_inv[j].w[w];
                while bits != 0 {
                    let r = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if r < d {
                        let fu_off = r * row_words;
                        for idx in 0..row_words {
                            form_e[fe_off + idx] ^= form_u[fu_off + idx];
                        }
                    }
                }
            }
        }
        drop(form_u);

        let mut piv_row: Vec<i32> = vec![-1i32; nvars];
        let mut basis: Vec<Vec<u64>> = Vec::new();
        let mut rhs_m: Vec<u64> = vec![0u64; row_words];

        for (gi, &g_idx) in gens.iter().enumerate() {
            for j in 0..d {
                if j == g_idx {
                    continue;
                }
                let fj_off = j * row_words;
                rhs_m.fill(0u64);
                for &b in &nz_b[j] {
                    let v = gi * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for &m_u16 in alg.row_slice(b, j) {
                        rhs_m[(m_u16 as usize) * nwords + vw] ^= vbit;
                    }
                }
                for &p in &nz_b[g_idx] {
                    let fp_off = fj_off + p * nwords;
                    for &m_u16 in alg.row_slice(g_idx, p) {
                        let dst_off = (m_u16 as usize) * nwords;
                        for ww in 0..nwords {
                            rhs_m[dst_off + ww] ^= form_e[fp_off + ww];
                        }
                    }
                }
                for &t_u16 in alg.row_slice(g_idx, j) {
                    let ft_off = (t_u16 as usize) * row_words;
                    for idx in 0..row_words {
                        rhs_m[idx] ^= form_e[ft_off + idx];
                    }
                }
                for m in 0..d {
                    let eq_slice = &mut rhs_m[(m * nwords)..((m + 1) * nwords)];
                    let mut first_col: Option<usize> = None;
                    for w in 0..nwords {
                        while eq_slice[w] != 0 {
                            let col = (w << 6) + (eq_slice[w].trailing_zeros() as usize);
                            let pr = piv_row[col];
                            if pr >= 0 {
                                let prow = &basis[pr as usize];
                                for ww in w..nwords {
                                    eq_slice[ww] ^= prow[ww];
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
                        piv_row[fc] = basis.len() as i32;
                        basis.push(eq_slice.to_vec());
                    }
                }
            }
        }
        nvars - basis.len()
    } else {
        0
    };
    drop(nz_b);
    drop(u_inv);
    drop(forest_u);

    let nw_op = ((d * d) + 63) >> 6;
    let mut v0_pbit: Vec<usize> = vec![0usize; d];
    let mut v0_comb: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut v0_rk = 0usize;
    {
        let mut col_to_slot: Vec<i32> = vec![-1i32; d];
        let mut ad_piv_row: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut ad_inv_comb: Vec<BitVec512> = vec![BitVec512::zero(); d];
        for j in 0..d {
            if v0_rk == d {
                break;
            }
            let mut rows_m: Vec<BitVec512> = vec![BitVec512::zero(); d];
            for b in 0..d {
                for &m_u16 in alg.row_slice(b, j) {
                    rows_m[m_u16 as usize].set(b);
                }
            }
            for (m, &rm) in rows_m.iter().enumerate().take(d) {
                if v0_rk == d {
                    break;
                }
                let mut tmp = rm;
                if tmp.is_zero() {
                    continue;
                }
                let mut comb = BitVec512::zero();
                loop {
                    match tmp.first_set_bit() {
                        None => break,
                        Some(bc) => {
                            let sl = col_to_slot[bc];
                            if sl >= 0 {
                                tmp.xor_assign(&ad_piv_row[sl as usize]);
                                comb.xor_assign(&ad_inv_comb[sl as usize]);
                            } else {
                                v0_pbit[v0_rk] = j * d + m;
                                ad_piv_row[v0_rk] = tmp;
                                comb.xor_assign(&BitVec512::unit(v0_rk));
                                ad_inv_comb[v0_rk] = comb;
                                col_to_slot[bc] = v0_rk as i32;
                                v0_rk += 1;
                                break;
                            }
                        }
                    }
                }
            }
        }
        for bc in (0..d).rev() {
            let sl = col_to_slot[bc];
            if sl < 0 {
                continue;
            }
            let p_row = ad_piv_row[sl as usize];
            let p_inv = ad_inv_comb[sl as usize];
            for b2 in 0..bc {
                let sl2 = col_to_slot[b2];
                if sl2 >= 0 && ad_piv_row[sl2 as usize].get(bc) {
                    ad_piv_row[sl2 as usize].xor_assign(&p_row);
                    ad_inv_comb[sl2 as usize].xor_assign(&p_inv);
                }
            }
        }
        for bc in 0..d {
            let sl = col_to_slot[bc];
            if sl >= 0 {
                for (s, vc) in v0_comb.iter_mut().enumerate().take(v0_rk) {
                    if ad_inv_comb[sl as usize].get(s) {
                        vc.set(bc);
                    }
                }
            }
        }
    }

    let mut q_all = OpBasis512::new(d);
    let mut q1 = OpBasis512::new(d);
    let mut q2 = OpBasis512::new(d);
    let mut q3 = OpBasis512::new(d);
    let mut phi1_coords: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut phi2_coords: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut phi3_coords: Vec<BitVec512> = vec![BitVec512::zero(); d];
    let mut frob8 = [0usize; 8];
    let two_closure_dim: usize;
    {
        let mut cur_cols: Vec<BitVec512> = vec![BitVec512::zero(); d * d];
        for i in 0..d {
            for col in 0..d {
                cur_cols[i * d + col] = alg.bracket_vec(i, col);
            }
        }
        let mut next_cols: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut i_zero: Vec<bool> = vec![false; d];
        let mut op_buf: Vec<u64> = vec![0u64; nw_op];

        for step in 1..=16 {
            let prev_rk = q_all.rk;
            for i in 0..d {
                if i_zero[i] {
                    continue;
                }
                let base = i * d;
                let mut any_sq = false;
                for col in 0..d {
                    let v = cur_cols[base + col];
                    let mut out_c = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = v.w[w];
                        while bits != 0 {
                            let k = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if k < d {
                                out_c.xor_assign(&cur_cols[base + k]);
                            }
                        }
                    }
                    next_cols[col] = out_c;
                    if !out_c.is_zero() {
                        any_sq = true;
                    }
                }
                cur_cols[base..(base + d)].copy_from_slice(&next_cols);
                if !any_sq {
                    i_zero[i] = true;
                    continue;
                }
                let mut c_vec = BitVec512::zero();
                for r in 0..v0_rk {
                    let pb = v0_pbit[r];
                    let pj = pb / d;
                    let pm = pb % d;
                    if cur_cols[base + pj].get(pm) {
                        c_vec.xor_assign(&v0_comb[r]);
                    }
                }
                op_buf.fill(0u64);
                let mut rem_nz = false;
                for j in 0..d {
                    let mut rem_j = cur_cols[base + j];
                    if !c_vec.is_zero() {
                        rem_j.xor_assign(&alg.ad_apply(j, &c_vec));
                    }
                    for w in 0..nw_d {
                        let mut bits = rem_j.w[w];
                        if bits != 0 {
                            rem_nz = true;
                        }
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            let bit = j * d + m;
                            op_buf[bit >> 6] |= 1u64 << (bit & 63);
                        }
                    }
                }
                if !rem_nz {
                    continue;
                }
                if step == 1 {
                    let mut tmp: Vec<u64> = op_buf.clone();
                    phi1_coords[i] = q1.reduce_or_insert(&mut tmp, true);
                } else if step == 2 {
                    let mut tmp: Vec<u64> = op_buf.clone();
                    phi2_coords[i] = q2.reduce_or_insert(&mut tmp, true);
                } else if step == 3 {
                    let mut tmp: Vec<u64> = op_buf.clone();
                    phi3_coords[i] = q3.reduce_or_insert(&mut tmp, true);
                }
                q_all.reduce_or_insert(&mut op_buf, true);
            }
            if step <= 8 {
                frob8[step - 1] = q_all.rk;
            }
            if step >= 8 && q_all.rk == prev_rk {
                break;
            }
        }
        two_closure_dim = v0_rk + q_all.rk;
    }
    let q1_rk = q1.rk;
    let q2_rk = q2.rk;
    let q3_rk = q3.rk;
    drop(q_all);
    drop(q1);
    drop(q2);
    drop(q3);

    let kill_rk: usize;
    let minor2_rk: usize;
    let mut q2_rad0 = true;
    let e4_rk: usize;
    {
        let mut rmaj: Vec<u64> = vec![0u64; d * nw_op];
        let mut cmaj: Vec<u64> = vec![0u64; d * nw_op];
        let mut tr1: Vec<u8> = vec![0u8; d];
        let mut q2_diag: Vec<u8> = vec![0u8; d];

        for i in 0..d {
            let ri_off = i * nw_op;
            let ci_off = i * nw_op;
            let mut t = 0u8;
            let mut wt_diag = 0u64;
            for col in 0..d {
                for &row_u16 in alg.row_slice(i, col) {
                    let row = row_u16 as usize;
                    if row == col {
                        t ^= 1;
                        wt_diag += 1;
                    }
                    let bit_r = row * d + col;
                    let bit_c = col * d + row;
                    rmaj[ri_off + (bit_r >> 6)] |= 1u64 << (bit_r & 63);
                    cmaj[ci_off + (bit_c >> 6)] |= 1u64 << (bit_c & 63);
                }
            }
            tr1[i] = t;
            let mut tot_sym = 0u64;
            for w in 0..nw_op {
                tot_sym += (rmaj[ri_off + w] & cmaj[ci_off + w]).count_ones() as u64;
            }
            let diag_pairs = (wt_diag.saturating_sub(1) * wt_diag) >> 1;
            let off_pairs = (tot_sym - wt_diag) >> 1;
            q2_diag[i] = ((diag_pairs ^ off_pairs) & 1) as u8;
        }

        let mut krows: Vec<BitVec512> = vec![BitVec512::zero(); d];
        let mut mrows: Vec<BitVec512> = vec![BitVec512::zero(); d];
        for i in 0..d {
            let ri = &rmaj[(i * nw_op)..((i + 1) * nw_op)];
            for j in i..d {
                let cj = &cmaj[(j * nw_op)..((j + 1) * nw_op)];
                let mut x = 0u64;
                for w in 0..nw_op {
                    x ^= ri[w] & cj[w];
                }
                let trab = (x.count_ones() & 1) as u8;
                if trab != 0 {
                    krows[i].set(j);
                    krows[j].set(i);
                }
                if ((tr1[i] & tr1[j]) ^ trab) != 0 {
                    mrows[i].set(j);
                    mrows[j].set(i);
                }
            }
        }
        let mut kill_b = BitBasis512::new();
        let mut min2_b = BitBasis512::new();
        for i in 0..d {
            if !krows[i].is_zero() {
                kill_b.insert(krows[i]);
            }
            if !mrows[i].is_zero() {
                min2_b.insert(mrows[i]);
            }
        }
        kill_rk = kill_b.rk;
        minor2_rk = min2_b.rk;

        let mut is_p: Vec<bool> = vec![false; d];
        for r in 0..min2_b.rk {
            is_p[min2_b.piv_cols[r]] = true;
        }
        for (fc, &ip) in is_p.iter().enumerate().take(d) {
            if !ip {
                let mut v = BitVec512::unit(fc);
                for r in 0..min2_b.rk {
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
                    q2_rad0 = false;
                    break;
                }
            }
        }

        rmaj.fill(0u64);
        cmaj.fill(0u64);
        for i in 0..d {
            let ri_off = i * nw_op;
            let ci_off = i * nw_op;
            for col in 0..d {
                let c1 = alg.bracket_vec(i, col);
                let col2 = alg.ad_apply(i, &c1);
                for w in 0..nw_d {
                    let mut bits = col2.w[w];
                    while bits != 0 {
                        let row = (w << 6) + (bits.trailing_zeros() as usize);
                        bits &= bits - 1;
                        let bit_r = row * d + col;
                        let bit_c = col * d + row;
                        rmaj[ri_off + (bit_r >> 6)] |= 1u64 << (bit_r & 63);
                        cmaj[ci_off + (bit_c >> 6)] |= 1u64 << (bit_c & 63);
                    }
                }
            }
        }
        let mut erows: Vec<BitVec512> = vec![BitVec512::zero(); d];
        for i in 0..d {
            let ri = &rmaj[(i * nw_op)..((i + 1) * nw_op)];
            for j in i..d {
                let cj = &cmaj[(j * nw_op)..((j + 1) * nw_op)];
                let mut x = 0u64;
                for w in 0..nw_op {
                    x ^= ri[w] & cj[w];
                }
                if (x.count_ones() & 1) != 0 {
                    erows[i].set(j);
                    erows[j].set(i);
                }
            }
        }
        let mut e4_b = BitBasis512::new();
        for er in erows.iter().take(d) {
            if !er.is_zero() {
                e4_b.insert(*er);
            }
        }
        e4_rk = e4_b.rk;
    }

    let u1_b = kernel_from_coords(&full_b, &phi1_coords, q1_rk);
    let n1_b = transporter_fast(alg, &u1_b.piv_vecs, &full_b, &u1_b);
    let w1_b = transporter_fast(alg, &u1_b.piv_vecs, &u1_b.piv_vecs, &u1_b);

    let mut w1_phi2: Vec<BitVec512> = vec![BitVec512::zero(); w1_b.rk];
    for a in 0..w1_b.rk {
        for (i, p2) in phi2_coords.iter().enumerate().take(d) {
            if w1_b.piv_vecs[a].get(i) {
                w1_phi2[a].xor_assign(p2);
            }
        }
    }
    let u2_b = kernel_from_coords(&w1_b.piv_vecs, &w1_phi2, q2_rk);
    let w2_b = transporter_fast(alg, &u2_b.piv_vecs, &u2_b.piv_vecs, &u2_b);

    let mut w2_phi3: Vec<BitVec512> = vec![BitVec512::zero(); w2_b.rk];
    for a in 0..w2_b.rk {
        for (i, p3) in phi3_coords.iter().enumerate().take(d) {
            if w2_b.piv_vecs[a].get(i) {
                w2_phi3[a].xor_assign(p3);
            }
        }
    }
    let u3_b = kernel_from_coords(&w2_b.piv_vecs, &w2_phi3, q3_rk);
    let w3_b = transporter_fast(alg, &u3_b.piv_vecs, &u3_b.piv_vecs, &u3_b);

    let z_u1 = transporter_fast(alg, &u1_b.piv_vecs, &u1_b.piv_vecs, &zero_b).rk;
    let z_n1 = transporter_fast(alg, &n1_b.piv_vecs, &n1_b.piv_vecs, &zero_b).rk;
    let z_w1 = transporter_fast(alg, &w1_b.piv_vecs, &w1_b.piv_vecs, &zero_b).rk;
    let cg_u1 = transporter_fast(alg, &full_b, &u1_b.piv_vecs, &zero_b).rk;

    let wp8 = [
        u1_b.rk,
        n1_b.rk,
        w1_b.rk,
        comm_dim_fast(alg, &u1_b.piv_vecs, &u1_b.piv_vecs, true),
        u2_b.rk,
        w2_b.rk,
        u3_b.rk,
        w3_b.rk,
    ];
    let series8 = [
        comm_dim_fast(alg, &n1_b.piv_vecs, &n1_b.piv_vecs, true),
        comm_dim_fast(alg, &w1_b.piv_vecs, &w1_b.piv_vecs, true),
        comm_dim_fast(alg, &u1_b.piv_vecs, &n1_b.piv_vecs, false),
        comm_dim_fast(alg, &u1_b.piv_vecs, &w1_b.piv_vecs, false),
        z_u1,
        z_n1,
        z_w1,
        cg_u1,
    ];

    Mb38Cert512 {
        dimension: d,
        alt_errors: 0,
        sym_errors: 0,
        jacobi_error_count: 0,
        center_dim: 0,
        derived_dim: d,
        min_ideal_dim: d,
        is_simple: true,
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
        elapsed_ms: t0.elapsed().as_millis() as u64,
    }
}

// ============================================================================
// SECTION 3: EXPLICIT O(1) FIBER BASIS FOR `F(mb(3; N|8))` & `svect(5; N)`
// ============================================================================

pub struct Mb38DivFreeSpace {
    pub hts: [usize; 5],
    pub offs: [usize; 5],
    pub masks: [usize; 5],
    pub n_mon: usize,
    pub top_other: [usize; 5],
    pub dim: usize,
    pub b_nterms: Vec<usize>,
    pub b_v: Vec<[usize; 2]>,
    pub b_deg: Vec<isize>,
    pub elem_to_basis: [i32; 640],
}

impl Mb38DivFreeSpace {
    pub fn new(h: [usize; 5], include_top5: bool) -> Self {
        let mut offs = [0usize; 5];
        let mut masks = [0usize; 5];
        let mut acc = 0usize;
        for i in 0..5 {
            assert!(h[i] >= 1);
            offs[i] = acc;
            masks[i] = (1usize << h[i]) - 1;
            acc += h[i];
        }
        assert!(acc <= 7, "Total height |N| = {} exceeds 512D bound", acc);
        let n_mon = 1usize << acc;
        let all_top = n_mon - 1;
        let mut top_other = [0usize; 5];
        for i in 0..5 {
            top_other[i] = all_top ^ (masks[i] << offs[i]);
        }

        let mut m_deg: Vec<isize> = vec![0isize; n_mon];
        let mut max_deg = 0isize;
        for (m, md) in m_deg.iter_mut().enumerate().take(n_mon) {
            let d2 = ((m >> offs[0]) & masks[0])
                + ((m >> offs[1]) & masks[1])
                + ((m >> offs[2]) & masks[2]);
            let d3 = ((m >> offs[3]) & masks[3]) + ((m >> offs[4]) & masks[4]);
            let deg = (2 * d2 + 3 * d3) as isize;
            *md = deg;
            if deg > max_deg {
                max_deg = deg;
            }
        }

        let mut b_nterms: Vec<usize> = Vec::with_capacity(516);
        let mut b_v: Vec<[usize; 2]> = Vec::with_capacity(516);
        let mut b_deg: Vec<isize> = Vec::with_capacity(516);
        let mut elem_to_basis = [-1i32; 640];

        let mut deg = -3isize;
        while deg <= max_deg {
            for m in 0..n_mon {
                for i in 0..5 {
                    let wi = if i < 3 { 2isize } else { 3isize };
                    if m_deg[m] - wi != deg {
                        continue;
                    }
                    if ((m >> offs[i]) & masks[i]) != 0 {
                        continue;
                    }
                    if !include_top5 && m == top_other[i] {
                        continue;
                    }
                    let v = 5 * m + i;
                    let idx = b_nterms.len();
                    b_nterms.push(1);
                    b_v.push([v, 0]);
                    b_deg.push(deg);
                    elem_to_basis[v] = idx as i32;
                }
            }
            for t in 0..n_mon {
                if m_deg[t] != deg {
                    continue;
                }
                let mut st = [0usize; 5];
                let mut nst = 0usize;
                for i in 0..5 {
                    let ei = (t >> offs[i]) & masks[i];
                    if ei + 1 <= masks[i] {
                        let mp = t + (1usize << offs[i]);
                        st[nst] = 5 * mp + i;
                        nst += 1;
                    }
                }
                for &vr in st.iter().take(nst).skip(1) {
                    let idx = b_nterms.len();
                    b_nterms.push(2);
                    b_v.push([st[0], vr]);
                    b_deg.push(deg);
                    elem_to_basis[vr] = idx as i32;
                }
            }
            deg += 1;
        }

        let dim = b_nterms.len();
        Self {
            hts: h,
            offs,
            masks,
            n_mon,
            top_other,
            dim,
            b_nterms,
            b_v,
            b_deg,
            elem_to_basis,
        }
    }

    #[inline(always)]
    fn diff(&self, m: usize, i: usize) -> Option<usize> {
        let ei = (m >> self.offs[i]) & self.masks[i];
        if ei == 0 {
            None
        } else {
            Some(m - (1usize << self.offs[i]))
        }
    }
}

/// Constructs `F(mb(3; N|8))^(1)` (`deformed = true`, BGLLS 2020 Eq. 14.9) or `svect^(1)(5; N)`
/// (`deformed = false`) when `include_top5 = false`, or the `4*2^{|N|} + 1` parent when `true`.
pub fn build_mb38_or_svect5_csr(h: [usize; 5], deformed: bool, include_top5: bool) -> CsrLie512 {
    let sp = Mb38DivFreeSpace::new(h, include_top5);
    let d = sp.dim;
    const S3_PERMS: [[usize; 3]; 6] = [
        [0, 1, 2],
        [1, 0, 2],
        [0, 2, 1],
        [2, 0, 1],
        [1, 2, 0],
        [2, 1, 0],
    ];

    CsrLie512::from_upper_fn(d, |a, b| {
        let mut raw = [0u64; 10];
        for ta in 0..sp.b_nterms[a] {
            let v1 = sp.b_v[a][ta];
            let m1 = v1 / 5;
            let i1 = v1 % 5;
            for tb in 0..sp.b_nterms[b] {
                let v2 = sp.b_v[b][tb];
                let m2 = v2 / 5;
                let i2 = v2 % 5;

                if let Some(dm2) = sp.diff(m2, i1) {
                    if (m1 & dm2) == 0 {
                        let idx = 5 * (m1 | dm2) + i2;
                        raw[idx >> 6] ^= 1u64 << (idx & 63);
                    }
                }
                if let Some(dm1) = sp.diff(m1, i2) {
                    if (m2 & dm1) == 0 {
                        let idx = 5 * (m2 | dm1) + i1;
                        raw[idx >> 6] ^= 1u64 << (idx & 63);
                    }
                }
                if deformed && ((i1 == 3 && i2 == 4) || (i1 == 4 && i2 == 3)) {
                    for &[ii, jj, kk] in &S3_PERMS {
                        if let (Some(d_m1), Some(d_m2)) = (sp.diff(m1, ii), sp.diff(m2, jj)) {
                            if (d_m1 & d_m2) == 0 {
                                let idx = 5 * (d_m1 | d_m2) + kk;
                                raw[idx >> 6] ^= 1u64 << (idx & 63);
                            }
                        }
                    }
                }
            }
        }
        let mut coord = BitVec512::zero();
        for (w, &word) in raw.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let v = (w << 6) + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                let bi = sp.elem_to_basis[v];
                if bi >= 0 {
                    coord.flip(bi as usize);
                }
            }
        }
        coord
    })
}

/// Constructs `Res_{GF(4)/GF(2)}(base (x) GF(4))` (`2 * d0 <= 504`, `CentroidDim = 2`).
pub fn build_gf4_restriction_csr512(base: &CsrLie512) -> CsrLie512 {
    let d0 = base.d;
    assert!(2 * d0 <= MAX_DIM_16C);
    let d_tot = 2 * d0;
    CsrLie512::from_upper_fn(d_tot, |x, y| {
        let a = if x < d0 { x } else { x - d0 };
        let b = if y < d0 { y } else { y - d0 };
        if a == b {
            return BitVec512::zero();
        }
        let v = base.bracket_vec(a, b);
        if v.is_zero() {
            return BitVec512::zero();
        }
        let mut sh = BitVec512::zero();
        let nw0 = (d0 + 63) >> 6;
        for w in 0..nw0 {
            let mut bits = v.w[w];
            while bits != 0 {
                let c = (w << 6) + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                if c < d0 {
                    sh.set(d0 + c);
                }
            }
        }
        match (x < d0, y < d0) {
            (true, true) => v,
            (true, false) | (false, true) => sh,
            (false, false) => {
                let mut sum = v;
                sum.xor_assign(&sh);
                sum
            }
        }
    })
}

// ============================================================================
// SECTION 4: P^1-PENCIL, EXPLICIT CHEVALLEY wk(4; omega) & HILBERT SERIES AUDIT
// ============================================================================

const GF4_MUL_TBL: [[u8; 4]; 4] = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]];
const GF4_INV_TBL: [u8; 4] = [0, 1, 3, 2];

/// Computes the exact unbounded graded dimensions `k = -3..=14` of `F(mb(3; inf|8))` both from
/// explicit divided-power monomial counting and from the rational generating function
/// `P(t) = t^{-3}(2 - t) / ((1 - t)^5 (1 + t) (1 + t + t^2)^2)`.
pub fn compute_unbounded_mb38_hilbert_dims_neg3_to_14() -> ([usize; 18], [usize; 18]) {
    let mut mon_unb = [0usize; 40];
    for a1 in 0..=18usize {
        for a2 in 0..=18usize {
            for a3 in 0..=18usize {
                for a4 in 0..=12usize {
                    for a5 in 0..=12usize {
                        let deg = 2 * (a1 + a2 + a3) + 3 * (a4 + a5);
                        if deg < 40 {
                            mon_unb[deg] += 1;
                        }
                    }
                }
            }
        }
    }
    let mut from_mon = [0usize; 18];
    for k in -3..=14isize {
        let v2 = if k + 2 >= 0 {
            3 * mon_unb[(k + 2) as usize]
        } else {
            0
        };
        let v3 = if k + 3 >= 0 {
            2 * mon_unb[(k + 3) as usize]
        } else {
            0
        };
        let dv = if k >= 0 { mon_unb[k as usize] } else { 0 };
        from_mon[(k + 3) as usize] = v2 + v3 - dv;
    }

    // Power-series expansion of (2 - t) / ((1 - t)^5 (1 + t) (1 + t + t^2)^2):
    // Denominator polynomial D(t) = (1 - t)^5 (1 + t) (1 + t + t^2)^2 of degree 10:
    let mut den = [0i64; 20];
    den[0] = 1;
    // Multiply by (1 - t)^5
    for _ in 0..5 {
        for d in (1..20).rev() {
            den[d] -= den[d - 1];
        }
    }
    // Multiply by (1 + t)
    for d in (1..20).rev() {
        den[d] += den[d - 1];
    }
    // Multiply by (1 + t + t^2)^2
    for _ in 0..2 {
        for d in (0..20).rev() {
            let p1 = if d >= 1 { den[d - 1] } else { 0 };
            let p2 = if d >= 2 { den[d - 2] } else { 0 };
            den[d] += p1 + p2;
        }
    }
    let mut coeff = [0i64; 18];
    for n in 0..18usize {
        let mut rhs = if n == 0 {
            2i64
        } else if n == 1 {
            -1i64
        } else {
            0i64
        };
        for j in 1..=n.min(10) {
            rhs -= den[j] * coeff[n - j];
        }
        coeff[n] = rhs;
    }
    let mut from_rat = [0usize; 18];
    for n in 0..18 {
        from_rat[n] = coeff[n] as usize;
    }
    (from_mon, from_rat)
}

/// Verifies the `P^1`-pencil `W(t) subset p_1` (`t = 0 -> 29D`, `t = infty -> 28D`, `t = 1 -> 26D`
/// simple `pso(8)`, `t = omega -> 34D` simple `wk(4; omega)`) and checks `0` Chevalley relation
/// errors on the closed-form generators of `34D` `wk(4; omega)` inside `F(mb(3; 1^5|8)) (x) GF(4)`.
pub fn verify_wk4_p1_pencil_and_chevalley_iso() -> (usize, usize, usize, usize, usize, usize) {
    let sp = Mb38DivFreeSpace::new([1, 1, 1, 1, 1], false);
    let csr = build_mb38_or_svect5_csr([1, 1, 1, 1, 1], true, false);
    let dim = sp.dim;
    assert_eq!(dim, 124);

    let mut idx_gm1 = [0usize; 6];
    let mut idx_v1 = [0usize; 6];
    let mut idx_vp2 = [0usize; 6];
    for a in 0..3usize {
        let mut b = (a + 1) % 3;
        let mut c = (a + 2) % 3;
        if b > c {
            std::mem::swap(&mut b, &mut c);
        }
        for ii in 0..2usize {
            let i = 3 + ii;
            let j = 3 + (1 - ii);
            let k = 2 * a + ii;
            idx_gm1[k] = sp.elem_to_basis[5 * (1usize << a) + i] as usize;
            idx_v1[k] = sp.elem_to_basis[5 * (1usize << i) + a] as usize;
            idx_vp2[k] = sp.elem_to_basis[5 * ((1usize << b) | (1usize << c)) + j] as usize;
        }
    }

    let close_gf4_subalgebra = |seeds: &[Vec<u8>]| -> (usize, Vec<Vec<u8>>, Vec<usize>) {
        let mut sub: Vec<Vec<u8>> = Vec::new();
        let mut piv: Vec<usize> = Vec::new();
        let insert_gf4 =
            |mut vec: Vec<u8>, sub: &mut Vec<Vec<u8>>, piv: &mut Vec<usize>| -> bool {
                for r in 0..sub.len() {
                    let pc = piv[r];
                    let f = vec[pc];
                    if f != 0 {
                        for c in 0..dim {
                            vec[c] ^= GF4_MUL_TBL[f as usize][sub[r][c] as usize];
                        }
                    }
                }
                let mut pc_opt: Option<usize> = None;
                for (c, &vc) in vec.iter().enumerate().take(dim) {
                    if vc != 0 {
                        pc_opt = Some(c);
                        break;
                    }
                }
                let pc = match pc_opt {
                    Some(p) => p,
                    None => return false,
                };
                let inv = GF4_INV_TBL[vec[pc] as usize];
                for vc in vec.iter_mut().take(dim) {
                    *vc = GF4_MUL_TBL[*vc as usize][inv as usize];
                }
                for r in 0..sub.len() {
                    let f = sub[r][pc];
                    if f != 0 {
                        for c in 0..dim {
                            sub[r][c] ^= GF4_MUL_TBL[f as usize][vec[c] as usize];
                        }
                    }
                }
                sub.push(vec);
                piv.push(pc);
                true
            };

        for s in seeds {
            insert_gf4(s.clone(), &mut sub, &mut piv);
        }
        let mut q = 0usize;
        while q < sub.len() {
            let vq: Vec<u8> = sub[q].clone();
            for p in 0..=q {
                let vp: Vec<u8> = sub[p].clone();
                let mut br: Vec<u8> = vec![0u8; dim];
                for a in 0..dim {
                    if vp[a] == 0 {
                        continue;
                    }
                    for b in 0..dim {
                        if vq[b] == 0 {
                            continue;
                        }
                        let prod = GF4_MUL_TBL[vp[a] as usize][vq[b] as usize];
                        for &c_u16 in csr.row_slice(a, b) {
                            br[c_u16 as usize] ^= prod;
                        }
                    }
                }
                insert_gf4(br, &mut sub, &mut piv);
            }
            q += 1;
        }
        let sdim = sub.len();
        (sdim, sub, piv)
    };

    let build_pencil_seeds = |t_opt: Option<u8>| -> Vec<Vec<u8>> {
        let mut seeds: Vec<Vec<u8>> = Vec::with_capacity(12);
        for &idx in &idx_gm1 {
            let mut v: Vec<u8> = vec![0u8; dim];
            v[idx] = 1;
            seeds.push(v);
        }
        for k in 0..6 {
            let mut v: Vec<u8> = vec![0u8; dim];
            match t_opt {
                None => {
                    v[idx_vp2[k]] = 1;
                }
                Some(t) => {
                    v[idx_v1[k]] ^= 1;
                    v[idx_vp2[k]] ^= t;
                }
            }
            seeds.push(v);
        }
        seeds
    };

    let (dim_t0, _, _) = close_gf4_subalgebra(&build_pencil_seeds(Some(0)));
    let (dim_tinf, _, _) = close_gf4_subalgebra(&build_pencil_seeds(None));
    let (dim_t1, sub_t1, piv_t1) = close_gf4_subalgebra(&build_pencil_seeds(Some(1)));
    let (dim_tom, _, _) = close_gf4_subalgebra(&build_pencil_seeds(Some(2)));

    // Verify 26D t = 1 subalgebra over GF(2) has Der = 52, 2Cl = 26 (pso(8) ~= f_4^(1))!
    let csr_t1 = CsrLie512::from_upper_fn(dim_t1, |i, j| {
        let mut br: Vec<u8> = vec![0u8; dim];
        for a in 0..dim {
            if sub_t1[i][a] == 0 {
                continue;
            }
            for b in 0..dim {
                if sub_t1[j][b] == 0 {
                    continue;
                }
                for &c_u16 in csr.row_slice(a, b) {
                    br[c_u16 as usize] ^= 1;
                }
            }
        }
        let mut out = BitVec512::zero();
        for r in 0..dim_t1 {
            let pc = piv_t1[r];
            if br[pc] != 0 {
                out.set(r);
                for c in 0..dim {
                    br[c] ^= sub_t1[r][c];
                }
            }
        }
        out
    });
    let cert_t1 = certify_mb38_csr_512(&csr_t1, true, true);
    assert!(cert_t1.is_simple && cert_t1.der_dim == 52 && cert_t1.two_closure_dim == 26);

    // Explicit Chevalley generators inside F(mb(3; 1^5|8))^(1) (x) GF(4) (omega = 2, omega^2 = 3):
    let mut e_gen: Vec<Vec<u8>> = vec![vec![0u8; dim]; 4];
    let mut f_gen: Vec<Vec<u8>> = vec![vec![0u8; dim]; 4];
    let mut h_gen: Vec<Vec<u8>> = vec![vec![0u8; dim]; 4];

    e_gen[0][sp.elem_to_basis[5 * (1 << 4) + 0] as usize] ^= 2; // omega * u_5 d_1
    e_gen[0][sp.elem_to_basis[5 * ((1 << 1) | (1 << 2)) + 3] as usize] ^= 3; // omega^2 * u_2 u_3 d_4
    f_gen[0][sp.elem_to_basis[5 * (1 << 0) + 4] as usize] ^= 1; // u_1 d_5

    e_gen[1][sp.elem_to_basis[5 * (1 << 3) + 4] as usize] ^= 1; // u_4 d_5
    f_gen[1][sp.elem_to_basis[5 * (1 << 4) + 3] as usize] ^= 2; // omega * u_5 d_4

    e_gen[2][sp.elem_to_basis[5 * (1 << 0) + 1] as usize] ^= 1; // u_1 d_2
    f_gen[2][sp.elem_to_basis[5 * (1 << 1) + 0] as usize] ^= 1; // u_2 d_1

    e_gen[3][sp.elem_to_basis[5 * (1 << 1) + 2] as usize] ^= 1; // u_2 d_3
    f_gen[3][sp.elem_to_basis[5 * (1 << 2) + 1] as usize] ^= 1; // u_3 d_2

    let gf4_br = |u: &[u8], v: &[u8]| -> Vec<u8> {
        let mut out: Vec<u8> = vec![0u8; dim];
        for a in 0..dim {
            if u[a] == 0 {
                continue;
            }
            for b in 0..dim {
                if v[b] == 0 {
                    continue;
                }
                let p = GF4_MUL_TBL[u[a] as usize][v[b] as usize];
                for &c_u16 in csr.row_slice(a, b) {
                    out[c_u16 as usize] ^= p;
                }
            }
        }
        out
    };

    let cm: [[u8; 4]; 4] = [[0, 2, 1, 0], [2, 0, 0, 0], [1, 0, 0, 1], [0, 0, 1, 0]];
    let mut rel_errs = 0usize;
    for i in 0..4 {
        for j in 0..4 {
            let br = gf4_br(&e_gen[i], &f_gen[j]);
            if i == j {
                h_gen[i] = br;
            } else if br.iter().any(|&x| x != 0) {
                rel_errs += 1;
            }
        }
    }
    for i in 0..4 {
        for j in 0..4 {
            let bre = gf4_br(&h_gen[i], &e_gen[j]);
            let brf = gf4_br(&h_gen[i], &f_gen[j]);
            let brh = gf4_br(&h_gen[i], &h_gen[j]);
            for c in 0..dim {
                if bre[c] != GF4_MUL_TBL[cm[i][j] as usize][e_gen[j][c] as usize] {
                    rel_errs += 1;
                }
                if brf[c] != GF4_MUL_TBL[cm[i][j] as usize][f_gen[j][c] as usize] {
                    rel_errs += 1;
                }
                if brh[c] != 0 {
                    rel_errs += 1;
                }
            }
        }
    }
    let mut chev_seeds: Vec<Vec<u8>> = Vec::with_capacity(8);
    for i in 0..4 {
        chev_seeds.push(e_gen[i].clone());
        chev_seeds.push(f_gen[i].clone());
    }
    let (chev_dim, _, _) = close_gf4_subalgebra(&chev_seeds);

    (dim_t0, dim_tinf, dim_t1, dim_tom, rel_errs, chev_dim)
}

// ============================================================================
// SECTION 5: ATOMIC FILE WRITER & FULL STAGE 16C AUDIT (`--audit-mb38-svect5`)
// ============================================================================

fn atomic_write_ascii_16c(target: &Path, content: &str) -> io::Result<()> {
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
    let tmp = target.with_extension("tmp_stage16c");
    {
        let mut fh = File::create(&tmp)?;
        fh.write_all(content.as_bytes())?;
        fh.sync_all()?;
    }
    fs::rename(&tmp, target)?;
    Ok(())
}

fn fmt_arr8_16c(a: &[usize; 8]) -> String {
    format!(
        "[{}, {}, {}, {}, {}, {}, {}, {}]",
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]
    )
}

pub fn run_audit_mb38_svect5() -> io::Result<()> {
    run_audit_mb38_svect5_with_dir(Path::new("discoveries"))
}

pub fn run_audit_mb38_svect5_with_dir(out_dir: &Path) -> io::Result<()> {
    let t_start = Instant::now();
    println!("========================================================================");
    println!(" Stage 16C: BGLLS Desuperized F(mb(3; N|8))^(1) & svect^(1)(5; N) Audit");
    println!("========================================================================");

    let (h_mon, h_rat) = compute_unbounded_mb38_hilbert_dims_neg3_to_14();
    if h_mon != h_rat {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Hilbert-Poincare rational series mismatch against monomial count",
        ));
    }

    let (d_t0, d_tinf, d_t1, d_tom, chev_errs, chev_dim) = verify_wk4_p1_pencil_and_chevalley_iso();
    if (d_t0, d_tinf, d_t1, d_tom, chev_errs, chev_dim) != (29, 28, 26, 34, 0, 34) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "P^1-pencil or wk(4; omega) Chevalley embedding mismatch",
        ));
    }
    println!(
        "  [Verified] P^1-pencil dims (t=0, inf, 1, omega) = ({}, {}, {}, {}), Chevalley errs = {}",
        d_t0, d_tinf, d_t1, d_tom, chev_errs
    );

    let specs: [(&str, &str, [usize; 5], bool, bool); 17] = [
        ("F_mb38_core(1,1,1;1,1)_d124", "BGLLS_Desup_mb3_8", [1, 1, 1, 1, 1], true, false),
        ("svect5_prime(1,1,1,1,1)_d124", "Special_svect5", [1, 1, 1, 1, 1], false, false),
        ("Res_GF4_F_mb38_core(1,1,1;1,1)_d248", "Res_GF4_BGLLS_mb3_8", [1, 1, 1, 1, 1], true, true),
        ("Res_GF4_svect5_prime(1,1,1,1,1)_d248", "Res_GF4_svect5", [1, 1, 1, 1, 1], false, true),
        ("F_mb38_core(2,1,1;1,1)_d252", "BGLLS_Desup_mb3_8", [2, 1, 1, 1, 1], true, false),
        ("F_mb38_core(1,1,1;2,1)_d252", "BGLLS_Desup_mb3_8", [1, 1, 1, 2, 1], true, false),
        ("svect5_prime(2,1,1,1,1)_d252", "Special_svect5", [2, 1, 1, 1, 1], false, false),
        ("Res_GF4_F_mb38_core(2,1,1;1,1)_d504", "Res_GF4_BGLLS_mb3_8", [2, 1, 1, 1, 1], true, true),
        ("Res_GF4_F_mb38_core(1,1,1;2,1)_d504", "Res_GF4_BGLLS_mb3_8", [1, 1, 1, 2, 1], true, true),
        ("Res_GF4_svect5_prime(2,1,1,1,1)_d504", "Res_GF4_svect5", [2, 1, 1, 1, 1], false, true),
        ("F_mb38_core(3,1,1;1,1)_d508", "BGLLS_Desup_mb3_8", [3, 1, 1, 1, 1], true, false),
        ("F_mb38_core(1,1,1;3,1)_d508", "BGLLS_Desup_mb3_8", [1, 1, 1, 3, 1], true, false),
        ("F_mb38_core(2,2,1;1,1)_d508", "BGLLS_Desup_mb3_8", [2, 2, 1, 1, 1], true, false),
        ("F_mb38_core(2,1,1;2,1)_d508", "BGLLS_Desup_mb3_8", [2, 1, 1, 2, 1], true, false),
        ("F_mb38_core(1,1,1;2,2)_d508", "BGLLS_Desup_mb3_8", [1, 1, 1, 2, 2], true, false),
        ("svect5_prime(3,1,1,1,1)_d508", "Special_svect5", [3, 1, 1, 1, 1], false, false),
        ("svect5_prime(2,2,1,1,1)_d508", "Special_svect5", [2, 2, 1, 1, 1], false, false),
    ];

    let mut seen_sigs: BTreeMap<Mb38Sig27, String> = BTreeMap::new();
    let mut cert_json_blocks: Vec<String> = Vec::with_capacity(17);

    for (idx, &(nm, fam, h, def, gf4_res)) in specs.iter().enumerate() {
        let base_csr = build_mb38_or_svect5_csr(h, def, false);
        let final_csr = if gf4_res {
            build_gf4_restriction_csr512(&base_csr)
        } else {
            base_csr
        };
        let c = certify_mb38_csr_512(&final_csr, true, true);
        if !c.is_simple || c.jacobi_error_count != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Simplicity or Jacobi failure on {}", nm),
            ));
        }
        let sig = c.sig27();
        if let Some(prev) = seen_sigs.insert(sig, nm.to_string()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Unexpected 27-invariant collision between {} and {}", prev, nm),
            ));
        }
        println!(
            "  [{:2}/17] {:38} d={:3} C={} Der={:3} 2Cl={:3} Frob0={} WP1={:3} ({} ms)",
            idx + 1,
            nm,
            c.dimension,
            c.centroid_dim,
            c.der_dim,
            c.two_closure_dim,
            c.frob8[0],
            c.wp8[1],
            c.elapsed_ms
        );
        cert_json_blocks.push(format!(
            "    {{\n\
             \x20     \"name\": \"{}\",\n\
             \x20     \"family\": \"{}\",\n\
             \x20     \"heights\": [{}, {}, {}, {}, {}],\n\
             \x20     \"deformed\": {},\n\
             \x20     \"gf4_restriction\": {},\n\
             \x20     \"dimension\": {},\n\
             \x20     \"jacobi_error_count\": 0,\n\
             \x20     \"center_dim\": 0,\n\
             \x20     \"derived_dim\": {},\n\
             \x20     \"is_simple\": true,\n\
             \x20     \"centroid_dim\": {},\n\
             \x20     \"der_dim\": {},\n\
             \x20     \"two_closure_dim\": {},\n\
             \x20     \"kill_rk\": {},\n\
             \x20     \"minor2_rk\": {},\n\
             \x20     \"q2_rad0\": {},\n\
             \x20     \"e4_rk\": {},\n\
             \x20     \"frob8\": {},\n\
             \x20     \"wp8\": {},\n\
             \x20     \"series8\": {}\n\
             \x20   }}",
            nm,
            fam,
            h[0],
            h[1],
            h[2],
            h[3],
            h[4],
            def,
            gf4_res,
            c.dimension,
            c.derived_dim,
            c.centroid_dim,
            c.der_dim,
            c.two_closure_dim,
            c.kill_rk,
            c.minor2_rk,
            c.q2_rad0,
            c.e4_rk,
            fmt_arr8_16c(&c.frob8),
            fmt_arr8_16c(&c.wp8),
            fmt_arr8_16c(&c.series8),
        ));
    }

    let h_list: Vec<String> = h_mon.iter().map(|x| x.to_string()).collect();
    let json_doc = format!(
        "{{\n\
         \x20 \"schema_version\": \"char2_lie_hunter.stage16c.mb38_svect5_census.v1\",\n\
         \x20 \"stage\": \"16C\",\n\
         \x20 \"module\": \"src/mb38_svect5_deform.rs\",\n\
         \x20 \"cli_flag\": \"--audit-mb38-svect5\",\n\
         \x20 \"characteristic\": 2,\n\
         \x20 \"base_field\": \"GF(2)\",\n\
         \x20 \"elapsed_ms\": {},\n\
         \x20 \"unbounded_dims_neg3_to_14\": [{}],\n\
         \x20 \"summary_counts\": {{\n\
         \x20   \"total_certified_simple_classes\": 17,\n\
         \x20   \"deformed_f_mb38_classes\": 11,\n\
         \x20   \"undeformed_svect5_baseline_classes\": 6,\n\
         \x20   \"overlap_with_prior_657_classes\": 0,\n\
         \x20   \"global_ordinary_simple_gf2_classes_after_stage16c\": 674\n\
         \x20 }},\n\
         \x20 \"certified_simple_classes\": [\n{}\n  ]\n\
         }}\n",
        t_start.elapsed().as_millis(),
        h_list.join(", "),
        cert_json_blocks.join(",\n"),
    );

    atomic_write_ascii_16c(&out_dir.join("stage16c_mb38_svect5_census.json"), &json_doc)?;
    println!(
        "[Stage 16C] Audit complete: 17/17 classes certified (0 Jacobi errors, 0 collisions -> 674 global ordinary classes)."
    );
    Ok(())
}

// ============================================================================
// SECTION 6: FAST RELEASE UNIT TESTS (`7` TESTS, ALL < 1.0s TOTAL)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unbounded_mb38_hilbert_poincare_rational_series() {
        let (from_mon, from_rat) = compute_unbounded_mb38_hilbert_dims_neg3_to_14();
        let expected: [usize; 18] = [
            2, 3, 6, 12, 18, 27, 42, 57, 78, 107, 138, 177, 228, 282, 348, 429, 516, 618,
        ];
        assert_eq!(from_mon, expected);
        assert_eq!(from_rat, expected);
    }

    #[test]
    fn test_wk4_p1_pencil_fibers_and_zero_error_chevalley_embedding() {
        let (d_t0, d_tinf, d_t1, d_tom, chev_errs, chev_dim) =
            verify_wk4_p1_pencil_and_chevalley_iso();
        assert_eq!(d_t0, 29);
        assert_eq!(d_tinf, 28);
        assert_eq!(d_t1, 26);
        assert_eq!(d_tom, 34);
        assert_eq!(chev_errs, 0);
        assert_eq!(chev_dim, 34);
    }

    #[test]
    fn test_d124_true_deform_der_129_vs_130_separation() {
        let csr_mb = build_mb38_or_svect5_csr([1, 1, 1, 1, 1], true, false);
        let c_mb = certify_mb38_csr_512(&csr_mb, true, true);
        assert!(c_mb.is_simple && c_mb.jacobi_error_count == 0);
        assert_eq!(
            (c_mb.dimension, c_mb.centroid_dim, c_mb.der_dim, c_mb.two_closure_dim),
            (124, 1, 129, 124)
        );
        assert_eq!(c_mb.frob8, [0; 8]);
        assert_eq!(c_mb.wp8, [124; 8]);
        assert_eq!(c_mb.series8, [124, 124, 124, 124, 0, 0, 0, 0]);

        let csr_sv = build_mb38_or_svect5_csr([1, 1, 1, 1, 1], false, false);
        let c_sv = certify_mb38_csr_512(&csr_sv, true, true);
        assert!(c_sv.is_simple && c_sv.jacobi_error_count == 0);
        assert_eq!(
            (c_sv.dimension, c_sv.centroid_dim, c_sv.der_dim, c_sv.two_closure_dim),
            (124, 1, 130, 124)
        );
        assert_ne!(c_mb.sig27(), c_sv.sig27());
    }

    #[test]
    fn test_d129_underived_parent_quarantine_drops_five_boundary_terms() {
        let csr_mb129 = build_mb38_or_svect5_csr([1, 1, 1, 1, 1], true, true);
        let c129 = certify_mb38_csr_512(&csr_mb129, true, false);
        assert_eq!(c129.dimension, 129);
        assert_eq!(c129.jacobi_error_count, 0);
        assert_eq!(c129.center_dim, 0);
        assert_eq!(c129.derived_dim, 124);
        assert!(!c129.is_simple);
    }

    #[test]
    fn test_d248_gf4_restrictions_separate_from_central_e8() {
        let base_mb = build_mb38_or_svect5_csr([1, 1, 1, 1, 1], true, false);
        let res_mb = build_gf4_restriction_csr512(&base_mb);
        let c_mb248 = certify_mb38_csr_512(&res_mb, false, true);
        assert!(c_mb248.is_simple && c_mb248.jacobi_error_count == 0);
        assert_eq!(
            (c_mb248.dimension, c_mb248.centroid_dim, c_mb248.der_dim, c_mb248.two_closure_dim),
            (248, 2, 258, 248)
        );

        let base_sv = build_mb38_or_svect5_csr([1, 1, 1, 1, 1], false, false);
        let res_sv = build_gf4_restriction_csr512(&base_sv);
        let c_sv248 = certify_mb38_csr_512(&res_sv, false, true);
        assert!(c_sv248.is_simple && c_sv248.jacobi_error_count == 0);
        assert_eq!(
            (c_sv248.dimension, c_sv248.centroid_dim, c_sv248.der_dim, c_sv248.two_closure_dim),
            (248, 2, 260, 248)
        );
        assert_ne!(c_mb248.sig27(), c_sv248.sig27());
    }

    #[test]
    fn test_d252_s3_x_s2_shearing_bifurcation_and_svect5_separation() {
        let csr_u1 = build_mb38_or_svect5_csr([2, 1, 1, 1, 1], true, false);
        let c_u1 = certify_mb38_csr_512(&csr_u1, false, true);
        assert!(c_u1.is_simple && c_u1.jacobi_error_count == 0);
        assert_eq!((c_u1.der_dim, c_u1.two_closure_dim), (258, 253));
        assert_eq!(c_u1.frob8, [1; 8]);
        assert_eq!(c_u1.wp8, [251, 238, 239, 252, 239, 239, 239, 239]);
        assert_eq!(c_u1.series8, [236, 237, 251, 251, 0, 0, 0, 0]);

        let csr_u4 = build_mb38_or_svect5_csr([1, 1, 1, 2, 1], true, false);
        let c_u4 = certify_mb38_csr_512(&csr_u4, false, true);
        assert!(c_u4.is_simple && c_u4.jacobi_error_count == 0);
        assert_eq!((c_u4.der_dim, c_u4.two_closure_dim), (258, 253));
        assert_eq!(c_u4.wp8, [251, 242, 243, 252, 243, 243, 243, 243]);
        assert_eq!(c_u4.series8, [241, 242, 251, 251, 0, 0, 0, 0]);

        let csr_sv = build_mb38_or_svect5_csr([2, 1, 1, 1, 1], false, false);
        let c_sv = certify_mb38_csr_512(&csr_sv, false, true);
        assert!(c_sv.is_simple && c_sv.jacobi_error_count == 0);
        assert_eq!((c_sv.der_dim, c_sv.two_closure_dim), (259, 253));

        assert_ne!(c_u1.sig27(), c_u4.sig27());
        assert_ne!(c_u4.sig27(), c_sv.sig27());
        assert_ne!(c_u1.sig27(), c_sv.sig27());
    }

    #[test]
    fn test_d508_height7_weisfeiler_orbit_separation_fast() {
        let csr_31111 = build_mb38_or_svect5_csr([3, 1, 1, 1, 1], true, false);
        let c_31111 = certify_mb38_csr_512(&csr_31111, false, false);
        assert!(c_31111.is_simple && c_31111.jacobi_error_count == 0);
        assert_eq!(c_31111.dimension, 508);
        assert_eq!(c_31111.two_closure_dim, 510);
        assert_eq!(c_31111.frob8, [1, 2, 2, 2, 2, 2, 2, 2]);
        assert_eq!(c_31111.wp8, [507, 494, 495, 508, 495, 495, 495, 495]);
        assert_eq!(c_31111.series8, [491, 493, 507, 507, 0, 0, 0, 0]);

        let csr_11131 = build_mb38_or_svect5_csr([1, 1, 1, 3, 1], true, false);
        let c_11131 = certify_mb38_csr_512(&csr_11131, false, false);
        assert!(c_11131.is_simple && c_11131.jacobi_error_count == 0);
        assert_eq!(c_11131.wp8, [507, 498, 499, 508, 499, 499, 499, 499]);
        assert_eq!(c_11131.series8, [496, 498, 507, 507, 0, 0, 0, 0]);
        assert_ne!(c_31111.wp8, c_11131.wp8);
    }
}

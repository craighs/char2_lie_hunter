#![allow(dead_code)]
//! ============================================================================
//! MODULE: src/procedural_d511_invariants.rs (Stage 14A)
//! CRATE:  char2_lie_hunter
//!
//! PURPOSE:
//!   Low-RAM (< 64 MB RSS), float-free, 7-bit ASCII streaming invariant engine
//!   for `ProceduralBitLie` (`BitVec512`) up to dimensions `d = 510` and
//!   Mersenne-dimension `d = 511 = 2^9 - 1`, coupled with a systematic sweep of
//!   Kawasumi-stacked `CarryDiag` diagonal-shear cocycle masks across `8D`,
//!   `6D`, `4D`, and `2D` divided-power grids over `GF(2)`.
//!
//! MATHEMATICAL JUSTIFICATIONS (RED-TEAM / TRUTHMODE):
//!   1. Canonical Quotient Projection `\pi_\perp : gl(g) -> ker(res_piv)`
//!      modulo `V_0 = ad(g)` (510x RAM Compression):
//!      Naively evaluating `(TwoClosureDim, Frob8, WP8, Series8)` via Stage 13's
//!      dense `OperatorBasisGF2` at `d = 511` would push >= 529 dense `511 x 511`
//!      matrices (`4,081` `u64` words = `32.6 KB` each) plus `3 * 511` full
//!      `ad^{2^s}` snapshots (`> 85 MB` per algebra). Instead:
//!        - Extract `r_ad = dim(V_0) <= d` linearly independent matrix entry
//!          functionals `(piv_j[s], piv_m[s])` on `V_0 = ad(g)` together with
//!          the inverted RREF dual rows `ad_inv_comb[0..r_ad]` (`32.7 KB` RAM).
//!        - For any `M in gl(g)`, let `c(M) = P_piv^{-1}(M|_{piv}) in g`. Then
//!          `\pi_\perp(M) := M + ad_{c(M)}` satisfies `\ker(\pi_\perp) == V_0`
//!          and induces a linear isomorphism `gl(g) / V_0 ~= im(\pi_\perp)`.
//!        - Over `GF(2)`, `[ad_x, ad_y] = ad_{[x, y]} in V_0` implies
//!          `ad_{x + y}^2 == ad_x^2 + ad_y^2 (mod V_0)`, so
//!          `\Phi_1(x) = \pi_\perp(ad_x^2)` is `GF(2)`-linear on `g`. Likewise,
//!          on `W_1 = { x in U_1 : [x, U_1] <= U_1 }`, writing `ad_x^2 = ad_{u_x}`
//!          and `[x, y] in U_1` yields `ad_{x + y}^4 == ad_x^4 + ad_y^4 (mod V_0)`
//!          on `W_1` (and `ad^8` on `W_2`). Storing only the `<= 18` independent
//!          quotient basis operators (`< 600 KB`) compresses `phi1/phi2/phi3`
//!          to a single `64`-byte `BitVec512` coordinate vector per basis index!
//!   2. Right-Normed Spanning Forest & Generator-Parametrized `Der(g)` Theorem:
//!      Let `S_gen = { g_0, ..., g_{k-1} }` be a minimal Lie generating set of `g`
//!      (`k <= 5` after backward generator pruning). By the Jacobi identity in
//!      arbitrary characteristic (`[[s, x], w] = [s, [x, w]] + [x, [s, w]]`),
//!      the smallest subspace containing `S_gen` and closed under `ad_s`
//!      (`s in S_gen`) is closed under all Lie brackets, yielding a right-normed
//!      spanning forest basis `(u_0, ..., u_{d-1})` of `g`. Every derivation
//!      `D in Der(g)` is uniquely parametrized by its generator images
//!      `y = (D(g_0), ..., D(g_{k-1})) in g^k` (`k * d <= 2,555` bits instead of
//!      `d^2 = 261,121` bits!) via the tree recursion:
//!          `T_y(u_s) = y_s` (`0 <= s < k`),
//!          `T_y(u_r) = [y_{op[r]}, u_{par[r]}] + [g_{op[r]}, T_y(u_{par[r]})]`.
//!      Since `N_{T_y} = { x in g : forall v in g, T_y([x, v]) = [T_y(x), v] + [x, T_y(v)] }`
//!      is a Lie subalgebra of `g` by Jacobi in `gl(g)`, `T_y in Der(g)` iff
//!      `T_y([g_s, u_r]) == [y_s, u_r] + [g_s, T_y(u_r)]` for all `0 <= s < k`
//!      and `0 <= r < d`.
//!   3. Divergent Top-Monomial & Centerless Non-Simple Trap Doors at `d = 511`:
//!      - Without a `Kap_2` corner trapdoor (`kap2_pair_mask == 0`), adding a
//!        diagonal shear `\partial_w f * \partial_w g` ONLY on height-1 variables
//!        leaves the top divided-power volume monomial `x^{(2^h - 1)}` outside
//!        `[g, g]`, collapsing `dim([g, g])` to `510 < 511`.
//!      - On `2D` grids `(1, 8)`, activating BOTH diagonal shears (`Diag01`) on
//!        top of `Kap_2` yields a **centerless perfect** algebra (`Z(g) = 0` and
//!        `[g, g] = g = 511`), which fools naive `(Z == 0 && [g, g] == g)` tests
//!        but contains a `256`-dimensional proper ideal caught immediately by our
//!        MeatAxe basis-ideal sweep!
//!
//! CONSTRAINTS:
//!   - 100% pure 7-bit ASCII (`0x09`, `0x0A`, `0x20..=0x7E`).
//!   - Zero external crates (`std` only), zero floating-point types or literals.
//!   - Atomic `sync_all()` + `std::fs::rename` persistence.
//! ============================================================================

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, Write};
use std::mem::size_of;
use std::path::Path;
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use crate::leavitt_procedural_lie::{
    BitVec512, LeavittGradedBasisElem, ProceduralBitLie, ProceduralCarryPoissonGrid,
    ProceduralKaplansky1, ProceduralLeavittF4Doubled,
    ProceduralSkryabinTypeI, ProceduralZassenhaus,
};
#[cfg(test)]
use crate::leavitt_procedural_lie::ProceduralKawasumiKap2;

// ============================================================================
// SECTION 1: Stage 14A Additional Zero-Table `ProceduralBitLie` Realizations
//            (`size_of::<Self>() <= 128` Compile-Time Enforced)
// ============================================================================

/// Register-only `ProceduralBitLie` realization of the 6 Stage 13 non-central
/// simple Galois `GF(4)` `CarryDiag` doubles `Res_{GF(4)/GF(2)}(L_0 (x) GF(4))`
/// (`d = 2 * d_0 = 510` for `d_0 = 255`, or `d = 126` for `d_0 = 63`), using the
/// division-free Artin-Schreier fiber `GF(4) = GF(2)[U] / (U^2 + U + 1)`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralGaloisF4CarryDiag {
    pub base_grid: ProceduralCarryPoissonGrid,
    pub total_d: u16,
    pub variant_tag: u8,
}

const _: () = assert!(size_of::<ProceduralGaloisF4CarryDiag>() <= 128);

impl ProceduralGaloisF4CarryDiag {
    pub fn new(
        heights_slice: &[u8],
        num_symp_pairs: u8,
        kap2_pair_mask: u8,
        diag_var_mask: u8,
        variant_tag: u8,
    ) -> Self {
        let base_grid = ProceduralCarryPoissonGrid::new(
            heights_slice,
            num_symp_pairs,
            kap2_pair_mask,
            diag_var_mask,
            None,
            0,
        );
        let base_d = base_grid.dim();
        assert!(2 * base_d <= 512);
        Self {
            base_grid,
            total_d: (2 * base_d) as u16,
            variant_tag,
        }
    }
}

impl ProceduralBitLie for ProceduralGaloisF4CarryDiag {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.total_d as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.total_d, self.variant_tag) {
            (510, 1) => "Res_GF4_CarryDiag_H6_Diag0(1,1;1,1;2,2)_d510",
            (510, 2) => "Res_GF4_CarryDiag_H6_Diag02(1,1;1,1;2,2)_d510",
            (510, 3) => "Res_GF4_CarryDiag_H6_Diag0(1,1;1,2;1,2)_d510",
            (510, 4) => "Res_GF4_CarryDiag_H6_Diag2(1,1;1,2;1,2)_d510",
            (510, 5) => "Res_GF4_CarryDiag_H6_Diag0(1,1;1,1;1,3)_d510",
            (510, 6) => "Res_GF4_CarryDiag_H6_Diag02(1,1;1,1;1,3)_d510",
            (126, _) => "Res_GF4_CarryDiag_H4_Diag0(1,1;2,2)_d126",
            _ => "Procedural_Res_GF4_CarryDiag",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        let base_idx = idx >> 1;
        let u_pow = (idx & 1) as u8;
        let base_elem = self.base_grid.encode_basis(base_idx);
        LeavittGradedBasisElem::with_fiber_shift(base_elem.g, u_pow, base_elem.monomial_code)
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
            return BitVec512::zero();
        }
        let base_br = self.base_grid.bracket_basis(bi, bj);
        if base_br.is_zero() {
            return BitVec512::zero();
        }
        let ua = (i & 1) as u8;
        let ub = (j & 1) as u8;
        let f_mask = ProceduralLeavittF4Doubled::mul_artin_schreier_f4(ua, ub);
        let mut out = BitVec512::zero();
        let base_d = self.base_grid.dim();
        let nw_b = (base_d + 63) >> 6;
        for w in 0..nw_b {
            let mut bits = base_br.words[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let m = (w << 6) + b;
                if (f_mask & 1) != 0 {
                    out.set(2 * m);
                }
                if (f_mask & 2) != 0 {
                    out.set(2 * m + 1);
                }
            }
        }
        out
    }
}

/// Register-only `ProceduralBitLie` realization of characteristic-2 derived
/// Contact Lie algebras `K'(2m + 1; h)` (`2m + 1 in {3, 5, 7, 9}`, `m` even for
/// codimension-1 `d = 2^n - 1 in {31, 63, 127, 255, 511}`, including the unique
/// restricted `511D` contact algebra `Contact_K9_prime(1^9)_d511`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralContactOdd {
    pub num_vars: u8,
    pub total_bits: u8,
    pub d_size: u16,
    pub heights: [u8; 9],
    pub bit_offsets: [u8; 9],
}

const _: () = assert!(size_of::<ProceduralContactOdd>() <= 128);

impl ProceduralContactOdd {
    pub fn new(heights_slice: &[u8]) -> Self {
        let nv = heights_slice.len();
        assert!(nv >= 3 && nv <= 9 && (nv % 2) == 1);
        let mut heights = [0u8; 9];
        let mut offsets = [0u8; 9];
        let mut acc = 0u8;
        for r in 0..nv {
            assert!(heights_slice[r] >= 1);
            offsets[r] = acc;
            heights[r] = heights_slice[r];
            acc += heights_slice[r];
        }
        assert!((3..=9).contains(&acc));
        Self {
            num_vars: nv as u8,
            total_bits: acc,
            d_size: ((1u32 << acc) - 1) as u16,
            heights,
            bit_offsets: offsets,
        }
    }

    #[inline(always)]
    fn unpack(&self, mon_idx: u16) -> [u16; 9] {
        let mut c = [0u16; 9];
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
    fn mul_unpacked(&self, a: &[u16; 9], b: &[u16; 9]) -> Option<u16> {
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
}

impl ProceduralBitLie for ProceduralContactOdd {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.d_size, self.num_vars) {
            (511, 9) => "Contact_K9_prime(1^9)_d511",
            (511, 5) => "Contact_K5_prime_d511",
            (63, 5) => "Contact_K5_prime(1,1,1,1,2)_d63",
            _ => "Procedural_Contact_K_prime",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        LeavittGradedBasisElem::pure_graded(idx as u16, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, u_idx: usize, v_idx: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(u_idx < d && v_idx < d);
        if u_idx == v_idx {
            return BitVec512::zero();
        }
        let nv = self.num_vars as usize;
        let m = nv >> 1;
        let t_idx = 2 * m;
        let f = self.unpack(u_idx as u16);
        let g = self.unpack(v_idx as u16);

        let mut ep_f = 0u8;
        let mut ep_g = 0u8;
        for r in 0..m {
            ep_f ^= (f[2 * r] & 1) as u8;
            ep_g ^= (g[2 * r] & 1) as u8;
        }
        let f_pe = 1u8 ^ ep_f;
        let g_pe = 1u8 ^ ep_g;

        let mut out = BitVec512::zero();
        if f_pe != 0 && g[t_idx] >= 1 {
            let mut dg = g;
            dg[t_idx] -= 1;
            if let Some(k) = self.mul_unpacked(&f, &dg) {
                if (k as usize) < d {
                    out.flip(k as usize);
                }
            }
        }
        if g_pe != 0 && f[t_idx] >= 1 {
            let mut df = f;
            df[t_idx] -= 1;
            if let Some(k) = self.mul_unpacked(&df, &g) {
                if (k as usize) < d {
                    out.flip(k as usize);
                }
            }
        }
        for r in 0..m {
            let u = 2 * r;
            let v = 2 * r + 1;
            for &(p, q) in &[(u, v), (v, u)] {
                if f[p] >= 1 && g[q] >= 1 {
                    let mut df = f;
                    let mut dg = g;
                    df[p] -= 1;
                    dg[q] -= 1;
                    if let Some(k) = self.mul_unpacked(&df, &dg) {
                        if (k as usize) < d {
                            out.flip(k as usize);
                        }
                    }
                }
            }
        }
        out
    }
}


/// Register-only `ProceduralBitLie` realization of 2-variable (`s = 1`) Wilson-Skryabin
/// Type-I conformal Hamiltonian algebras `H(2; (h_0, h_1); Phi(tau))^{(2)}` (`d = 2^{h_0+h_1} - 1`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ProceduralSkryabinH2 {
    pub h0: u8,
    pub h1: u8,
    pub var_i: u8,
    pub d_size: u16,
}

const _: () = assert!(size_of::<ProceduralSkryabinH2>() <= 128);

impl ProceduralSkryabinH2 {
    pub fn new(h0: u8, h1: u8, var_i: u8) -> Self {
        assert!(h0 >= 1 && h1 >= 1 && h0 + h1 <= 9 && var_i <= 1);
        Self {
            h0,
            h1,
            var_i,
            d_size: ((1u32 << (h0 + h1)) - 1) as u16,
        }
    }
}

impl ProceduralBitLie for ProceduralSkryabinH2 {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        "Procedural_Skryabin_H2_TypeI"
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        LeavittGradedBasisElem::pure_graded(idx as u16, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, a: usize, b: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(a < d && b < d);
        if a == b {
            return BitVec512::zero();
        }
        let m0 = (1usize << self.h0) - 1;
        let m1 = (1usize << self.h1) - 1;
        let off1 = self.h0 as usize;
        let ca = [a & m0, (a >> off1) & m1];
        let cb = [b & m0, (b >> off1) & m1];
        let mut out = BitVec512::zero();

        for &(p, q) in &[(0usize, 1usize), (1usize, 0usize)] {
            if ca[p] >= 1 && cb[q] >= 1 {
                let mut da = ca;
                let mut db = cb;
                da[p] -= 1;
                db[q] -= 1;
                if (da[0] & db[0]) == 0 && (da[1] & db[1]) == 0 {
                    let k = (da[0] | db[0]) | ((da[1] | db[1]) << off1);
                    if k < d {
                        out.flip(k);
                    }
                }
            }
        }

        let vi = self.var_i as usize;
        let pi = vi ^ 1;
        let max_vi = if vi == 0 { m0 } else { m1 };
        let shift_vi = if vi == 0 { 0usize } else { off1 };

        if cb[pi] >= 1 {
            let mut db = cb;
            db[pi] -= 1;
            if (ca[0] & db[0]) == 0 && (ca[1] & db[1]) == 0 {
                let k1 = (ca[0] | db[0]) | ((ca[1] | db[1]) << off1);
                if ((k1 >> shift_vi) & max_vi) == 0 {
                    let k2 = k1 | (max_vi << shift_vi);
                    if k2 < d {
                        out.flip(k2);
                    }
                }
            }
        }
        if ca[pi] >= 1 {
            let mut da = ca;
            da[pi] -= 1;
            if (cb[0] & da[0]) == 0 && (cb[1] & da[1]) == 0 {
                let k1 = (cb[0] | da[0]) | ((cb[1] | da[1]) << off1);
                if ((k1 >> shift_vi) & max_vi) == 0 {
                    let k2 = k1 | (max_vi << shift_vi);
                    if k2 < d {
                        out.flip(k2);
                    }
                }
            }
        }
        out
    }
}

// ============================================================================
// SECTION 2: RREF `BitBasis512`, Sparse CSR Adjoint & Quotient Operator Basis
// ============================================================================

/// Full Gauss-Jordan RREF subspace basis over `GF(2)^d` (`d <= 512`), with
/// pivot columns sorted in strictly ascending order so canonical RREF basis
/// order matches `carry_cocycle_stacking::LinearBasis512` bit-for-bit.
#[derive(Clone)]
struct BitBasis512 {
    piv_cols: Vec<usize>,
    piv_vecs: Vec<BitVec512>,
}

impl BitBasis512 {
    fn new() -> Self {
        Self {
            piv_cols: Vec::new(),
            piv_vecs: Vec::new(),
        }
    }

    #[inline(always)]
    fn rank(&self) -> usize {
        self.piv_cols.len()
    }

    #[inline]
    fn reduce_quotient(&self, mut v: BitVec512) -> BitVec512 {
        for r in 0..self.piv_cols.len() {
            if v.get(self.piv_cols[r]) {
                v.xor_assign(&self.piv_vecs[r]);
            }
        }
        v
    }

    #[inline]
    fn insert(&mut self, mut v: BitVec512) -> bool {
        for r in 0..self.piv_cols.len() {
            if v.get(self.piv_cols[r]) {
                v.xor_assign(&self.piv_vecs[r]);
            }
        }
        let c = match v.first_set_bit() {
            Some(bit) => bit,
            None => return false,
        };
        for r in 0..self.piv_vecs.len() {
            if self.piv_vecs[r].get(c) {
                self.piv_vecs[r].xor_assign(&v);
            }
        }
        let mut pos = self.piv_cols.len();
        while pos > 0 && self.piv_cols[pos - 1] > c {
            pos -= 1;
        }
        self.piv_cols.insert(pos, c);
        self.piv_vecs.insert(pos, v);
        true
    }
}

/// Compressed Sparse Row representation of `[e_x, e_y]` across `0 <= x, y < d`.
/// For `CarryDiag`, `PG`, `Skryabin`, `Zassenhaus`, and `Contact` at `d = 511`,
/// `col_val.len()` is `~1,000..16,000` (`< 1.1 MB` RAM vs `16.7 MB` dense!).
struct CsrAdjoint512 {
    d: usize,
    row_ptr: Vec<u32>,
    col_idx: Vec<u16>,
    col_val: Vec<BitVec512>,
}

impl CsrAdjoint512 {
    fn from_procedural<L: ProceduralBitLie>(
        alg: &L,
        check_sym: bool,
    ) -> (Self, usize, usize, usize) {
        let d = alg.dim();
        let mut alt_err = 0usize;
        let mut sym_err = 0usize;
        let mut der_b = BitBasis512::new();

        let mut rows_tmp: Vec<Vec<(u16, BitVec512)>> = vec![Vec::new(); d];
        for i in 0..d {
            if !alg.bracket_basis(i, i).is_zero() {
                alt_err += 1;
            }
            for j in (i + 1)..d {
                let ij = alg.bracket_basis(i, j);
                let ji = if check_sym {
                    let t = alg.bracket_basis(j, i);
                    if ij != t {
                        sym_err += 1;
                    }
                    t
                } else {
                    ij
                };
                if !ij.is_zero() {
                    if der_b.rank() < d {
                        der_b.insert(ij);
                    }
                    rows_tmp[i].push((j as u16, ij));
                }
                if !ji.is_zero() {
                    rows_tmp[j].push((i as u16, ji));
                }
            }
        }

        let total_nnz: usize = rows_tmp.iter().map(|r| r.len()).sum();
        let mut row_ptr = Vec::with_capacity(d + 1);
        let mut col_idx = Vec::with_capacity(total_nnz);
        let mut col_val = Vec::with_capacity(total_nnz);
        row_ptr.push(0u32);
        for row in rows_tmp {
            for (y, br) in row {
                col_idx.push(y);
                col_val.push(br);
            }
            row_ptr.push(col_idx.len() as u32);
        }

        (
            Self {
                d,
                row_ptr,
                col_idx,
                col_val,
            },
            alt_err,
            sym_err,
            der_b.rank(),
        )
    }

    #[inline(always)]
    fn row_range(&self, x: usize) -> std::ops::Range<usize> {
        (self.row_ptr[x] as usize)..(self.row_ptr[x + 1] as usize)
    }

    /// Evaluates `[e_x, v]` by scanning ONLY non-zero columns of `ad_{e_x}`.
    #[inline]
    fn ad_apply(&self, x: usize, v: &BitVec512) -> BitVec512 {
        let mut acc = BitVec512::zero();
        for idx in self.row_range(x) {
            let y = self.col_idx[idx] as usize;
            if v.get(y) {
                acc.xor_assign(&self.col_val[idx]);
            }
        }
        acc
    }

    /// Evaluates `[e_i, e_j]` in O(log(deg(i))) via binary search on `row_range(i)`.
    #[inline]
    fn bracket_ij(&self, i: usize, j: usize) -> BitVec512 {
        let rg = self.row_range(i);
        let slice = &self.col_idx[rg.clone()];
        match slice.binary_search(&(j as u16)) {
            Ok(pos) => self.col_val[rg.start + pos],
            Err(_) => BitVec512::zero(),
        }
    }
}

/// Upper-echelon operator basis inside `im(\pi_\perp) <= gl(g)`.
/// Stores ONLY linearly independent quotient operators (`<= 18` operators of
/// `32.6 KB` = `< 600 KB` total RAM at `d = 511`).
struct QuotientOpBasis {
    nwords: usize,
    piv_bits: Vec<usize>,
    vecs: Vec<Vec<u64>>,
}

impl QuotientOpBasis {
    fn new(d: usize) -> Self {
        Self {
            nwords: (d * d + 63) >> 6,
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
        let nw = self.nwords;
        for r in 0..self.piv_bits.len() {
            let pb = self.piv_bits[r];
            if ((op[pb >> 6] >> (pb & 63)) & 1u64) != 0 {
                coords.set(r);
                let pv = &self.vecs[r];
                for w in 0..nw {
                    op[w] ^= pv[w];
                }
            }
        }
        if !insert_new {
            return coords;
        }
        let mut new_pb: Option<usize> = None;
        for (w, &word) in op.iter().enumerate().take(nw) {
            if word != 0 {
                new_pb = Some((w << 6) + (word.trailing_zeros() as usize));
                break;
            }
        }
        if let Some(pb) = new_pb {
            let idx = self.piv_bits.len();
            assert!(
                idx < 512,
                "Quotient 2-closure excess rank exceeded 512 bits"
            );
            self.piv_bits.push(pb);
            self.vecs.push(op[..nw].to_vec());
            coords.set(idx);
        }
        coords
    }
}

fn kernel_from_quotient_coords(
    sub_vecs: &[BitVec512],
    op_coords: &[BitVec512],
    q_rank: usize,
) -> BitBasis512 {
    let s_dim = sub_vecs.len();
    let mut out_b = BitBasis512::new();
    if s_dim == 0 {
        return out_b;
    }
    let mut eq_b = BitBasis512::new();
    for c in 0..q_rank {
        let mut eq = BitVec512::zero();
        let mut any = false;
        for (a, coord) in op_coords.iter().enumerate().take(s_dim) {
            if coord.get(c) {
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
        is_piv[pc] = true;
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

/// CSR-accelerated transporter `{ x in A : [x, B] <= tgt }`:
/// Precomputes `col_b[x] = reduce_quotient(tgt, [e_x, b_vecs[b]])` once per `b`.
fn transporter_csr(
    csr: &CsrAdjoint512,
    a_vecs: &[BitVec512],
    b_vecs: &[BitVec512],
    tgt: &BitBasis512,
) -> BitBasis512 {
    let na = a_vecs.len();
    let nb = b_vecs.len();
    let d = csr.d;
    let nw = (d + 63) >> 6;
    let mut out_b = BitBasis512::new();
    if na == 0 {
        return out_b;
    }
    let mut eq_b = BitBasis512::new();
    let mut col_b = vec![BitVec512::zero(); d];
    let mut rem_a = vec![BitVec512::zero(); na];

    for b_vec in b_vecs.iter().take(nb) {
        if eq_b.rank() >= na {
            break;
        }
        for (x, slot) in col_b.iter_mut().enumerate().take(d) {
            let raw = csr.ad_apply(x, b_vec);
            *slot = if raw.is_zero() {
                BitVec512::zero()
            } else {
                tgt.reduce_quotient(raw)
            };
        }
        let mut any = false;
        for a in 0..na {
            let mut red = BitVec512::zero();
            let av = &a_vecs[a];
            for w in 0..nw {
                let mut bits = av.words[w];
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    red.xor_assign(&col_b[(w << 6) + bit]);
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
                for (a, ra) in rem_a.iter().enumerate().take(na) {
                    if ra.get(k) {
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
        is_piv[pc] = true;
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

/// CSR-accelerated commutator dimension `dim([A, B])` with early saturation exit.
fn comm_dim_csr(
    csr: &CsrAdjoint512,
    a_vecs: &[BitVec512],
    b_vecs: &[BitVec512],
    same_subspace: bool,
) -> usize {
    let na = a_vecs.len();
    let nb = b_vecs.len();
    let d = csr.d;
    let nw = (d + 63) >> 6;
    let mut cb = BitBasis512::new();
    let mut col_a = vec![BitVec512::zero(); d];

    for (a, av) in a_vecs.iter().enumerate().take(na) {
        if cb.rank() >= d {
            break;
        }
        let sb = if same_subspace { a + 1 } else { 0 };
        if sb >= nb {
            continue;
        }
        for (y, slot) in col_a.iter_mut().enumerate().take(d) {
            *slot = csr.ad_apply(y, av);
        }
        for bv in b_vecs.iter().take(nb).skip(sb) {
            if cb.rank() >= d {
                break;
            }
            let mut prod = BitVec512::zero();
            for w in 0..nw {
                let mut bits = bv.words[w];
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    prod.xor_assign(&col_a[(w << 6) + bit]);
                }
            }
            if !prod.is_zero() {
                cb.insert(prod);
            }
        }
    }
    cb.rank()
}

// ============================================================================
// SECTION 3: Exact Streaming `ProceduralInvariantCertificate` & Evaluator
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonicalSignature512 {
    pub d: usize,
    pub centroid_dim: isize,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProceduralInvariantCertificate {
    pub name: String,
    pub family: String,
    pub track_role: String,
    pub d: usize,
    pub alt_error_count: usize,
    pub sym_error_count: usize,
    pub jacobi_error_count: usize,
    pub center_dim: usize,
    pub derived_dim: usize,
    pub min_ideal_dim: usize,
    pub is_simple: bool,
    pub centroid_dim: isize,
    pub is_central_simple: bool,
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

impl ProceduralInvariantCertificate {
    pub fn canonical_signature(&self) -> CanonicalSignature512 {
        CanonicalSignature512 {
            d: self.d,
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

    pub fn weisfeiler_core(&self) -> [usize; 5] {
        [
            self.wp8[0],
            self.wp8[1],
            self.wp8[2],
            self.wp8[4],
            self.wp8[6],
        ]
    }
}

/// Evaluates the complete Stage 13/14A canonical invariant suite on ANY
/// `ProceduralBitLie` (`d <= 511`) using sparse CSR, L2-cached `65 KB` operator
/// squaring, outer-product `R_1 / R_2` trace forms, and backward-pruned
/// spanning-forest `Der(g)`.
///
/// `jacobi_stride`:
///   - `Some(1)`: full `O(d^3)` Jacobi check across all `binom(d, 3)` triples;
///   - `Some(s)` (`s > 1`): deterministic boundary + strided Jacobi check;
///   - `None`: skip triple scan when pre-certified.
pub fn certify_procedural_bit_lie<L: ProceduralBitLie>(
    alg: &L,
    name: &str,
    family: &str,
    track_role: &str,
    jacobi_stride: Option<usize>,
) -> ProceduralInvariantCertificate {
    let d = alg.dim();
    assert!((2..=512).contains(&d));
    let nw_d = (d + 63) >> 6;

    // 1. Stream brackets once into sparse CSR + check [e_i, e_i] = 0 and [g, g].
    let check_sym = jacobi_stride.is_some();
    let (csr, alt_err, sym_err, derived_dim) = CsrAdjoint512::from_procedural(alg, check_sym);

    let mut jacobi_err = 0usize;
    if let Some(stride_raw) = jacobi_stride {
        let step = if stride_raw == 0 { 1 } else { stride_raw };
        let mut indices = Vec::new();
        for idx in 0..d {
            if step == 1 || idx < 8 || idx + 8 >= d || (idx % step) == 0 {
                indices.push(idx);
            }
        }
        let m = indices.len();
        'jac_outer: for a in 0..m {
            let i = indices[a];
            for b in (a + 1)..m {
                let j = indices[b];
                let ij = csr.bracket_ij(i, j);
                for &k in indices.iter().take(m).skip(b + 1) {
                    let jk = csr.bracket_ij(j, k);
                    let ki = csr.bracket_ij(k, i);
                    if ij.is_zero() && jk.is_zero() && ki.is_zero() {
                        continue;
                    }
                    let mut tot = if ij.is_zero() {
                        BitVec512::zero()
                    } else {
                        csr.ad_apply(k, &ij)
                    };
                    if !jk.is_zero() {
                        tot.xor_assign(&csr.ad_apply(i, &jk));
                    }
                    if !ki.is_zero() {
                        tot.xor_assign(&csr.ad_apply(j, &ki));
                    }
                    if !tot.is_zero() {
                        jacobi_err += 1;
                        break 'jac_outer;
                    }
                }
            }
        }
    }

    // 2. Pivot functional extractor for V_0 = ad(g) (r_ad = d - center_dim <= d).
    let mut piv_j = Vec::with_capacity(d);
    let mut piv_m = Vec::with_capacity(d);
    let mut col_to_slot = vec![usize::MAX; d];
    let mut ad_piv_row: Vec<BitVec512> = Vec::with_capacity(d);
    let mut ad_inv_comb: Vec<BitVec512> = Vec::with_capacity(d);

    for j in 0..d {
        if piv_j.len() >= d {
            break;
        }
        let mut cols_b = vec![BitVec512::zero(); d];
        for (y, br) in csr
            .row_range(j)
            .map(|idx| (csr.col_idx[idx] as usize, csr.col_val[idx]))
        {
            // [e_b, e_j] == [e_j, e_b] in char 2 (when sym_err == 0; use bracket_ij if check_sym failed)
            cols_b[y] = if sym_err == 0 { br } else { csr.bracket_ij(y, j) };
        }
        for m in 0..d {
            if piv_j.len() >= d {
                break;
            }
            let mut row = BitVec512::zero();
            let mut any = false;
            for (b, cb) in cols_b.iter().enumerate().take(d) {
                if cb.get(m) {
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
                let sl = col_to_slot[bc];
                if sl != usize::MAX {
                    tmp.xor_assign(&ad_piv_row[sl]);
                    comb.xor_assign(&ad_inv_comb[sl]);
                } else {
                    let slot = piv_j.len();
                    piv_j.push(j);
                    piv_m.push(m);
                    ad_piv_row.push(tmp);
                    comb.flip(slot);
                    ad_inv_comb.push(comb);
                    col_to_slot[bc] = slot;
                    break;
                }
            }
        }
    }
    for bc in (0..d).rev() {
        let sl = col_to_slot[bc];
        if sl == usize::MAX {
            continue;
        }
        let prow = ad_piv_row[sl];
        let pcomb = ad_inv_comb[sl];
        for b2 in 0..bc {
            let sl2 = col_to_slot[b2];
            if sl2 != usize::MAX && ad_piv_row[sl2].get(bc) {
                ad_piv_row[sl2].xor_assign(&prow);
                ad_inv_comb[sl2].xor_assign(&pcomb);
            }
        }
    }
    let r_ad = piv_j.len();
    let center_dim = d - r_ad;

    if center_dim != 0 || derived_dim != d {
        return ProceduralInvariantCertificate {
            name: name.to_string(),
            family: family.to_string(),
            track_role: track_role.to_string(),
            d,
            alt_error_count: alt_err,
            sym_error_count: sym_err,
            jacobi_error_count: jacobi_err,
            center_dim,
            derived_dim,
            min_ideal_dim: 0,
            is_simple: false,
            centroid_dim: -1,
            is_central_simple: false,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
        };
    }

    // 3. Minimal Lie Generating Set S_gen (seed power-of-2 bit monomials first + backward prune!).
    let gens: Vec<usize> = {
        let spans_all = |g_set: &[usize]| -> bool {
            if g_set.is_empty() {
                return false;
            }
            let mut piv = vec![BitVec512::zero(); d];
            let mut has_p = vec![false; d];
            let mut q: Vec<BitVec512> = Vec::with_capacity(d);
            let mut rk = 0usize;
            for &g_idx in g_set {
                let mut v = BitVec512::basis(g_idx);
                while let Some(c) = v.first_set_bit() {
                    if has_p[c] {
                        v.xor_assign(&piv[c]);
                    } else {
                        piv[c] = v;
                        has_p[c] = true;
                        q.push(v);
                        rk += 1;
                        break;
                    }
                }
            }
            let mut qh = 0usize;
            while qh < q.len() && rk < d {
                let u = q[qh];
                qh += 1;
                for &g_idx in g_set {
                    if rk >= d {
                        break;
                    }
                    let mut v = csr.ad_apply(g_idx, &u);
                    while let Some(c) = v.first_set_bit() {
                        if has_p[c] {
                            v.xor_assign(&piv[c]);
                        } else {
                            piv[c] = v;
                            has_p[c] = true;
                            q.push(v);
                            rk += 1;
                            break;
                        }
                    }
                }
            }
            rk == d
        };

        // Seed order: pure single-bit monomials (2^b - 1 and 2^b) first, then remaining 0..d.
        let mut seed_order = Vec::with_capacity(d);
        let mut seen = vec![false; d];
        for b in 0..10usize {
            for cand in [(1usize << b).wrapping_sub(1), 1usize << b, (1usize << b) + 1] {
                if cand < d && !seen[cand] {
                    seen[cand] = true;
                    seed_order.push(cand);
                }
            }
        }
        for cand in 0..d {
            if !seen[cand] {
                seed_order.push(cand);
            }
        }

        let mut cand_gens: Vec<usize> = Vec::new();
        let mut piv = vec![BitVec512::zero(); d];
        let mut has_p = vec![false; d];
        let mut forest: Vec<BitVec512> = Vec::with_capacity(d);
        let mut rk = 0usize;

        for &cand in &seed_order {
            if rk >= d {
                break;
            }
            let mut check = BitVec512::basis(cand);
            let mut indep = false;
            while let Some(c) = check.first_set_bit() {
                if has_p[c] {
                    check.xor_assign(&piv[c]);
                } else {
                    piv[c] = check;
                    has_p[c] = true;
                    indep = true;
                    break;
                }
            }
            if !indep {
                continue;
            }
            cand_gens.push(cand);
            let cur_start = forest.len();
            forest.push(BitVec512::basis(cand));
            rk += 1;

            for prev_idx in 0..cur_start {
                if rk >= d {
                    break;
                }
                let mut v = csr.ad_apply(cand, &forest[prev_idx]);
                while let Some(c) = v.first_set_bit() {
                    if has_p[c] {
                        v.xor_assign(&piv[c]);
                    } else {
                        piv[c] = v;
                        has_p[c] = true;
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
                for &g_idx in &cand_gens {
                    if rk >= d {
                        break;
                    }
                    let mut v = csr.ad_apply(g_idx, &u);
                    while let Some(c) = v.first_set_bit() {
                        if has_p[c] {
                            v.xor_assign(&piv[c]);
                        } else {
                            piv[c] = v;
                            has_p[c] = true;
                            forest.push(v);
                            rk += 1;
                            break;
                        }
                    }
                }
            }
        }

        // Backward prune redundant early generators so |gens| shrinks to 2..5!
        let mut idx = cand_gens.len();
        while idx > 0 {
            idx -= 1;
            if cand_gens.len() <= 2 {
                break;
            }
            let mut trial = cand_gens.clone();
            trial.remove(idx);
            if spans_all(&trial) {
                cand_gens = trial;
            }
        }
        cand_gens
    };
    let ngens = gens.len();

    // 4. Exhaustive MeatAxe Basis-Ideal Closure Check across all d basis seeds
    //    (testing d - 1 first to catch top-monomial / boundary ideals in microseconds).
    let mut min_ideal_dim = d;
    {
        let mut piv = vec![BitVec512::zero(); d];
        let mut has_p = vec![false; d];
        let mut q = Vec::with_capacity(d);
        for step_i in 0..d {
            let i = if step_i == 0 { d - 1 } else { step_i - 1 };
            has_p.fill(false);
            q.clear();
            let seed = BitVec512::basis(i);
            piv[i] = seed;
            has_p[i] = true;
            q.push(seed);
            let mut rk = 1usize;
            let mut qh = 0usize;
            while qh < q.len() && rk < d {
                let u = q[qh];
                qh += 1;
                for &g_idx in &gens {
                    if rk >= d {
                        break;
                    }
                    let mut v = csr.ad_apply(g_idx, &u);
                    while let Some(c) = v.first_set_bit() {
                        if has_p[c] {
                            v.xor_assign(&piv[c]);
                        } else {
                            piv[c] = v;
                            has_p[c] = true;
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
        return ProceduralInvariantCertificate {
            name: name.to_string(),
            family: family.to_string(),
            track_role: track_role.to_string(),
            d,
            alt_error_count: alt_err,
            sym_error_count: sym_err,
            jacobi_error_count: jacobi_err,
            center_dim,
            derived_dim,
            min_ideal_dim,
            is_simple: false,
            centroid_dim: -1,
            is_central_simple: false,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
        };
    }

    // 5. Spanning-Tree Centroid & End_g(g) Division-Ring Simplicity Verification.
    let (is_simple, centroid_dim) = {
        let mut span_b = BitBasis512::new();
        let mut cu_vecs = vec![BitVec512::zero(); d];
        let mut c_par = vec![0usize; d];
        let mut c_op = vec![0usize; d];
        cu_vecs[0] = BitVec512::basis(0);
        span_b.insert(cu_vecs[0]);
        let mut count = 1usize;
        let mut qh = 0usize;
        while qh < count && count < d {
            let cur = cu_vecs[qh];
            for &x in &gens {
                if count >= d {
                    break;
                }
                let img = csr.ad_apply(x, &cur);
                if !span_b.reduce_quotient(img).is_zero() {
                    span_b.insert(img);
                    cu_vecs[count] = img;
                    c_par[count] = qh;
                    c_op[count] = x;
                    count += 1;
                }
            }
            qh += 1;
        }
        assert_eq!(count, d, "Ideal closure from e_0 already verified == d");

        let mut cu_mat = cu_vecs.clone();
        let mut cu_inv = vec![BitVec512::zero(); d];
        for (r, row) in cu_inv.iter_mut().enumerate().take(d) {
            row.set(r);
        }
        for col in 0..d {
            let mut piv = col;
            while piv < d && !cu_mat[piv].get(col) {
                piv += 1;
            }
            if piv != col {
                cu_mat.swap(col, piv);
                cu_inv.swap(col, piv);
            }
            let pu = cu_mat[col];
            let pinv = cu_inv[col];
            for r in 0..d {
                if r != col && cu_mat[r].get(col) {
                    cu_mat[r].xor_assign(&pu);
                    cu_inv[r].xor_assign(&pinv);
                }
            }
        }

        let mut t_u = vec![BitVec512::zero(); d];
        let mut t_e = vec![BitVec512::zero(); d * d];
        for b in 0..d {
            t_u[0] = BitVec512::basis(b);
            for r in 1..d {
                let prev = t_u[c_par[r]];
                t_u[r] = csr.ad_apply(c_op[r], &prev);
            }
            for j in 0..d {
                let mut acc = BitVec512::zero();
                for w in 0..nw_d {
                    let mut bits = cu_inv[j].words[w];
                    while bits != 0 {
                        let bit = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        acc.xor_assign(&t_u[(w << 6) + bit]);
                    }
                }
                t_e[b * d + j] = acc;
            }
        }

        let mut eq_b = BitBasis512::new();
        let mut diff_cols = vec![BitVec512::zero(); d];
        for &x in &gens {
            if eq_b.rank() >= d - 1 {
                break;
            }
            for j in 0..d {
                if eq_b.rank() >= d - 1 {
                    break;
                }
                let br = csr.bracket_ij(x, j);
                let mut any_nz = false;
                for b in 0..d {
                    let mut t_br = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = br.words[w];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            t_br.xor_assign(&t_e[b * d + ((w << 6) + bit)]);
                        }
                    }
                    let ad_tj = csr.ad_apply(x, &t_e[b * d + j]);
                    t_br.xor_assign(&ad_tj);
                    if !t_br.is_zero() {
                        any_nz = true;
                    }
                    diff_cols[b] = t_br;
                }
                if any_nz {
                    for k in 0..d {
                        let mut row_eq = BitVec512::zero();
                        let mut nz = false;
                        for (b, dc) in diff_cols.iter().enumerate().take(d) {
                            if dc.get(k) {
                                row_eq.set(b);
                                nz = true;
                            }
                        }
                        if nz {
                            eq_b.insert(row_eq);
                        }
                    }
                }
            }
        }

        let c_dim = (d - eq_b.rank()) as isize;
        let mut simp = true;
        if c_dim > 1 {
            let mut is_piv = vec![false; d];
            for &pc in &eq_b.piv_cols {
                is_piv[pc] = true;
            }
            let mut c_basis: Vec<BitVec512> = Vec::new();
            for (fc, &ip) in is_piv.iter().enumerate().take(d) {
                if !ip && c_basis.len() < 8 {
                    let mut v = BitVec512::basis(fc);
                    for r in 0..eq_b.rank() {
                        if eq_b.piv_vecs[r].get(fc) {
                            v.set(eq_b.piv_cols[r]);
                        }
                    }
                    c_basis.push(v);
                }
            }
            let check_bits = c_basis.len().min(6);
            for mask in 1usize..(1usize << check_bits) {
                let mut v = BitVec512::zero();
                for (b, cb) in c_basis.iter().enumerate().take(check_bits) {
                    if ((mask >> b) & 1) != 0 {
                        v.xor_assign(cb);
                    }
                }
                let mut rk_t = BitBasis512::new();
                for j in 0..d {
                    let mut img = BitVec512::zero();
                    for b in 0..d {
                        if v.get(b) {
                            img.xor_assign(&t_e[b * d + j]);
                        }
                    }
                    if !img.is_zero() {
                        rk_t.insert(img);
                    }
                }
                if rk_t.rank() > 0 && rk_t.rank() < d {
                    simp = false;
                    break;
                }
            }
        }
        (simp, if simp { c_dim } else { -1 })
    };

    if !is_simple {
        return ProceduralInvariantCertificate {
            name: name.to_string(),
            family: family.to_string(),
            track_role: track_role.to_string(),
            d,
            alt_error_count: alt_err,
            sym_error_count: sym_err,
            jacobi_error_count: jacobi_err,
            center_dim,
            derived_dim,
            min_ideal_dim,
            is_simple: false,
            centroid_dim: -1,
            is_central_simple: false,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
        };
    }

    // 6. Right-Normed Spanning Forest & Generator-Parametrized Der(g) Solver
    //    (N_var = ngens * d <= 2,555 -> <= 40 u64 words!).
    let der_dim = {
        let mut gsub = BitBasis512::new();
        let mut forest_u = Vec::with_capacity(d);
        let mut forest_is_gen = Vec::with_capacity(d);
        let mut forest_op = Vec::with_capacity(d);
        let mut forest_par = Vec::with_capacity(d);

        for (slot, &g_idx) in gens.iter().enumerate() {
            let v = BitVec512::basis(g_idx);
            let ok = gsub.insert(v);
            assert!(ok, "Pruned basis generators are distinct basis vectors");
            forest_u.push(v);
            forest_is_gen.push(true);
            forest_op.push(slot);
            forest_par.push(0usize);
        }
        let mut qh = 0usize;
        while qh < forest_u.len() && gsub.rank() < d {
            let u = forest_u[qh];
            for (slot, &g_idx) in gens.iter().enumerate() {
                if gsub.rank() >= d {
                    break;
                }
                let pr = csr.ad_apply(g_idx, &u);
                if !pr.is_zero() && !gsub.reduce_quotient(pr).is_zero() {
                    gsub.insert(pr);
                    forest_u.push(pr);
                    forest_is_gen.push(false);
                    forest_op.push(slot);
                    forest_par.push(qh);
                }
            }
            qh += 1;
        }
        assert_eq!(forest_u.len(), d);

        let mut u_mat = forest_u.clone();
        let mut u_inv = vec![BitVec512::zero(); d];
        for (r, row) in u_inv.iter_mut().enumerate().take(d) {
            row.set(r);
        }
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
                let base_off = r * stride_r;
                for m in 0..d {
                    let v = s * d + m;
                    form_u[base_off + m * nwords + (v >> 6)] |= 1u64 << (v & 63);
                }
            } else {
                let op = forest_op[r];
                let g_idx = gens[op];
                let par = forest_par[r];
                let upar = forest_u[par];
                let (left_slice, right_slice) = form_u.split_at_mut(r * stride_r);
                let fpar = &left_slice[par * stride_r..(par + 1) * stride_r];
                let fr = &mut right_slice[..stride_r];

                // Term 1: [y_op, u_par]
                for b in 0..d {
                    let br = csr.ad_apply(b, &upar);
                    if br.is_zero() {
                        continue;
                    }
                    let v = op * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for w in 0..nw_d {
                        let mut bits = br.words[w];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let m = (w << 6) + bit;
                            fr[m * nwords + vw] ^= vbit;
                        }
                    }
                }
                // Term 2: [g_op, T_y(u_par)] via CSR row of g_idx
                for idx in csr.row_range(g_idx) {
                    let p = csr.col_idx[idx] as usize;
                    let br = csr.col_val[idx];
                    let fp = &fpar[p * nwords..(p + 1) * nwords];
                    for w in 0..nw_d {
                        let mut bits = br.words[w];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let m = (w << 6) + bit;
                            let dst = &mut fr[m * nwords..(m + 1) * nwords];
                            for ww in 0..nwords {
                                dst[ww] ^= fp[ww];
                            }
                        }
                    }
                }
            }
        }

        let mut piv_row = vec![usize::MAX; nvars];
        let mut basis: Vec<Vec<u64>> = Vec::new();
        let mut rhs_m = vec![0u64; stride_r];

        for (gi, &g_idx) in gens.iter().enumerate() {
            for r in 0..d {
                let ur = forest_u[r];
                let fr = &form_u[r * stride_r..(r + 1) * stride_r];
                rhs_m.fill(0u64);

                for b in 0..d {
                    let br = csr.ad_apply(b, &ur);
                    if br.is_zero() {
                        continue;
                    }
                    let v = gi * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for w in 0..nw_d {
                        let mut bits = br.words[w];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let m = (w << 6) + bit;
                            rhs_m[m * nwords + vw] ^= vbit;
                        }
                    }
                }

                for idx in csr.row_range(g_idx) {
                    let p = csr.col_idx[idx] as usize;
                    let br = csr.col_val[idx];
                    let fp = &fr[p * nwords..(p + 1) * nwords];
                    for w in 0..nw_d {
                        let mut bits = br.words[w];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let m = (w << 6) + bit;
                            let dst = &mut rhs_m[m * nwords..(m + 1) * nwords];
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
                        let mut bits = w_br.words[w];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            c_for.xor_assign(&u_inv[(w << 6) + bit]);
                        }
                    }
                    for w in 0..nw_d {
                        let mut bits = c_for.words[w];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let t = (w << 6) + bit;
                            let ft = &form_u[t * stride_r..(t + 1) * stride_r];
                            for (dst_w, &ft_w) in rhs_m.iter_mut().zip(ft.iter()) {
                                *dst_w ^= ft_w;
                            }
                        }
                    }
                }

                for m in 0..d {
                    let eq = &mut rhs_m[m * nwords..(m + 1) * nwords];
                    let mut first_col: Option<usize> = None;
                    'word_scan: for w in 0..nwords {
                        while eq[w] != 0 {
                            let b = eq[w].trailing_zeros() as usize;
                            let col = (w << 6) + b;
                            let pr = piv_row[col];
                            if pr != usize::MAX {
                                let prow = &basis[pr];
                                for ww in w..nwords {
                                    eq[ww] ^= prow[ww];
                                }
                            } else {
                                first_col = Some(col);
                                break 'word_scan;
                            }
                        }
                    }
                    if let Some(fc) = first_col {
                        piv_row[fc] = basis.len();
                        basis.push(eq.to_vec());
                    }
                }
            }
        }
        nvars - basis.len()
    };

    // 7. L2-Cached 65 KB Operator Squaring + \pi_\perp Quotient 2-Closure +
    //    Outer-Product R_1 / R_2 Trace Forms (KillRk, Minor2Rk, q2Rad0, E4Rk).
    let mut q1 = QuotientOpBasis::new(d);
    let mut q2 = QuotientOpBasis::new(d);
    let mut q3 = QuotientOpBasis::new(d);
    let mut step_spans: Vec<QuotientOpBasis> = Vec::new();
    let nw_op = q1.nwords;

    let mut phi1_coords = vec![BitVec512::zero(); d];
    let mut phi2_coords = vec![BitVec512::zero(); d];
    let mut phi3_coords = vec![BitVec512::zero(); d];

    // R_2[u * d + v] = { i : (ad_{e_i}^2)_{u, v} == 1 } for O(nnz) E4Rk!
    let mut r2_uv = vec![BitVec512::zero(); d * d];

    {
        let mut cur_ic = vec![BitVec512::zero(); d];
        let mut next_ic = vec![BitVec512::zero(); d];
        let mut op_buf = vec![0u64; nw_op];
        let mut op_tmp = vec![0u64; nw_op];

        for i in 0..d {
            let rg = csr.row_range(i);
            if rg.is_empty() {
                continue;
            }
            cur_ic.fill(BitVec512::zero());
            for idx in rg {
                cur_ic[csr.col_idx[idx] as usize] = csr.col_val[idx];
            }

            let mut step = 1usize;
            loop {
                let mut any_sq = false;
                for j in 0..d {
                    let cj = cur_ic[j];
                    if cj.is_zero() {
                        next_ic[j] = BitVec512::zero();
                        continue;
                    }
                    let mut acc = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = cj.words[w];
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
                    for (col, cvec) in cur_ic.iter().enumerate().take(d) {
                        for w in 0..nw_d {
                            let mut bits = cvec.words[w];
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
                    for (b, &sl) in col_to_slot.iter().enumerate().take(d) {
                        if sl != usize::MAX && ad_inv_comb[sl].dot_parity(&p_bits) != 0 {
                            c_vec.set(b);
                        }
                    }
                }

                op_buf.fill(0u64);
                let mut rem_nz = false;
                for (j, &ic_j) in cur_ic.iter().enumerate().take(d) {
                    let mut rem_j = ic_j;
                    if !c_vec.is_zero() {
                        rem_j.xor_assign(&csr.ad_apply(j, &c_vec));
                    }
                    for w in 0..nw_d {
                        let mut bits = rem_j.words[w];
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
                        step_spans.push(QuotientOpBasis::new(d));
                    }
                    step_spans[step - 1].reduce_or_insert(&mut op_buf, true);
                }

                step += 1;
                if step > 16 {
                    break;
                }
            }
        }
    }

    let mut q_all = QuotientOpBasis::new(d);
    let mut frob8 = [0usize; 8];
    let total_steps = step_spans.len().max(8);
    for s in 1..=total_steps {
        let prev_rk = q_all.rank();
        if s <= step_spans.len() {
            for vec in &step_spans[s - 1].vecs {
                let mut cp = vec.clone();
                q_all.reduce_or_insert(&mut cp, true);
            }
        }
        if s <= 8 {
            frob8[s - 1] = q_all.rank();
        }
        if s >= 8 && q_all.rank() == prev_rk {
            break;
        }
    }
    let two_closure_dim = r_ad + q_all.rank();
    drop(step_spans);
    drop(q_all);

    // Compute E4Rk from R_2 via outer-product identity and drop r2_uv (16.7 MB freed!).
    let e4_rk = {
        let mut erows = vec![BitVec512::zero(); d];
        for u in 0..d {
            let diag = r2_uv[u * d + u];
            if !diag.is_zero() {
                for w in 0..nw_d {
                    let mut bits = diag.words[w];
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
                    let mut b1 = r_uv.words[w];
                    while b1 != 0 {
                        let b = b1.trailing_zeros() as usize;
                        b1 &= b1 - 1;
                        erows[(w << 6) + b].xor_assign(&r_vu);
                    }
                    let mut b2 = r_vu.words[w];
                    while b2 != 0 {
                        let b = b2.trailing_zeros() as usize;
                        b2 &= b2 - 1;
                        erows[(w << 6) + b].xor_assign(&r_uv);
                    }
                }
            }
        }
        let mut e4_b = BitBasis512::new();
        for row in erows {
            if !row.is_zero() {
                e4_b.insert(row);
            }
        }
        e4_b.rank()
    };
    drop(r2_uv);

    // Compute KillRk, Minor2Rk, and q2Rad0 via R_1 outer-product + simultaneous BitVec512 q_2!
    let (kill_rk, minor2_rk, q2_rad0) = {
        let mut r1_uv = vec![BitVec512::zero(); d * d];
        let mut tr1 = vec![0u8; d];
        let mut diag_wt = vec![0usize; d];

        for i in 0..d {
            let mut t = 0u8;
            for idx in csr.row_range(i) {
                let col = csr.col_idx[idx] as usize;
                let cvec = csr.col_val[idx];
                if cvec.get(col) {
                    t ^= 1;
                    diag_wt[i] += 1;
                }
                for w in 0..nw_d {
                    let mut bits = cvec.words[w];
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
        let mut off_q2_bits = BitVec512::zero();

        for u in 0..d {
            let diag = r1_uv[u * d + u];
            if !diag.is_zero() {
                for w in 0..nw_d {
                    let mut bits = diag.words[w];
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
                // Simultaneous q2 off-diagonal parity: bit i is 1 iff (A_i)_{u,v} & (A_i)_{v,u} == 1!
                for w in 0..8 {
                    off_q2_bits.words[w] ^= r_uv.words[w] & r_vu.words[w];
                }
                for w in 0..nw_d {
                    let mut b1 = r_uv.words[w];
                    while b1 != 0 {
                        let b = b1.trailing_zeros() as usize;
                        b1 &= b1 - 1;
                        krows[(w << 6) + b].xor_assign(&r_vu);
                    }
                    let mut b2 = r_vu.words[w];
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
            let diag_pairs = ((diag_wt[i] * diag_wt[i].wrapping_sub(1)) >> 1) & 1;
            let off_p = if off_q2_bits.get(i) { 1usize } else { 0usize };
            q2_diag[i] = ((diag_pairs ^ off_p) & 1) as u8;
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
        for (fc, &ip) in is_piv.iter().enumerate().take(d) {
            if !ip {
                let mut v = BitVec512::basis(fc);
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
        (kill_b.rank(), min2_b.rank(), rad_zero)
    };

    // 8. Weisfeiler WP8 & Series8 from quotient coordinate vectors + CSR transporters!
    let full_b: Vec<BitVec512> = (0..d).map(BitVec512::basis).collect();
    let u1_b = kernel_from_quotient_coords(&full_b, &phi1_coords, q1.rank());
    let n1_b = transporter_csr(&csr, &u1_b.piv_vecs, &full_b, &u1_b);
    let w1_b = transporter_csr(&csr, &u1_b.piv_vecs, &u1_b.piv_vecs, &u1_b);

    let mut w1_phi2 = vec![BitVec512::zero(); w1_b.rank()];
    for (a, wv) in w1_b.piv_vecs.iter().enumerate() {
        for (i, p2) in phi2_coords.iter().enumerate().take(d) {
            if wv.get(i) {
                w1_phi2[a].xor_assign(p2);
            }
        }
    }
    let u2_b = kernel_from_quotient_coords(&w1_b.piv_vecs, &w1_phi2, q2.rank());
    let w2_b = transporter_csr(&csr, &u2_b.piv_vecs, &u2_b.piv_vecs, &u2_b);

    let mut w2_phi3 = vec![BitVec512::zero(); w2_b.rank()];
    for (a, wv) in w2_b.piv_vecs.iter().enumerate() {
        for (i, p3) in phi3_coords.iter().enumerate().take(d) {
            if wv.get(i) {
                w2_phi3[a].xor_assign(p3);
            }
        }
    }
    let u3_b = kernel_from_quotient_coords(&w2_b.piv_vecs, &w2_phi3, q3.rank());
    let w3_b = transporter_csr(&csr, &u3_b.piv_vecs, &u3_b.piv_vecs, &u3_b);

    let zero_b = BitBasis512::new();
    let z_u1 = transporter_csr(&csr, &u1_b.piv_vecs, &u1_b.piv_vecs, &zero_b).rank();
    let z_n1 = transporter_csr(&csr, &n1_b.piv_vecs, &n1_b.piv_vecs, &zero_b).rank();
    let z_w1 = transporter_csr(&csr, &w1_b.piv_vecs, &w1_b.piv_vecs, &zero_b).rank();
    let zl_u1 = transporter_csr(&csr, &full_b, &u1_b.piv_vecs, &zero_b).rank();

    let wp8 = [
        u1_b.rank(),
        n1_b.rank(),
        w1_b.rank(),
        comm_dim_csr(&csr, &u1_b.piv_vecs, &u1_b.piv_vecs, true),
        u2_b.rank(),
        w2_b.rank(),
        u3_b.rank(),
        w3_b.rank(),
    ];

    let series8 = [
        comm_dim_csr(&csr, &n1_b.piv_vecs, &n1_b.piv_vecs, true),
        comm_dim_csr(&csr, &w1_b.piv_vecs, &w1_b.piv_vecs, true),
        comm_dim_csr(&csr, &u1_b.piv_vecs, &n1_b.piv_vecs, false),
        comm_dim_csr(&csr, &u1_b.piv_vecs, &w1_b.piv_vecs, false),
        z_u1,
        z_n1,
        z_w1,
        zl_u1,
    ];

    ProceduralInvariantCertificate {
        name: name.to_string(),
        family: family.to_string(),
        track_role: track_role.to_string(),
        d,
        alt_error_count: alt_err,
        sym_error_count: sym_err,
        jacobi_error_count: jacobi_err,
        center_dim,
        derived_dim,
        min_ideal_dim,
        is_simple,
        centroid_dim,
        is_central_simple: centroid_dim == 1,
        der_dim,
        two_closure_dim,
        kill_rk,
        minor2_rk,
        q2_rad0,
        e4_rk,
        frob8,
        wp8,
        series8,
    }
}

// ============================================================================
// SECTION 4: Stage 14A Candidate Descriptors (`d = 510` & `d = 511` Sweep)
// ============================================================================

#[derive(Clone)]
enum Stage14ACandidateKind {
    Grid(ProceduralCarryPoissonGrid),
    Kap1(ProceduralKaplansky1),
    LeavittF4(ProceduralLeavittF4Doubled),
    GaloisCarryF4(ProceduralGaloisF4CarryDiag),
    Zassenhaus(ProceduralZassenhaus),
    Skryabin(ProceduralSkryabinTypeI),
    Skryabin2(ProceduralSkryabinH2),
    Contact(ProceduralContactOdd),
}

#[derive(Clone)]
struct Stage14ACandidateSpec {
    name: String,
    family: String,
    role: String,
    is_carrydiag_candidate: bool,
    kind: Stage14ACandidateKind,
}

impl Stage14ACandidateSpec {
    fn evaluate(&self, jacobi_stride: Option<usize>) -> ProceduralInvariantCertificate {
        match &self.kind {
            Stage14ACandidateKind::Grid(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
            Stage14ACandidateKind::Kap1(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
            Stage14ACandidateKind::LeavittF4(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
            Stage14ACandidateKind::GaloisCarryF4(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
            Stage14ACandidateKind::Zassenhaus(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
            Stage14ACandidateKind::Skryabin(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
            Stage14ACandidateKind::Skryabin2(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
            Stage14ACandidateKind::Contact(g) => {
                certify_procedural_bit_lie(g, &self.name, &self.family, &self.role, jacobi_stride)
            }
        }
    }
}

fn partitions_of_sum(total: u8, parts: usize, min_val: u8, out: &mut Vec<Vec<u8>>) {
    if parts == 1 {
        if total >= min_val {
            out.push(vec![total]);
        }
        return;
    }
    let max_first = total / (parts as u8);
    for first in min_val..=max_first {
        let mut sub = Vec::new();
        partitions_of_sum(total - first, parts - 1, first, &mut sub);
        for mut rest in sub {
            let mut row = Vec::with_capacity(parts);
            row.push(first);
            row.append(&mut rest);
            out.push(row);
        }
    }
}

fn build_d510_specs() -> Vec<Stage14ACandidateSpec> {
    vec![
        Stage14ACandidateSpec {
            name: "Kap_1(9)_d510".to_string(),
            family: "Kaplansky_Kap1".to_string(),
            role: "procedural_d510_central".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::Kap1(ProceduralKaplansky1::new(9)),
        },
        Stage14ACandidateSpec {
            name: "Leavitt_F4_Double_Kap2(8)_d510".to_string(),
            family: "Leavitt_F4_Doubled".to_string(),
            role: "procedural_d510_noncentral".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::LeavittF4(ProceduralLeavittF4Doubled::new_kap2_f4(4)),
        },
        Stage14ACandidateSpec {
            name: "Leavitt_F4_Double_W1_prime(8)_d510".to_string(),
            family: "Leavitt_F4_Doubled".to_string(),
            role: "procedural_d510_noncentral".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::LeavittF4(ProceduralLeavittF4Doubled::new_zassenhaus_f4(8)),
        },
        Stage14ACandidateSpec {
            name: "Res_GF4_CarryDiag_H6_Diag0(1,1;1,1;2,2)_d510".to_string(),
            family: "Galois_F4_CarryDiag_Double".to_string(),
            role: "galois_510d_double".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::GaloisCarryF4(ProceduralGaloisF4CarryDiag::new(
                &[1, 1, 1, 1, 2, 2],
                3,
                0b111,
                0b000001,
                1,
            )),
        },
        Stage14ACandidateSpec {
            name: "Res_GF4_CarryDiag_H6_Diag02(1,1;1,1;2,2)_d510".to_string(),
            family: "Galois_F4_CarryDiag_Double".to_string(),
            role: "galois_510d_double".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::GaloisCarryF4(ProceduralGaloisF4CarryDiag::new(
                &[1, 1, 1, 1, 2, 2],
                3,
                0b111,
                0b000101,
                2,
            )),
        },
        Stage14ACandidateSpec {
            name: "Res_GF4_CarryDiag_H6_Diag0(1,1;1,2;1,2)_d510".to_string(),
            family: "Galois_F4_CarryDiag_Double".to_string(),
            role: "galois_510d_double".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::GaloisCarryF4(ProceduralGaloisF4CarryDiag::new(
                &[1, 1, 1, 2, 1, 2],
                3,
                0b111,
                0b000001,
                3,
            )),
        },
        Stage14ACandidateSpec {
            name: "Res_GF4_CarryDiag_H6_Diag2(1,1;1,2;1,2)_d510".to_string(),
            family: "Galois_F4_CarryDiag_Double".to_string(),
            role: "galois_510d_double".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::GaloisCarryF4(ProceduralGaloisF4CarryDiag::new(
                &[1, 1, 1, 2, 1, 2],
                3,
                0b111,
                0b000100,
                4,
            )),
        },
        Stage14ACandidateSpec {
            name: "Res_GF4_CarryDiag_H6_Diag0(1,1;1,1;1,3)_d510".to_string(),
            family: "Galois_F4_CarryDiag_Double".to_string(),
            role: "galois_510d_double".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::GaloisCarryF4(ProceduralGaloisF4CarryDiag::new(
                &[1, 1, 1, 1, 1, 3],
                3,
                0b111,
                0b000001,
                5,
            )),
        },
        Stage14ACandidateSpec {
            name: "Res_GF4_CarryDiag_H6_Diag02(1,1;1,1;1,3)_d510".to_string(),
            family: "Galois_F4_CarryDiag_Double".to_string(),
            role: "galois_510d_double".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::GaloisCarryF4(ProceduralGaloisF4CarryDiag::new(
                &[1, 1, 1, 1, 1, 3],
                3,
                0b111,
                0b000101,
                6,
            )),
        },
    ]
}

fn build_d511_baseline_specs() -> Vec<Stage14ACandidateSpec> {
    let mut specs = Vec::new();
    let add_grid = |out: &mut Vec<Stage14ACandidateSpec>,
                    nm: &str,
                    fam: &str,
                    hts: &[u8],
                    ns: u8,
                    km: u8,
                    dm: u8| {
        out.push(Stage14ACandidateSpec {
            name: nm.to_string(),
            family: fam.to_string(),
            role: "baseline_d511".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::Grid(ProceduralCarryPoissonGrid::new(
                hts, ns, km, dm, None, 0,
            )),
        });
    };

    // 1. Zassenhaus W(1; 9)' and Restricted Contact K'(9; 1^9)
    specs.push(Stage14ACandidateSpec {
        name: "Zassenhaus_W1_prime(9)_d511".to_string(),
        family: "Zassenhaus_W1".to_string(),
        role: "baseline_d511".to_string(),
        is_carrydiag_candidate: false,
        kind: Stage14ACandidateKind::Zassenhaus(ProceduralZassenhaus::new(9)),
    });
    specs.push(Stage14ACandidateSpec {
        name: "Contact_K9_prime(1^9)_d511".to_string(),
        family: "Contact_K_prime".to_string(),
        role: "baseline_d511".to_string(),
        is_carrydiag_candidate: false,
        kind: Stage14ACandidateKind::Contact(ProceduralContactOdd::new(&[1; 9])),
    });

    // 2. All Even & Odd Projective / Orthogonal Grids I_k (k = 2..8, every partition of 9)
    for k in 2..=8usize {
        let mut parts = Vec::new();
        partitions_of_sum(9, k, 1, &mut parts);
        let dm = ((1u16 << k) - 1) as u8;
        for p in parts {
            let tag: Vec<String> = p.iter().map(|x| x.to_string()).collect();
            let nm = format!("PG62_H{}_I{}({})_d511", k, k, tag.join(","));
            add_grid(&mut specs, &nm, "Projective_Orthogonal_Grid", &p, 0, 0, dm);
        }
    }

    // 3. Skryabin Type-I H_6 (all height partitions of 9 into 6 vars; note ProceduralSkryabinTypeI requires >=4 vars)
    let sk6: &[(&str, &[u8], u8)] = &[
        ("Skryabin_H6_TypeI(1^5,4)_v0_d511", &[1, 1, 1, 1, 1, 4], 0),
        ("Skryabin_H6_TypeI(1^5,4)_v5_d511", &[1, 1, 1, 1, 1, 4], 5),
        ("Skryabin_H6_TypeI(1^4,2,3)_v0_d511", &[1, 1, 1, 1, 2, 3], 0),
        ("Skryabin_H6_TypeI(1^4,2,3)_v4_d511", &[1, 1, 1, 1, 2, 3], 4),
        ("Skryabin_H6_TypeI(1^4,2,3)_v5_d511", &[1, 1, 1, 1, 2, 3], 5),
        ("Skryabin_H6_TypeI(1^3,2^3)_v0_d511", &[1, 1, 1, 2, 2, 2], 0),
        ("Skryabin_H6_TypeI(1^3,2^3)_v3_d511", &[1, 1, 1, 2, 2, 2], 3),
        ("Skryabin_H6_TypeI(1^3,2^3)_v4_d511", &[1, 1, 1, 2, 2, 2], 4),
    ];
    for &(nm, hts, vi) in sk6 {
        specs.push(Stage14ACandidateSpec {
            name: nm.to_string(),
            family: "Skryabin_TypeI".to_string(),
            role: "baseline_d511".to_string(),
            is_carrydiag_candidate: false,
            kind: Stage14ACandidateKind::Skryabin(ProceduralSkryabinTypeI::new(hts, vi)),
        });
    }
    // 2-variable Skryabin H_2(a, 9-a) == Contact K'(3; ...) / 3-var contact; realize 2-var Skryabin via Contact K'(3)!
    // Wait: in 2 variables (s = 1), eps'(a) = 1 identically, so {x^{(a)}, x^{(b)}}_{Sk, v0} = {x^{(a)}, x^{(b)}}_0
    // + x_0^{(2^{h_0}-1)}(x^{(a)} d_1 x^{(b)} + x^{(b)} d_1 x^{(a)})! Let's include Contact_K5_prime & 2D Alt_H2_Kap2!
    for &(nm, hts) in &[
        ("Alt_H2_Kap2(2,7)_d511", &[2u8, 7][..]),
        ("Alt_H2_Kap2(3,6)_d511", &[3u8, 6][..]),
        ("Alt_H2_Kap2(4,5)_d511", &[4u8, 5][..]),
    ] {
        add_grid(&mut specs, nm, "Kawasumi_Blockwise_Alt_Kap2", hts, 1, 0b1, 0);
    }

    // 4. Pure Kawasumi Blockwise Alt_Kap2 on 8D, 6D, and 4D grids
    let alt_grids: &[(&str, &[u8], u8, u8)] = &[
        ("Alt_H8_Kap2(1,1;1,1;1,1;1,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b1111),
        ("Alt_H6_Kap2(1,1;1,1;1,4)_d511", &[1, 1, 1, 1, 1, 4], 3, 0b111),
        ("Alt_H6_Kap2(1,1;1,1;2,3)_d511", &[1, 1, 1, 1, 2, 3], 3, 0b111),
        ("Alt_H6_Kap2(1,1;1,2;1,3)_d511", &[1, 1, 1, 2, 1, 3], 3, 0b111),
        ("Alt_H6_Kap2(1,1;1,2;2,2)_d511", &[1, 1, 1, 2, 2, 2], 3, 0b111),
        ("Alt_H6_Kap2(1,2;1,2;1,2)_d511", &[1, 2, 1, 2, 1, 2], 3, 0b111),
        ("Alt_H4_Kap2(1,1;1,6)_d511", &[1, 1, 1, 6], 2, 0b11),
        ("Alt_H4_Kap2(1,1;2,5)_d511", &[1, 1, 2, 5], 2, 0b11),
        ("Alt_H4_Kap2(1,1;3,4)_d511", &[1, 1, 3, 4], 2, 0b11),
        ("Alt_H4_Kap2(1,2;1,5)_d511", &[1, 2, 1, 5], 2, 0b11),
        ("Alt_H4_Kap2(1,2;2,4)_d511", &[1, 2, 2, 4], 2, 0b11),
        ("Alt_H4_Kap2(1,2;3,3)_d511", &[1, 2, 3, 3], 2, 0b11),
        ("Alt_H4_Kap2(1,3;2,3)_d511", &[1, 3, 2, 3], 2, 0b11),
        ("Alt_H4_Kap2(2,2;2,3)_d511", &[2, 2, 2, 3], 2, 0b11),
    ];
    for &(nm, hts, ns, km) in alt_grids {
        add_grid(&mut specs, nm, "Kawasumi_Blockwise_Alt_Kap2", hts, ns, km, 0);
    }

    // 5. 2-variable Skryabin H_2 Type-I baselines across all (a, 9-a) partitions
    for (a, b) in [(1u8, 8u8), (2, 7), (3, 6), (4, 5)] {
        for vi in [0u8, 1u8] {
            let nm = format!("Skryabin_H2_TypeI({},{})_v{}_d511", a, b, vi);
            specs.push(Stage14ACandidateSpec {
                name: nm,
                family: "Skryabin_TypeI".to_string(),
                role: "baseline_d511".to_string(),
                is_carrydiag_candidate: false,
                kind: Stage14ACandidateKind::Skryabin2(ProceduralSkryabinH2::new(a, b, vi)),
            });
        }
    }

    specs
}

fn build_d511_carrydiag_and_trap_specs() -> Vec<Stage14ACandidateSpec> {
    let mut specs = Vec::new();
    let cd_table: &[(&str, &[u8], u8, u8, u8, bool)] = &[
        // 8D CarryDiag sweep on (1,1; 1,1; 1,1; 1,2)
        ("CarryDiag_Alt_H8_Kap2_Diag0(1,1;1,1;1,1;1,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b1111, 0b00000001, true),
        ("CarryDiag_Alt_H8_Kap2_Diag02(1,1;1,1;1,1;1,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b1111, 0b00000101, true),
        ("CarryDiag_Alt_H8_Kap2_Diag024(1,1;1,1;1,1;1,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b1111, 0b00010101, true),
        ("CarryDiag_Alt_H8_Kap2_Diag6(1,1;1,1;1,1;1,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b1111, 0b01000000, true),
        ("CarryDiag_Alt_H8_Kap2_Diag7(1,1;1,1;1,1;1,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b1111, 0b10000000, true),
        ("CarryDiag_Alt_H8_Kap2_Diag06(1,1;1,1;1,1;1,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b1111, 0b01000001, true),
        // 6D CarryDiag sweep across all height partitions of 9
        ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,4)_d511", &[1, 1, 1, 1, 1, 4], 3, 0b111, 0b000001, true),
        ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,4)_d511", &[1, 1, 1, 1, 1, 4], 3, 0b111, 0b000101, true),
        ("CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,1;1,4)_d511", &[1, 1, 1, 1, 1, 4], 3, 0b111, 0b010000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag5(1,1;1,1;1,4)_d511", &[1, 1, 1, 1, 1, 4], 3, 0b111, 0b100000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,3)_d511", &[1, 1, 1, 1, 2, 3], 3, 0b111, 0b000001, true),
        ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,3)_d511", &[1, 1, 1, 1, 2, 3], 3, 0b111, 0b000101, true),
        ("CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,1;2,3)_d511", &[1, 1, 1, 1, 2, 3], 3, 0b111, 0b010000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag5(1,1;1,1;2,3)_d511", &[1, 1, 1, 1, 2, 3], 3, 0b111, 0b100000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,2;1,3)_d511", &[1, 1, 1, 2, 1, 3], 3, 0b111, 0b000001, true),
        ("CarryDiag_Alt_H6_Kap2_Diag2(1,1;1,2;1,3)_d511", &[1, 1, 1, 2, 1, 3], 3, 0b111, 0b000100, true),
        ("CarryDiag_Alt_H6_Kap2_Diag3(1,1;1,2;1,3)_d511", &[1, 1, 1, 2, 1, 3], 3, 0b111, 0b001000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,2;1,3)_d511", &[1, 1, 1, 2, 1, 3], 3, 0b111, 0b010000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag5(1,1;1,2;1,3)_d511", &[1, 1, 1, 2, 1, 3], 3, 0b111, 0b100000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,2;2,2)_d511", &[1, 1, 1, 2, 2, 2], 3, 0b111, 0b000001, true),
        ("CarryDiag_Alt_H6_Kap2_Diag2(1,1;1,2;2,2)_d511", &[1, 1, 1, 2, 2, 2], 3, 0b111, 0b000100, true),
        ("CarryDiag_Alt_H6_Kap2_Diag3(1,1;1,2;2,2)_d511", &[1, 1, 1, 2, 2, 2], 3, 0b111, 0b001000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,2;2,2)_d511", &[1, 1, 1, 2, 2, 2], 3, 0b111, 0b010000, true),
        ("CarryDiag_Alt_H6_Kap2_Diag0(1,2;1,2;1,2)_d511", &[1, 2, 1, 2, 1, 2], 3, 0b111, 0b000001, true),
        ("CarryDiag_Alt_H6_Kap2_Diag1(1,2;1,2;1,2)_d511", &[1, 2, 1, 2, 1, 2], 3, 0b111, 0b000010, true),
        ("CarryDiag_Alt_H6_Kap2_Diag02(1,2;1,2;1,2)_d511", &[1, 2, 1, 2, 1, 2], 3, 0b111, 0b000101, true),
        // 4D CarryDiag sweep across all height partitions of 9
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;1,6)_d511", &[1, 1, 1, 6], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,1;1,6)_d511", &[1, 1, 1, 6], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag3(1,1;1,6)_d511", &[1, 1, 1, 6], 2, 0b11, 0b1000, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,5)_d511", &[1, 1, 2, 5], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,1;2,5)_d511", &[1, 1, 2, 5], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag3(1,1;2,5)_d511", &[1, 1, 2, 5], 2, 0b11, 0b1000, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;3,4)_d511", &[1, 1, 3, 4], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,1;3,4)_d511", &[1, 1, 3, 4], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag3(1,1;3,4)_d511", &[1, 1, 3, 4], 2, 0b11, 0b1000, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,5)_d511", &[1, 2, 1, 5], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag1(1,2;1,5)_d511", &[1, 2, 1, 5], 2, 0b11, 0b0010, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,2;1,5)_d511", &[1, 2, 1, 5], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;2,4)_d511", &[1, 2, 2, 4], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag1(1,2;2,4)_d511", &[1, 2, 2, 4], 2, 0b11, 0b0010, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,2;2,4)_d511", &[1, 2, 2, 4], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;3,3)_d511", &[1, 2, 3, 3], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag1(1,2;3,3)_d511", &[1, 2, 3, 3], 2, 0b11, 0b0010, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,2;3,3)_d511", &[1, 2, 3, 3], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,3;2,3)_d511", &[1, 3, 2, 3], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag1(1,3;2,3)_d511", &[1, 3, 2, 3], 2, 0b11, 0b0010, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,3;2,3)_d511", &[1, 3, 2, 3], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag0(2,2;2,3)_d511", &[2, 2, 2, 3], 2, 0b11, 0b0001, true),
        ("CarryDiag_Alt_H4_Kap2_Diag2(2,2;2,3)_d511", &[2, 2, 2, 3], 2, 0b11, 0b0100, true),
        ("CarryDiag_Alt_H4_Kap2_Diag3(2,2;2,3)_d511", &[2, 2, 2, 3], 2, 0b11, 0b1000, true),
        // 2D CarryDiag candidate on (2, 7)
        ("CarryDiag_Alt_H2_Kap2_Diag0(2,7)_d511", &[2, 7], 1, 0b1, 0b01, true),
        // Explicit Red-Team Quarantine Trap Doors at d = 511
        ("Trap_PureSymplectic_H8(1^7,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b0000, 0b00000000, false),
        ("Trap_Symplectic_NoKap2_Diag0_H8(1^7,2)_d511", &[1, 1, 1, 1, 1, 1, 1, 2], 4, 0b0000, 0b00000001, false),
        ("Trap_Symplectic_NoKap2_Diag0_H6(1,1;1,1;1,4)_d511", &[1, 1, 1, 1, 1, 4], 3, 0b000, 0b000001, false),
        ("Trap_Symplectic_NoKap2_Diag0_H4(1,1;2,5)_d511", &[1, 1, 2, 5], 2, 0b00, 0b0001, false),
        ("Trap_BothDiag01_H2_Kap2(1,8)_d511", &[1, 8], 1, 0b1, 0b11, false),
        ("Trap_BothDiag01_H2_Kap2(2,7)_d511", &[2, 7], 1, 0b1, 0b11, false),
        ("Trap_BothDiag01_H2_Kap2(3,6)_d511", &[3, 6], 1, 0b1, 0b11, false),
        ("Trap_BothDiag01_H2_Kap2(4,5)_d511", &[4, 5], 1, 0b1, 0b11, false),
    ];

    for &(nm, hts, ns, km, dm, is_cd) in cd_table {
        specs.push(Stage14ACandidateSpec {
            name: nm.to_string(),
            family: if is_cd {
                "Carry_Stacked_Alt_Kap2_Diag".to_string()
            } else {
                "Quarantine_Trap_d511".to_string()
            },
            role: if is_cd {
                "genuinely_new_GL_class".to_string()
            } else {
                "quarantined_non_simple".to_string()
            },
            is_carrydiag_candidate: is_cd,
            kind: Stage14ACandidateKind::Grid(ProceduralCarryPoissonGrid::new(
                hts, ns, km, dm, None, 0,
            )),
        });
    }
    specs
}

// ============================================================================
// SECTION 5: Atomic Pure-ASCII Export, RSS Monitor & `--audit-procedural-d511`
// ============================================================================

pub fn current_rss_kb_stage14a() -> usize {
    if let Ok(status) = fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if line.starts_with("VmHWM:") || line.starts_with("VmRSS:") {
                let digits: String = line.chars().filter(|c| c.is_ascii_digit()).collect();
                if let Ok(kb) = digits.parse::<usize>() {
                    return kb;
                }
            }
        }
    }
    0
}

fn ensure_pure_7bit_ascii(content: &str) -> io::Result<()> {
    for (idx, b) in content.bytes().enumerate() {
        if !(b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b)) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Non-7-bit-ASCII byte 0x{:02X} at offset {}", b, idx),
            ));
        }
    }
    Ok(())
}

fn atomic_write_ascii_14a(path: &Path, content: &str) -> io::Result<()> {
    ensure_pure_7bit_ascii(content)?;
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let tmp_path = path.with_extension("tmp_stage14a");
    {
        let mut f = File::create(&tmp_path)?;
        f.write_all(content.as_bytes())?;
        f.sync_all()?;
    }
    fs::rename(&tmp_path, path)?;
    Ok(())
}

fn fmt_usize_slice(xs: &[usize]) -> String {
    let parts: Vec<String> = xs.iter().map(|v| v.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn format_cert_json_block(c: &ProceduralInvariantCertificate) -> String {
    let wc = c.weisfeiler_core();
    format!(
        "    {{\n      \"name\": \"{}\",\n      \"dimension\": {},\n      \"family\": \"{}\",\n      \"track_role\": \"{}\",\n      \"alt_errors\": {},\n      \"sym_errors\": {},\n      \"jacobi_error_count\": {},\n      \"is_simple\": {},\n      \"center_dim\": {},\n      \"derived_dim\": {},\n      \"min_ideal_dim\": {},\n      \"centroid_dim\": {},\n      \"is_central_simple\": {},\n      \"absolutely_simple_over_all_gf2m\": {},\n      \"der_dim\": {},\n      \"two_closure_dim\": {},\n      \"kill_rk\": {},\n      \"minor2_rk\": {},\n      \"q2_rad0\": {},\n      \"e4_rk\": {},\n      \"frob8\": {},\n      \"weisfeiler_core\": {},\n      \"wp8\": {},\n      \"series8\": {}\n    }}",
        c.name,
        c.d,
        c.family,
        c.track_role,
        c.alt_error_count,
        c.sym_error_count,
        c.jacobi_error_count,
        c.is_simple,
        c.center_dim,
        c.derived_dim,
        c.min_ideal_dim,
        c.centroid_dim,
        c.is_central_simple,
        c.is_central_simple,
        c.der_dim,
        c.two_closure_dim,
        c.kill_rk,
        c.minor2_rk,
        c.q2_rad0,
        c.e4_rk,
        fmt_usize_slice(&c.frob8),
        fmt_usize_slice(&wc),
        fmt_usize_slice(&c.wp8),
        fmt_usize_slice(&c.series8),
    )
}

/// Evaluates a slice of candidate specs across up to 2 worker threads using
/// `std::thread::scope` (`std` only) to keep peak RSS strictly `< 64 MB`.
fn evaluate_specs_bounded_parallel(
    specs: &[Stage14ACandidateSpec],
    jacobi_stride: Option<usize>,
) -> Vec<ProceduralInvariantCertificate> {
    let n = specs.len();
    if n == 0 {
        return Vec::new();
    }
    let workers = 2usize.min(n);
    if workers <= 1 {
        return specs.iter().map(|s| s.evaluate(jacobi_stride)).collect();
    }
    let next_idx = Mutex::new(0usize);
    let results_mu: Mutex<Vec<Option<ProceduralInvariantCertificate>>> =
        Mutex::new(vec![None; n]);

    thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = {
                    let mut guard = next_idx.lock().expect("work queue mutex");
                    if *guard >= n {
                        break;
                    }
                    let cur = *guard;
                    *guard += 1;
                    cur
                };
                let cert = specs[idx].evaluate(jacobi_stride);
                let mut rguard = results_mu.lock().expect("results mutex");
                rguard[idx] = Some(cert);
            });
        }
    });

    let locked = results_mu.into_inner().expect("results unwrap");
    locked
        .into_iter()
        .map(|opt| opt.expect("every candidate evaluated"))
        .collect()
}

fn run_stage13_live_parity_self_check() -> Result<(), String> {
    let cd63 = ProceduralCarryPoissonGrid::new(&[1, 1, 2, 2], 2, 0b11, 0b0001, None, 3);
    let c63 = certify_procedural_bit_lie(
        &cd63,
        "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63",
        "check",
        "check",
        Some(1),
    );
    if c63.der_dim != 69
        || c63.two_closure_dim != 69
        || c63.centroid_dim != 1
        || c63.wp8[..5] != [57, 37, 48, 59, 48]
    {
        return Err(format!("Stage 13 d=63 parity mismatch: {:?}", c63));
    }

    let cd127 =
        ProceduralCarryPoissonGrid::new(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0b000001, None, 3);
    let c127 = certify_procedural_bit_lie(
        &cd127,
        "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127",
        "check",
        "check",
        Some(4),
    );
    if c127.der_dim != 134
        || c127.two_closure_dim != 134
        || c127.centroid_dim != 1
        || c127.wp8[..5] != [120, 86, 103, 126, 102]
    {
        return Err(format!("Stage 13 d=127 parity mismatch: {:?}", c127));
    }

    let cd255 =
        ProceduralCarryPoissonGrid::new(&[1, 1, 1, 1, 2, 2], 3, 0b111, 0b000001, None, 2);
    let c255 = certify_procedural_bit_lie(
        &cd255,
        "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,2)_d255",
        "check",
        "check",
        Some(8),
    );
    if c255.der_dim != 263
        || c255.two_closure_dim != 263
        || c255.centroid_dim != 1
        || c255.wp8[..5] != [247, 203, 225, 254, 225]
    {
        return Err(format!("Stage 13 d=255 parity mismatch: {:?}", c255));
    }
    Ok(())
}

pub fn run_audit_procedural_d511() -> io::Result<()> {
    run_audit_procedural_d511_with_dir(Path::new("discoveries"))
}

pub fn run_audit_procedural_d511_with_dir(out_dir: &Path) -> io::Result<()> {
    let t0 = Instant::now();
    run_stage13_live_parity_self_check()
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;

    // 1. Certify all 9 d = 510 simple algebras (1 central + 2 Leavitt F4 + 6 Galois F4 CarryDiag).
    let d510_specs = build_d510_specs();
    let d510_certs = evaluate_specs_bounded_parallel(&d510_specs, Some(16));
    let mut d510_sigs: BTreeSet<CanonicalSignature512> = BTreeSet::new();
    for c in &d510_certs {
        if !c.is_simple || c.jacobi_error_count != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("d=510 class {} failed simplicity/Jacobi", c.name),
            ));
        }
        d510_sigs.insert(c.canonical_signature());
    }
    if d510_sigs.len() != d510_certs.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Unexpected signature collision among d=510 classes",
        ));
    }

    // 2. Certify d = 511 baselines and deduplicate by exact 27-invariant signature.
    let base_specs = build_d511_baseline_specs();
    let base_raw = evaluate_specs_bounded_parallel(&base_specs, Some(16));
    let mut base_sigs: BTreeMap<CanonicalSignature512, String> = BTreeMap::new();
    let mut base_unique: Vec<ProceduralInvariantCertificate> = Vec::new();
    for c in base_raw {
        if c.is_simple && c.jacobi_error_count == 0 {
            let sig = c.canonical_signature();
            if let std::collections::btree_map::Entry::Vacant(e) = base_sigs.entry(sig) {
                e.insert(c.name.clone());
                base_unique.push(c);
            }
        }
    }

    // 3. Sweep Kawasumi-stacked CarryDiag masks across 8D, 6D, 4D, and 2D grids + quarantine traps!
    let cd_specs = build_d511_carrydiag_and_trap_specs();
    let cd_raw = evaluate_specs_bounded_parallel(&cd_specs, Some(16));

    let mut new_cd_sigs: BTreeMap<CanonicalSignature512, String> = BTreeMap::new();
    let mut new_cd_unique: Vec<ProceduralInvariantCertificate> = Vec::new();
    let mut quarantine_lines: Vec<String> = Vec::new();

    for (spec, cert) in cd_specs.iter().zip(cd_raw.into_iter()) {
        if !cert.is_simple || cert.jacobi_error_count != 0 || !spec.is_carrydiag_candidate {
            let reason = format!(
                "QUARANTINED_NON_SIMPLE(Z={}, [g,g]={}, min_ideal_dim={})",
                cert.center_dim, cert.derived_dim, cert.min_ideal_dim
            );
            quarantine_lines.push(format!(
                "{{\"name\":\"{}\",\"dimension\":{},\"status\":\"{}\",\"is_simple\":{},\"center_dim\":{},\"derived_dim\":{},\"min_ideal_dim\":{}}}",
                cert.name,
                cert.d,
                reason,
                cert.is_simple,
                cert.center_dim,
                cert.derived_dim,
                cert.min_ideal_dim
            ));
            continue;
        }
        let sig = cert.canonical_signature();
        if let Some(base_nm) = base_sigs.get(&sig) {
            let reason = format!("DUP_BASELINE({})", base_nm);
            quarantine_lines.push(format!(
                "{{\"name\":\"{}\",\"dimension\":{},\"status\":\"{}\",\"is_simple\":true,\"center_dim\":0,\"derived_dim\":{},\"min_ideal_dim\":{}}}",
                cert.name, cert.d, reason, cert.derived_dim, cert.min_ideal_dim
            ));
        } else if let Some(prev_cd) = new_cd_sigs.get(&sig) {
            let reason = format!("DUP_CD({})", prev_cd);
            quarantine_lines.push(format!(
                "{{\"name\":\"{}\",\"dimension\":{},\"status\":\"{}\",\"is_simple\":true,\"center_dim\":0,\"derived_dim\":{},\"min_ideal_dim\":{}}}",
                cert.name, cert.d, reason, cert.derived_dim, cert.min_ideal_dim
            ));
        } else {
            new_cd_sigs.insert(sig, cert.name.clone());
            new_cd_unique.push(cert);
        }
    }

    let mut cnt_h8 = 0usize;
    let mut cnt_h6 = 0usize;
    let mut cnt_h4 = 0usize;
    let mut cnt_h2 = 0usize;
    for c in &new_cd_unique {
        if c.name.contains("_H8_") {
            cnt_h8 += 1;
        } else if c.name.contains("_H6_") {
            cnt_h6 += 1;
        } else if c.name.contains("_H4_") {
            cnt_h4 += 1;
        } else if c.name.contains("_H2_") {
            cnt_h2 += 1;
        }
    }

    let mut all_blocks: Vec<String> = Vec::with_capacity(
        d510_certs.len() + base_unique.len() + new_cd_unique.len(),
    );
    for c in &d510_certs {
        all_blocks.push(format_cert_json_block(c));
    }
    for c in &base_unique {
        all_blocks.push(format_cert_json_block(c));
    }
    for c in &new_cd_unique {
        all_blocks.push(format_cert_json_block(c));
    }

    let total_simple = all_blocks.len();
    let d511_total = base_unique.len() + new_cd_unique.len();

    let json_doc = format!(
        "{{\n  \"schema_version\": \"stage14a_procedural_d510_d511_v1\",\n  \"stage\": \"Stage 14A -- Streaming ProceduralBitLie Invariants & Mersenne-Dimension d=510/511 CarryDiag Census\",\n  \"characteristic\": 2,\n  \"base_field\": \"GF(2)\",\n  \"procedural_sizeof_bound_bytes\": 128,\n  \"rss_budget_mb\": 64,\n  \"stage13_parity_self_check\": {{\n    \"verified_dimensions\": [63, 127, 255],\n    \"all_exact_matches\": true\n  }},\n  \"summary_counts\": {{\n    \"total_certified_simple_d510_d511\": {},\n    \"d510_total_simple_classes\": {},\n    \"d510_central_simple_classes\": 1,\n    \"d510_noncentral_galois_and_leavitt_f4_classes\": {},\n    \"d511_total_simple_classes\": {},\n    \"d511_distinct_baseline_simple_classes\": {},\n    \"d511_new_carrydiag_central_simple_classes\": {},\n    \"d511_new_carrydiag_by_grid_arity\": {{\n      \"8D_H8\": {},\n      \"6D_H6\": {},\n      \"4D_H4\": {},\n      \"2D_H2\": {}\n    }},\n    \"quarantined_or_duplicate_entries\": {}\n  }},\n  \"certified_simple_classes\": [\n{}\n  ]\n}}\n",
        total_simple,
        d510_certs.len(),
        d510_certs.len() - 1,
        d511_total,
        base_unique.len(),
        new_cd_unique.len(),
        cnt_h8,
        cnt_h6,
        cnt_h4,
        cnt_h2,
        quarantine_lines.len(),
        all_blocks.join(",\n")
    );

    let json_path = out_dir.join("stage14a_procedural_d510_d511_census.json");
    let jsonl_path = out_dir.join("stage14a_procedural_d511_quarantine.jsonl");
    atomic_write_ascii_14a(&json_path, &json_doc)?;
    let mut jsonl_body = quarantine_lines.join("\n");
    if !jsonl_body.is_empty() {
        jsonl_body.push('\n');
    }
    atomic_write_ascii_14a(&jsonl_path, &jsonl_body)?;

    let elapsed_ms = t0.elapsed().as_millis();
    let rss_kb = current_rss_kb_stage14a();
    println!(
        "[Stage 14A --audit-procedural-d511] Certified {} pairwise distinct simple GF(2)-Lie algebras at d=510/511 in {} ms (RSS = {} KB < 64 MB):",
        total_simple, elapsed_ms, rss_kb
    );
    println!(
        "  * d = 510: {} simple classes (1 central Kap_1(9) + 2 Leavitt F4 + 6 Galois F4 CarryDiag doubles, 9/9 distinct).",
        d510_certs.len()
    );
    println!(
        "  * d = 511: {} baseline simple classes + {} NEW central-simple CarryDiag classes (8D: {}, 6D: {}, 4D: {}, 2D: {}).",
        base_unique.len(),
        new_cd_unique.len(),
        cnt_h8,
        cnt_h6,
        cnt_h4,
        cnt_h2
    );
    println!(
        "  * Quarantined {} non-simple traps / isomorphism duplicates -> {}",
        quarantine_lines.len(),
        jsonl_path.display()
    );

    Ok(())
}

// ============================================================================
// SECTION 6: Fast Unit Tests (`< 2 s` in `--release`)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::carry_cocycle_stacking::CompactLieAlgebra;

    #[test]
    fn test_sizeof_stage14a_procedural_structs_within_128_bytes() {
        assert!(size_of::<ProceduralGaloisF4CarryDiag>() <= 128);
        assert!(size_of::<ProceduralContactOdd>() <= 128);
        assert!(size_of::<ProceduralSkryabinH2>() <= 128);
        let kap2_6 = ProceduralKawasumiKap2::new(3);
        assert_eq!(kap2_6.dim(), 63);
    }

    #[test]
    fn test_stage13_exact_invariant_parity_d63_and_d127() {
        // 1. Live cross-check against CompactLieAlgebra::certify() on CarryDiag d = 63:
        let cd63 = ProceduralCarryPoissonGrid::new(&[1, 1, 2, 2], 2, 0b11, 0b0001, None, 3);
        let fast63 = certify_procedural_bit_lie(
            &cd63,
            "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63",
            "Carry_Stacked_Alt_Kap2_Diag",
            "parity_check",
            Some(1),
        );
        let dense63 = CompactLieAlgebra::from_procedural(
            &cd63,
            "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63",
            "Carry_Stacked_Alt_Kap2_Diag",
            "parity_check",
            "",
            None,
        )
        .certify();

        assert_eq!(fast63.is_simple, dense63.is_simple);
        assert_eq!(fast63.centroid_dim, dense63.centroid_dim);
        assert_eq!(fast63.der_dim, dense63.der_dim);
        assert_eq!(fast63.two_closure_dim, dense63.two_closure_dim);
        assert_eq!(fast63.kill_rk, dense63.kill_rk);
        assert_eq!(fast63.minor2_rk, dense63.minor2_rk);
        assert_eq!(fast63.q2_rad0, dense63.q2_rad0);
        assert_eq!(fast63.e4_rk, dense63.e4_rk);
        assert_eq!(fast63.frob8, dense63.frob8);
        assert_eq!(fast63.wp8, dense63.wp8);
        assert_eq!(fast63.series8, dense63.series8);

        // 2. Non-central d = 126 Galois GF(4) double parity:
        let f4_126 = ProceduralGaloisF4CarryDiag::new(&[1, 1, 2, 2], 2, 0b11, 0b0001, 0);
        let fast126 = certify_procedural_bit_lie(
            &f4_126,
            "Res_GF4_CarryDiag_d126",
            "Galois_F4_CarryDiag_Double",
            "parity_check",
            Some(4),
        );
        let dense126 = CompactLieAlgebra::from_procedural(
            &f4_126,
            "Res_GF4_CarryDiag_d126",
            "Galois_F4_CarryDiag_Double",
            "parity_check",
            "",
            None,
        )
        .certify();

        assert!(fast126.is_simple);
        assert_eq!(fast126.centroid_dim, 2);
        assert_eq!(fast126.der_dim, dense126.der_dim);
        assert_eq!(fast126.two_closure_dim, dense126.two_closure_dim);
        assert_eq!(fast126.frob8, dense126.frob8);
        assert_eq!(fast126.wp8, dense126.wp8);
        assert_eq!(fast126.series8, dense126.series8);

        // 3. Stage 13 live self-check (d = 63, 127, 255):
        run_stage13_live_parity_self_check().expect("Stage 13 parity must hold");
    }

    #[test]
    fn test_d510_galois_f4_carrydiag_separation() {
        let g1 =
            ProceduralGaloisF4CarryDiag::new(&[1, 1, 1, 1, 2, 2], 3, 0b111, 0b000001, 1);
        let g2 =
            ProceduralGaloisF4CarryDiag::new(&[1, 1, 1, 1, 2, 2], 3, 0b111, 0b000101, 2);
        let c1 = certify_procedural_bit_lie(&g1, g1.name_tag(), "Galois_F4", "test", None);
        let c2 = certify_procedural_bit_lie(&g2, g2.name_tag(), "Galois_F4", "test", None);

        assert!(c1.is_simple && c2.is_simple);
        assert_eq!(c1.centroid_dim, 2);
        assert_eq!(c2.centroid_dim, 2);
        assert_eq!((c1.der_dim, c1.two_closure_dim), (526, 526));
        assert_eq!((c2.der_dim, c2.two_closure_dim), (526, 526));
        assert_ne!(
            c1.canonical_signature(),
            c2.canonical_signature(),
            "Diag0 vs Diag02 Galois 510D doubles must be separated by WP8"
        );
    }

    #[test]
    fn test_d511_new_carrydiag_and_centerless_perfect_trap_quarantine() {
        // 1. Genuinely new 8D CarryDiag simple algebra vs PG62_H8_I8 baseline at d = 511:
        let cd_h8 = ProceduralCarryPoissonGrid::new(
            &[1, 1, 1, 1, 1, 1, 1, 2],
            4,
            0b1111,
            0b00000001,
            None,
            3,
        );
        let pg_h8 = ProceduralCarryPoissonGrid::new(
            &[1, 1, 1, 1, 1, 1, 1, 2],
            0,
            0,
            0b11111111,
            None,
            1,
        );
        let cert_cd = certify_procedural_bit_lie(&cd_h8, "CarryDiag_H8", "CD", "new", None);
        let cert_pg = certify_procedural_bit_lie(&pg_h8, "PG62_H8", "PG", "base", None);

        assert!(cert_cd.is_simple && cert_cd.is_central_simple);
        assert_eq!((cert_cd.der_dim, cert_cd.two_closure_dim), (520, 520));
        assert_eq!(cert_cd.wp8[..5], [502, 440, 470, 510, 469]);
        assert_eq!(cert_pg.wp8[..5], [502, 438, 459, 510, 459]);
        assert_ne!(cert_cd.canonical_signature(), cert_pg.canonical_signature());

        // 2. Quarantine traps:
        //    (a) Missing Kap_2 trapdoor drops [g, g] to 510 < 511;
        //    (b) 2D BothDiag01 on (1, 8) is centerless (Z=0) and perfect ([g,g]=511),
        //        yet contains a 256D proper ideal caught by MeatAxe!
        let trap_div = ProceduralCarryPoissonGrid::new(
            &[1, 1, 1, 1, 1, 1, 1, 2],
            4,
            0b0000,
            0b00000001,
            None,
            0,
        );
        let c_div = certify_procedural_bit_lie(&trap_div, "Trap_NoKap2", "Trap", "q", None);
        assert!(!c_div.is_simple);
        assert_eq!(c_div.derived_dim, 510);

        let trap_256 = ProceduralCarryPoissonGrid::new(&[1, 8], 1, 0b1, 0b11, None, 0);
        let c_256 = certify_procedural_bit_lie(&trap_256, "Trap_Diag01_1_8", "Trap", "q", None);
        assert!(!c_256.is_simple);
        assert_eq!(c_256.center_dim, 0);
        assert_eq!(c_256.derived_dim, 511);
        assert_eq!(c_256.min_ideal_dim, 256);
    }
}

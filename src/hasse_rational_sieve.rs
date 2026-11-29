// ============================================================================
// FILE: hasse_rational_sieve.rs
// MODULE: src/hasse_rational_sieve.rs (for /home/stevec/rust_projects/char2_lie_hunter)
// ENCODING: 100% Pure 7-Bit ASCII (0x09, 0x0A, 0x20..0x7E; zero NBSP 0xC2 0xA0)
// PROTOCOL: DEVIL'S ADVOCATE / TRUTHMODE / REDTEAM / BLACKHAT
// ============================================================================
//
// MATHEMATICAL ARCHITECTURE & DEVIL'S ADVOCATE FAILURE-MODE JUSTIFICATIONS
// ----------------------------------------------------------------------------
// 1. UNWEIGHTED HASSE-SCHMIDT TOEPLITZ & KUMMER VANDERMONDE OVER GF(2)/GF(2^k):
//    Adapts Algorithms 1 & 2 and Theorem 4.5 of Li, Li, & Ye (2026,
//    arXiv:2611.33837v1; building on Li & Ye 2024, arXiv:2408.04453 and Maple
//    reference code Joshua-1417/decomposing-rational-curves) from real classical
//    groups to characteristic-2 Lie algebras and classical matrix groups over
//    GF(2). In characteristic 2, ordinary derivatives P^{(j)}(zeta) collapse
//    because m! == 0 (mod 2) for all m >= 2. Replacing them with Hasse-Schmidt
//    divided derivatives P(u + zeta) = sum_{j >= 0} P^{[j]}(zeta) u^j:
//      - Strips ALL binomial weights from M_gamma:
//            (A P)^{[l]}(zeta) = sum_{j=0}^{l} A^{[l-j]}(zeta) P^{[j]}(zeta) = 0
//        for 0 <= l <= 2s - 1 (unweighted upper-triangular block-Toeplitz).
//      - Replaces factorial ratios in C_gamma with exact Kummer bitwise masks
//            ((r - m) & m) == 0   (for r >= m)
//        multiplied by zeta^{r - m} I_n.
//
// 2. ARBITRARY FROBENIUS-ORBIT POLE DEGREE k = deg q(t) >= 1 & RECTANGULAR C_HS:
//    Over R, irreducible pole factors always have degree k = 2, so deg A(t) = 2s
//    accidentally equals the Hasse vanishing multiplicity 2s. Over GF(2), a
//    separable irreducible pole polynomial q(t) in GF(2)[t] (verified via Rabin
//    irreducibility, including k = 1 linear poles t + 1 and k = 2, 3, 4) uses
//    monic A(t) = t^{ks} I_n + t^{ks-1} A_{ks-1} + ... + A_0 (ks + 1 blocks),
//    while q(t)^{2s} | A(t) P(t) ALWAYS requires 2s vanishing Hasse derivatives.
//    Hence C_gamma^{[HS]} has rectangular shape ((ks + 1)n) x (2sn), M_gamma^{[HS]}
//    has square shape (2sn) x (2sn), and unfolding over {1, zeta, ..., zeta^{k-1}}
//    builds a (2ksn^2) x (ksn^2) GF(2)-linear system inside `LinearBasisGF2`.
//
// 3. GROUP-LAW SPLIT, KILLING-FREE SELF-INVERSION & 2^n SHELL-LIFTING SIEVE:
//    - Symplectic G_J(GF(2)): X J X^T = J preserves alpha^{-1} = J alpha^T J^{-1}
//      and catches isotropic Birkhoff pole-at-infinity traps on reversed poles.
//    - Orthogonal O(Q, GF(2)): Polar B_Q(v, v) == 0 (mod 2) is alternating, so
//      appending the n diagonal quadratic constraints Q(A(t) e_r) = q(t)^{2s} Q(e_r)
//      is mandatory to separate Arf-0 O^+(2m) from Arf-1 O^-(2m) and Sp_{2m}.
//    - Lie Automorphisms Aut(g)(GF(2)(t)) (Brough & Eick arXiv:1510.02289v1;
//      Skryabin arXiv:1906.11496; Kempe SO_4 arXiv:2608.30577v1): enforces
//      first-power scaling [P(t)v, P(t)w] = q(t)^d P(t)[v, w], extracts tangent
//      derivation D = P_{kd-1} + c_{kd-1} I_d at t = infinity, inverts single-pole
//      factors on Killing-null algebras via Hasse-Schmidt linear self-inversion,
//      compresses A_r to the canonical Weisfeiler-Frobenius flag transporter
//      End_{WF}(g), collapses H^2(g, g) orbits without exp, and contrasts split
//      central extensions g (+) F_2 c (locked by Theorem 4.5) against non-split
//      14, 15 -> 16 and 31 -> 32 divided-power and bordered shells.
// ============================================================================

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use crate::dgrid_arbitrary_dim::{
    append_quarantine_log, atomic_write_ascii, compute_killing_rank,
    compute_two_closure_dim, compute_weisfeiler_20, dp_mul, gf2_nullspace,
    gf2_rank, DGridLieAlgebra, DGridSpec, DynamicBitVec, KkTwistSpec,
    LinearBasisGF2,
};

// ============================================================================
// SECTION 1: GF(2)[t] POLYNOMIAL ARITHMETIC, RABIN GATE (k >= 1) & GF(2^k)
// ============================================================================

#[inline]
pub fn poly_deg_u64(p: u64) -> Option<usize> {
    if p == 0 {
        None
    } else {
        Some(63usize - (p.leading_zeros() as usize))
    }
}

#[inline]
pub fn poly_mul_u64(mut a: u64, mut b: u64) -> u64 {
    let mut acc = 0u64;
    while b != 0 {
        if (b & 1) != 0 {
            acc ^= a;
        }
        b >>= 1;
        a <<= 1;
    }
    acc
}

#[inline]
pub fn poly_divmod_u64(a: u64, b: u64) -> Result<(u64, u64), String> {
    let Some(db) = poly_deg_u64(b) else {
        return Err("Division by zero polynomial in GF(2)[t].".to_string());
    };
    let mut q = 0u64;
    let mut r = a;
    while let Some(dr) = poly_deg_u64(r) {
        if dr < db {
            break;
        }
        let shift = dr - db;
        q ^= 1u64 << shift;
        r ^= b << shift;
    }
    Ok((q, r))
}

#[inline]
pub fn poly_mod_u64(a: u64, b: u64) -> Result<u64, String> {
    Ok(poly_divmod_u64(a, b)?.1)
}

#[inline]
pub fn poly_gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = poly_divmod_u64(a, b).map(|x| x.1).unwrap_or(0);
        a = b;
        b = r;
    }
    a
}

#[inline]
pub fn poly_pow_u64(mut base: u64, mut exp: usize) -> u64 {
    let mut res = 1u64;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = poly_mul_u64(res, base);
        }
        exp >>= 1;
        if exp > 0 {
            base = poly_mul_u64(base, base);
        }
    }
    res
}

#[inline]
pub fn poly_formal_deriv_u64(p: u64) -> u64 {
    let mut res = 0u64;
    let mut r = 1usize;
    let mut tmp = p >> 1;
    while tmp != 0 {
        if (tmp & 1) != 0 {
            res ^= 1u64 << (r - 1);
        }
        tmp >>= 2;
        r += 2;
    }
    res
}

fn poly_mul_mod_u64(mut a: u64, mut b: u64, k: usize, mod_poly: u64) -> u64 {
    let mut acc = 0u64;
    while b != 0 {
        if (b & 1) != 0 {
            acc ^= a;
        }
        b >>= 1;
        a <<= 1;
        if ((a >> k) & 1) != 0 {
            a ^= mod_poly;
        }
    }
    acc
}

fn poly_pow2_mod_u64(mut base: u64, steps: usize, k: usize, mod_poly: u64) -> u64 {
    base = poly_divmod_u64(base, mod_poly).map(|x| x.1).unwrap_or(0);
    for _ in 0..steps {
        base = poly_mul_mod_u64(base, base, k, mod_poly);
    }
    base
}

fn prime_divisors_usize(mut n: usize) -> Vec<usize> {
    let mut divs = Vec::new();
    let mut d = 2usize;
    while d * d <= n {
        if n % d == 0 {
            divs.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d += 1;
    }
    if n > 1 {
        divs.push(n);
    }
    divs
}

/// Exact Rabin irreducibility + separability gate for monic q(t) in GF(2)[t]
/// of degree k in 1..=20 (explicitly supporting k = 1 linear poles t + 1 and t).
pub fn verify_gf2_poly_rabin(k: usize, poly_mask: u64) -> bool {
    if k == 0 || k > 20 {
        return false;
    }
    if poly_deg_u64(poly_mask) != Some(k) {
        return false;
    }
    if poly_formal_deriv_u64(poly_mask) == 0 {
        return false;
    }
    if k == 1 {
        return poly_mask == 0b10 || poly_mask == 0b11;
    }
    if (poly_mask & 1) == 0 {
        return false;
    }
    let t_poly = 0b10u64;
    for p in prime_divisors_usize(k) {
        let h = poly_pow2_mod_u64(t_poly, k / p, k, poly_mask) ^ t_poly;
        if poly_gcd_u64(poly_mask, h) != 1 {
            return false;
        }
    }
    (poly_pow2_mod_u64(t_poly, k, k, poly_mask) ^ t_poly) == 0
}

#[derive(Clone, Debug)]
pub struct GF2kExtension {
    pub k: usize,
    pub q_mask: u64,
    pub zeta: u64,
}

impl GF2kExtension {
    pub fn new(k: usize, q_mask: u64) -> Result<Self, String> {
        if !verify_gf2_poly_rabin(k, q_mask) {
            return Err(format!(
                "Polynomial 0b{:b} is not monic separable irreducible of degree {}.",
                q_mask, k
            ));
        }
        let zeta = poly_mod_u64(0b10u64, q_mask)?;
        Ok(Self { k, q_mask, zeta })
    }

    #[inline]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        poly_mul_mod_u64(a, b, self.k, self.q_mask)
    }

    #[inline]
    pub fn pow_zeta(&self, mut exp: usize) -> u64 {
        let mut res = 1u64;
        let mut base = self.zeta;
        while exp > 0 {
            if (exp & 1) != 0 {
                res = self.mul(res, base);
            }
            exp >>= 1;
            if exp > 0 {
                base = self.mul(base, base);
            }
        }
        res
    }
}

// ============================================================================
// SECTION 2: POLYNOMIAL MATRIX ALGEBRA & HASSE-SCHMIDT JET MATRICES (C_HS, M_HS)
// ============================================================================

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PolyMatrixGF2 {
    pub dim: usize,
    pub entries: Vec<Vec<u64>>,
}

impl PolyMatrixGF2 {
    pub fn zero(dim: usize) -> Self {
        Self {
            dim,
            entries: vec![vec![0u64; dim]; dim],
        }
    }

    pub fn identity_scaled(dim: usize, scale_poly: u64) -> Self {
        let mut m = Self::zero(dim);
        for i in 0..dim {
            m.entries[i][i] = scale_poly;
        }
        m
    }

    pub fn from_gf2_matrix(mat: &[Vec<u8>]) -> Self {
        let n = mat.len();
        let mut out = Self::zero(n);
        for i in 0..n {
            for j in 0..n {
                out.entries[i][j] = (mat[i][j] & 1) as u64;
            }
        }
        out
    }

    pub fn add(&self, rhs: &Self) -> Self {
        assert_eq!(self.dim, rhs.dim);
        let mut out = Self::zero(self.dim);
        for i in 0..self.dim {
            for j in 0..self.dim {
                out.entries[i][j] = self.entries[i][j] ^ rhs.entries[i][j];
            }
        }
        out
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.dim, rhs.dim);
        let n = self.dim;
        let mut out = Self::zero(n);
        for i in 0..n {
            for k in 0..n {
                let aik = self.entries[i][k];
                if aik != 0 {
                    for j in 0..n {
                        let bkj = rhs.entries[k][j];
                        if bkj != 0 {
                            out.entries[i][j] ^= poly_mul_u64(aik, bkj);
                        }
                    }
                }
            }
        }
        out
    }

    pub fn transpose(&self) -> Self {
        let n = self.dim;
        let mut out = Self::zero(n);
        for i in 0..n {
            for j in 0..n {
                out.entries[i][j] = self.entries[j][i];
            }
        }
        out
    }

    pub fn div_exact_scalar(&self, q_poly: u64) -> Result<Self, String> {
        let n = self.dim;
        let mut out = Self::zero(n);
        for i in 0..n {
            for j in 0..n {
                let (quo, rem) = poly_divmod_u64(self.entries[i][j], q_poly)?;
                if rem != 0 {
                    return Err(format!(
                        "Non-zero remainder 0b{:b} at ({}, {}) dividing by 0b{:b}.",
                        rem, i, j, q_poly
                    ));
                }
                out.entries[i][j] = quo;
            }
        }
        Ok(out)
    }

    pub fn eval_gf2(&self, t_bit: u8) -> Vec<Vec<u8>> {
        let n = self.dim;
        let mut out = vec![vec![0u8; n]; n];
        for i in 0..n {
            for j in 0..n {
                let p = self.entries[i][j];
                out[i][j] = if (t_bit & 1) == 0 {
                    (p & 1) as u8
                } else {
                    ((p.count_ones()) & 1) as u8
                };
            }
        }
        out
    }
}

/// Evaluates Hasse-Schmidt divided derivative f^{[m]}(zeta) in GF(2^k) via
/// Kummer bitwise disjointness `((r - m) & m) == 0`.
#[inline]
pub fn hasse_deriv_poly_at_zeta(p_mask: u64, m: usize, fld: &GF2kExtension) -> u64 {
    let Some(deg) = poly_deg_u64(p_mask) else {
        return 0;
    };
    if m > deg {
        return 0;
    }
    let mut acc = 0u64;
    for r in m..=deg {
        if ((p_mask >> r) & 1) != 0 && (((r - m) & m) == 0) {
            acc ^= fld.pow_zeta(r - m);
        }
    }
    acc
}

pub fn hasse_deriv_pmat_at_zeta(
    p_mat: &PolyMatrixGF2,
    m: usize,
    fld: &GF2kExtension,
) -> Vec<Vec<u64>> {
    let n = p_mat.dim;
    let mut out = vec![vec![0u64; n]; n];
    for i in 0..n {
        for j in 0..n {
            out[i][j] = hasse_deriv_poly_at_zeta(p_mat.entries[i][j], m, fld);
        }
    }
    out
}

/// Constructs rectangular Kummer-Vandermonde C_gamma^{[HS]} (((ks+1)n) x (2sn))
/// and unweighted upper-triangular Hasse-Schmidt Toeplitz M_gamma^{[HS]} ((2sn) x (2sn)).
pub fn build_kummer_vandermonde_and_toeplitz(
    p_mat: &PolyMatrixGF2,
    s: usize,
    fld: &GF2kExtension,
) -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
    let n = p_mat.dim;
    let ks = fld.k * s;
    let two_s = 2 * s;

    let mut c_hs = vec![vec![0u64; two_s * n]; (ks + 1) * n];
    for blk_idx in 0..=ks {
        let r = ks - blk_idx;
        for m in 0..two_s {
            if r >= m && (((r - m) & m) == 0) {
                let z_pow = fld.pow_zeta(r - m);
                for idx in 0..n {
                    c_hs[blk_idx * n + idx][m * n + idx] = z_pow;
                }
            }
        }
    }

    let p_jets: Vec<Vec<Vec<u64>>> = (0..two_s)
        .map(|j| hasse_deriv_pmat_at_zeta(p_mat, j, fld))
        .collect();
    let mut m_hs = vec![vec![0u64; two_s * n]; two_s * n];
    for m in 0..two_s {
        for l in m..two_s {
            let pj = &p_jets[l - m];
            for u in 0..n {
                for v in 0..n {
                    m_hs[m * n + u][l * n + v] = pj[u][v];
                }
            }
        }
    }

    (c_hs, m_hs)
}

fn gf2k_mat_mul(a: &[Vec<u64>], b: &[Vec<u64>], fld: &GF2kExtension) -> Vec<Vec<u64>> {
    let rows = a.len();
    let mid = b.len();
    let cols = if mid == 0 { 0 } else { b[0].len() };
    let mut out = vec![vec![0u64; cols]; rows];
    for i in 0..rows {
        for t in 0..mid {
            let ait = a[i][t];
            if ait != 0 {
                for j in 0..cols {
                    let btj = b[t][j];
                    if btj != 0 {
                        out[i][j] ^= fld.mul(ait, btj);
                    }
                }
            }
        }
    }
    out
}

fn gf2k_mat_transpose(a: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let rows = a.len();
    let cols = if rows == 0 { 0 } else { a[0].len() };
    let mut out = vec![vec![0u64; rows]; cols];
    for r in 0..rows {
        for c in 0..cols {
            out[c][r] = a[r][c];
        }
    }
    out
}

// ============================================================================
// SECTION 3: UNFOLDED 2ksn^2 x ksn^2 SOLVER IN LinearBasisGF2 & TRANSPORTERS
// ============================================================================

#[derive(Clone, Debug)]
pub struct HasseLinearSystemGF2 {
    pub n: usize,
    pub k: usize,
    pub s: usize,
    pub num_eqs: usize,
    pub num_vars: usize,
    pub rank_q: usize,
    pub rank_t: usize,
    pub rank_aug: usize,
    pub rank_defect: usize,
    pub eq_rows: Vec<DynamicBitVec>,
    pub rhs_bits: Vec<u8>,
    pub particular_x: Option<DynamicBitVec>,
    pub null_basis: Vec<DynamicBitVec>,
}

/// Solves T * X = b over GF(2) using `LinearBasisGF2` for exact rank / rank-defect
/// certification and LSB-pivot RREF for affine solution space extraction.
pub fn solve_gf2_linear_system(
    eq_rows: &[DynamicBitVec],
    rhs_bits: &[u8],
    num_vars: usize,
) -> (usize, usize, Option<DynamicBitVec>, Vec<DynamicBitVec>) {
    let mut bas_t = LinearBasisGF2::new(num_vars);
    let mut bas_aug = LinearBasisGF2::new(num_vars + 1);

    for (row, &rhs) in eq_rows.iter().zip(rhs_bits.iter()) {
        bas_t.insert(row);
        let mut aug = DynamicBitVec::zero(num_vars + 1);
        for bit in row.iter_ones() {
            aug.set_bit(bit + 1);
        }
        if (rhs & 1) != 0 {
            aug.set_bit(0);
        }
        bas_aug.insert(&aug);
    }

    let rk_t = bas_t.rank();
    let rk_aug = bas_aug.rank();
    if rk_t != rk_aug {
        return (rk_t, rk_aug, None, Vec::new());
    }

    let mut pivots: BTreeMap<usize, (DynamicBitVec, u8)> = BTreeMap::new();
    for (row, &rhs) in eq_rows.iter().zip(rhs_bits.iter()) {
        let mut vr = row.clone();
        let mut vb = rhs & 1;
        let mut inserted_pivot = false;
        while let Some(lsb) = vr.lowest_set_bit() {
            if let Some((pr, pb)) = pivots.get(&lsb) {
                vr.xor_assign(pr);
                vb ^= *pb;
            } else {
                pivots.insert(lsb, (vr, vb));
                inserted_pivot = true;
                break;
            }
        }
        if !inserted_pivot && vb != 0 {
            return (rk_t, rk_aug, None, Vec::new());
        }
    }

    let piv_cols_desc: Vec<usize> = pivots.keys().copied().rev().collect();
    for &c in &piv_cols_desc {
        let (cr, cb) = pivots.get(&c).unwrap().clone();
        let other_cols: Vec<usize> = pivots.keys().copied().collect();
        for c2 in other_cols {
            if c2 != c {
                let entry = pivots.get_mut(&c2).unwrap();
                if entry.0.get_bit(c) {
                    entry.0.xor_assign(&cr);
                    entry.1 ^= cb;
                }
            }
        }
    }

    let mut x0 = DynamicBitVec::zero(num_vars);
    for (&c, (_, cb)) in &pivots {
        if (*cb & 1) != 0 {
            x0.set_bit(c);
        }
    }

    let null_basis = gf2_nullspace(eq_rows, num_vars);
    (rk_t, rk_aug, Some(x0), null_basis)
}

/// Unfolds (I_n A_{ks-1} ... A_0) C_gamma^{[HS]} M_gamma^{[HS]} = 0 over
/// {1, zeta, ..., zeta^{k-1}} into T_{lambda, s} X = b_{lambda, s} of exact
/// size (2 * k * s * n^2) x (k * s * n^2) in `LinearBasisGF2`.
pub fn unfold_hasse_linear_system(
    p_mat: &PolyMatrixGF2,
    s: usize,
    fld: &GF2kExtension,
) -> HasseLinearSystemGF2 {
    let n = p_mat.dim;
    let k = fld.k;
    let ks = k * s;
    let two_s = 2 * s;
    let ksn = ks * n;

    let (c_hs, m_hs) = build_kummer_vandermonde_and_toeplitz(p_mat, s, fld);
    let cm = gf2k_mat_mul(&c_hs, &m_hs, fld);
    let s_lam = gf2k_mat_transpose(&cm);

    let mut q_rows = Vec::with_capacity(k * two_s * n);
    for deg_bit in 0..k {
        for r_idx in 0..(two_s * n) {
            let mut q_vec = DynamicBitVec::zero(ksn);
            for c_idx in 0..ksn {
                if ((s_lam[r_idx][n + c_idx] >> deg_bit) & 1) != 0 {
                    q_vec.set_bit(c_idx);
                }
            }
            q_rows.push(q_vec);
        }
    }
    let rank_q = gf2_rank(&q_rows, ksn);

    let num_vars = ks * n * n;
    let num_eqs = 2 * k * s * n * n;
    let mut eq_rows = Vec::with_capacity(num_eqs);
    let mut rhs_bits = Vec::with_capacity(num_eqs);

    for row_i in 0..n {
        let shift = row_i * ksn;
        for deg_bit in 0..k {
            for r_idx in 0..(two_s * n) {
                let q_vec = &q_rows[deg_bit * (two_s * n) + r_idx];
                let mut full_row = DynamicBitVec::zero(num_vars);
                for bit in q_vec.iter_ones() {
                    full_row.set_bit(shift + bit);
                }
                eq_rows.push(full_row);
                rhs_bits.push(((s_lam[r_idx][row_i] >> deg_bit) & 1) as u8);
            }
        }
    }

    let (rank_t, rank_aug, particular_x, null_basis) =
        solve_gf2_linear_system(&eq_rows, &rhs_bits, num_vars);

    HasseLinearSystemGF2 {
        n,
        k,
        s,
        num_eqs,
        num_vars,
        rank_q,
        rank_t,
        rank_aug,
        rank_defect: rank_aug.saturating_sub(rank_t),
        eq_rows,
        rhs_bits,
        particular_x,
        null_basis,
    }
}

/// Encodes A(t) = q(t)^s I_n so RREF free variables on spectator blocks default
/// to the exact group identity q(t)^s I_m / q(t)^s = I_m rather than t^{ks} I_m.
pub fn encode_identity_curve_vec(q_pow_poly: u64, n: usize, ks: usize) -> DynamicBitVec {
    let ksn = ks * n;
    let mut x_id = DynamicBitVec::zero(ks * n * n);
    for diag_i in 0..n {
        let base = diag_i * ksn;
        for blk_idx in 0..ks {
            let deg_r = ks - 1 - blk_idx;
            if ((q_pow_poly >> deg_r) & 1) != 0 {
                x_id.set_bit(base + blk_idx * n + diag_i);
            }
        }
    }
    x_id
}

pub fn centered_particular_solution(
    sys: &HasseLinearSystemGF2,
    q_pow_poly: u64,
) -> Option<DynamicBitVec> {
    let ks = sys.k * sys.s;
    let x_id = encode_identity_curve_vec(q_pow_poly, sys.n, ks);
    let shifted_rhs: Vec<u8> = sys
        .eq_rows
        .iter()
        .zip(sys.rhs_bits.iter())
        .map(|(row, &rb)| (rb ^ row.dot_mod2(&x_id)) & 1)
        .collect();
    let (_, _, dx_opt, _) = solve_gf2_linear_system(&sys.eq_rows, &shifted_rhs, sys.num_vars);
    dx_opt.map(|mut dx| {
        dx.xor_assign(&x_id);
        dx
    })
}

pub fn decode_monic_a_poly_matrix(x_vec: &DynamicBitVec, n: usize, ks: usize) -> PolyMatrixGF2 {
    let ksn = ks * n;
    let mut out = PolyMatrixGF2::identity_scaled(n, 1u64 << ks);
    for row_i in 0..n {
        let base = row_i * ksn;
        for blk_idx in 0..ks {
            let deg_r = ks - 1 - blk_idx;
            let bit_mask = 1u64 << deg_r;
            for col_j in 0..n {
                if x_vec.get_bit(base + blk_idx * n + col_j) {
                    out.entries[row_i][col_j] ^= bit_mask;
                }
            }
        }
    }
    out
}

#[derive(Clone, Debug)]
pub struct SubspaceRestrictedSolveReport {
    pub dense_vars: usize,
    pub reduced_vars: usize,
    pub rank_t_red: usize,
    pub rank_aug_red: usize,
    pub rank_defect_red: usize,
    pub corank_red: usize,
    pub a_pmat: Option<PolyMatrixGF2>,
}

/// Restricts each unknown matrix A_r in A(t) to a canonical subspace basis
/// `subspace_basis` <= gl_n(GF(2)) (e.g., Weisfeiler-Frobenius flag transporter),
/// shrinking total columns from k*s*n^2 to k*s*dim(subspace).
pub fn solve_subspace_restricted_hasse_system(
    p_mat: &PolyMatrixGF2,
    s: usize,
    fld: &GF2kExtension,
    subspace_basis: &[DynamicBitVec],
) -> SubspaceRestrictedSolveReport {
    let base_sys = unfold_hasse_linear_system(p_mat, s, fld);
    let n = p_mat.dim;
    let ks = fld.k * s;
    let ksn = ks * n;
    let m_sub = subspace_basis.len();
    let num_red_vars = ks * m_sub;

    let mut red_to_dense = Vec::with_capacity(num_red_vars);
    for blk_idx in 0..ks {
        for b_vec in subspace_basis {
            let mut dx = DynamicBitVec::zero(base_sys.num_vars);
            for ij in b_vec.iter_ones() {
                let row_i = ij / n;
                let col_j = ij % n;
                dx.set_bit(row_i * ksn + blk_idx * n + col_j);
            }
            red_to_dense.push(dx);
        }
    }

    let mut red_eqs = Vec::with_capacity(base_sys.num_eqs);
    for row in &base_sys.eq_rows {
        let mut r_vec = DynamicBitVec::zero(num_red_vars);
        for (rv_idx, dx) in red_to_dense.iter().enumerate() {
            if row.dot_mod2(dx) != 0 {
                r_vec.set_bit(rv_idx);
            }
        }
        red_eqs.push(r_vec);
    }

    let (rk_t, rk_aug, z0_opt, z_null) =
        solve_gf2_linear_system(&red_eqs, &base_sys.rhs_bits, num_red_vars);
    let a_pmat = z0_opt.map(|z0| {
        let mut dense_sol = DynamicBitVec::zero(base_sys.num_vars);
        for rv_idx in z0.iter_ones() {
            dense_sol.xor_assign(&red_to_dense[rv_idx]);
        }
        decode_monic_a_poly_matrix(&dense_sol, n, ks)
    });

    SubspaceRestrictedSolveReport {
        dense_vars: base_sys.num_vars,
        reduced_vars: num_red_vars,
        rank_t_red: rk_t,
        rank_aug_red: rk_aug,
        rank_defect_red: rk_aug.saturating_sub(rk_t),
        corank_red: z_null.len(),
        a_pmat,
    }
}

// ============================================================================
// SECTION 4: GROUP CONSTRAINTS (G_J, O(Q), Aut(g)) & ALGORITHMS 1 & 2
// ============================================================================

#[derive(Clone)]
pub enum GroupConstraintKind<'a> {
    Symplectic { j_form: Vec<Vec<u8>> },
    Orthogonal { u_upper: Vec<Vec<u8>> },
    LieAutomorphism { alg: &'a DGridLieAlgebra },
}

pub fn make_symplectic_j(n: usize) -> Vec<Vec<u8>> {
    assert_eq!(n % 2, 0);
    let mut j = vec![vec![0u8; n]; n];
    for r in 0..(n / 2) {
        j[2 * r][2 * r + 1] = 1;
        j[2 * r + 1][2 * r] = 1;
    }
    j
}

pub fn polar_bilinear_from_upper_quad(u_upper: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let n = u_upper.len();
    let mut b = vec![vec![0u8; n]; n];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                b[i][j] = (u_upper[i][j] ^ u_upper[j][i]) & 1;
            }
        }
    }
    b
}

pub fn gf2_mat_inv(mat: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, String> {
    let n = mat.len();
    let mut aug = vec![DynamicBitVec::zero(2 * n); n];
    for i in 0..n {
        for j in 0..n {
            if (mat[i][j] & 1) != 0 {
                aug[i].set_bit(j);
            }
        }
        aug[i].set_bit(n + i);
    }

    for col in 0..n {
        let Some(piv) = (col..n).find(|&r| aug[r].get_bit(col)) else {
            return Err("Singular GF(2) matrix in gf2_mat_inv.".to_string());
        };
        aug.swap(col, piv);
        let piv_row = aug[col].clone();
        for r in 0..n {
            if r != col && aug[r].get_bit(col) {
                aug[r].xor_assign(&piv_row);
            }
        }
    }

    let mut inv = vec![vec![0u8; n]; n];
    for i in 0..n {
        for j in 0..n {
            if aug[i].get_bit(n + j) {
                inv[i][j] = 1;
            }
        }
    }
    Ok(inv)
}

pub fn verify_symplectic_curve(
    a_pmat: &PolyMatrixGF2,
    q_pow_poly: u64,
    j_form: &[Vec<u8>],
) -> bool {
    let j_pmat = PolyMatrixGF2::from_gf2_matrix(j_form);
    let lhs = a_pmat.mul(&j_pmat).mul(&a_pmat.transpose());
    let q_sq = poly_mul_u64(q_pow_poly, q_pow_poly);
    let n = a_pmat.dim;
    for u in 0..n {
        for v in 0..n {
            let rhs_uv = if (j_form[u][v] & 1) != 0 { q_sq } else { 0 };
            if lhs.entries[u][v] != rhs_uv {
                return false;
            }
        }
    }
    true
}

/// Verifies O(Q, GF(2)(t)) membership by checking BOTH polar bilinear
/// conservation A(t) B_Q A(t)^T == q(t)^{2s} B_Q AND the n diagonal quadratic
/// equations Q(A(t) e_r) == q(t)^{2s} Q(e_r).
pub fn verify_orthogonal_curve(
    a_pmat: &PolyMatrixGF2,
    q_pow_poly: u64,
    u_upper: &[Vec<u8>],
) -> bool {
    let b_polar = polar_bilinear_from_upper_quad(u_upper);
    if !verify_symplectic_curve(a_pmat, q_pow_poly, &b_polar) {
        return false;
    }
    let q_sq = poly_mul_u64(q_pow_poly, q_pow_poly);
    let n = a_pmat.dim;
    for r in 0..n {
        let mut acc = 0u64;
        for i in 0..n {
            if (u_upper[i][i] & 1) != 0 {
                acc ^= poly_mul_u64(a_pmat.entries[i][r], a_pmat.entries[i][r]);
            }
            for j in (i + 1)..n {
                if (u_upper[i][j] & 1) != 0 {
                    acc ^= poly_mul_u64(a_pmat.entries[i][r], a_pmat.entries[j][r]);
                }
            }
        }
        let rhs = if (u_upper[r][r] & 1) != 0 { q_sq } else { 0 };
        if acc != rhs {
            return false;
        }
    }
    true
}

/// Verifies exact Lie automorphism conservation [P(t) e_u, P(t) e_v] == q(t)^d P(t)[e_u, e_v].
pub fn verify_lie_automorphism_curve(
    alg: &DGridLieAlgebra,
    p_mat: &PolyMatrixGF2,
    q_d_poly: u64,
) -> bool {
    let d = alg.dim;
    if p_mat.dim != d {
        return false;
    }
    for u in 0..d {
        for v in (u + 1)..d {
            let mut lhs = vec![0u64; d];
            for i in 0..d {
                let piu = p_mat.entries[i][u];
                let piv = p_mat.entries[i][v];
                if piu == 0 && piv == 0 {
                    continue;
                }
                for j in (i + 1)..d {
                    let bij = &alg.br[i][j];
                    if bij.is_zero() {
                        continue;
                    }
                    let cross = poly_mul_u64(piu, p_mat.entries[j][v])
                        ^ poly_mul_u64(p_mat.entries[j][u], piv);
                    if cross == 0 {
                        continue;
                    }
                    for k in bij.iter_ones() {
                        lhs[k] ^= cross;
                    }
                }
            }

            let mut rhs = vec![0u64; d];
            for m in alg.br[u][v].iter_ones() {
                for k in 0..d {
                    let pkm = p_mat.entries[k][m];
                    if pkm != 0 {
                        rhs[k] ^= poly_mul_u64(q_d_poly, pkm);
                    }
                }
            }
            if lhs != rhs {
                return false;
            }
        }
    }
    true
}

pub fn verify_group_curve(
    a_pmat: &PolyMatrixGF2,
    q_pow_poly: u64,
    group: &GroupConstraintKind<'_>,
) -> bool {
    match group {
        GroupConstraintKind::Symplectic { j_form } => {
            verify_symplectic_curve(a_pmat, q_pow_poly, j_form)
        }
        GroupConstraintKind::Orthogonal { u_upper } => {
            verify_orthogonal_curve(a_pmat, q_pow_poly, u_upper)
        }
        GroupConstraintKind::LieAutomorphism { alg } => {
            verify_lie_automorphism_curve(alg, a_pmat, q_pow_poly)
        }
    }
}

pub fn invert_classical_curve_numerator(
    a_pmat: &PolyMatrixGF2,
    b_form: &[Vec<u8>],
) -> Result<PolyMatrixGF2, String> {
    let b_inv = gf2_mat_inv(b_form)?;
    let b_p = PolyMatrixGF2::from_gf2_matrix(b_form);
    let b_inv_p = PolyMatrixGF2::from_gf2_matrix(&b_inv);
    Ok(b_p.mul(&a_pmat.transpose()).mul(&b_inv_p))
}

/// Killing-form-free single-pole rational curve inversion via Hasse-Schmidt
/// linear self-solve R(t) A(t) == 0 (mod q(t)^{2s}).
pub fn invert_single_pole_via_hasse_self_solve(
    a_pmat: &PolyMatrixGF2,
    k_deg: usize,
    q_mask: u64,
    s_mult: usize,
) -> Result<PolyMatrixGF2, String> {
    let fld = GF2kExtension::new(k_deg, q_mask)?;
    let sys = unfold_hasse_linear_system(a_pmat, s_mult, &fld);
    if sys.rank_defect != 0 || !sys.null_basis.is_empty() {
        return Err(format!(
            "Single-pole Hasse self-inversion requires unique solution (defect={}, corank={}).",
            sys.rank_defect,
            sys.null_basis.len()
        ));
    }
    let x0 = sys.particular_x.as_ref().ok_or("Missing particular_x")?;
    let r_mat = decode_monic_a_poly_matrix(x0, a_pmat.dim, k_deg * s_mult);
    let q_pow = poly_pow_u64(q_mask, s_mult);
    let check_id = r_mat
        .mul(a_pmat)
        .div_exact_scalar(poly_mul_u64(q_pow, q_pow))?;
    if check_id != PolyMatrixGF2::identity_scaled(a_pmat.dim, 1) {
        return Err("Hasse self-inversion verification R(t)*A(t) == q(t)^{2s} I_n failed.".to_string());
    }
    Ok(r_mat)
}

fn invert_factor_for_group(
    a_pmat: &PolyMatrixGF2,
    k_deg: usize,
    q_mask: u64,
    s_mult: usize,
    group: &GroupConstraintKind<'_>,
) -> Result<PolyMatrixGF2, String> {
    match group {
        GroupConstraintKind::Symplectic { j_form } => {
            invert_classical_curve_numerator(a_pmat, j_form)
        }
        GroupConstraintKind::Orthogonal { u_upper } => {
            let b_polar = polar_bilinear_from_upper_quad(u_upper);
            invert_classical_curve_numerator(a_pmat, &b_polar)
        }
        GroupConstraintKind::LieAutomorphism { alg } => {
            let r_mat = invert_single_pole_via_hasse_self_solve(a_pmat, k_deg, q_mask, s_mult)?;
            let q_pow = poly_pow_u64(q_mask, s_mult);
            if !verify_lie_automorphism_curve(alg, &r_mat, q_pow) {
                return Err("Inverted Lie factor failed bracket conservation.".to_string());
            }
            Ok(r_mat)
        }
    }
}

/// Algorithm 1 (Li, Li, & Ye arXiv:2611.33837v1 adapted to GF(2) / GF(2^k)):
/// Decomposes a multiple-pole rational curve into a unique ordered product of
/// single-Frobenius-orbit rational curves across G_J, O(Q), or Aut(g).
pub fn decompose_multi_pole_alg1(
    p_mat: &PolyMatrixGF2,
    pole_specs: &[(usize, u64, usize)],
    group: &GroupConstraintKind<'_>,
) -> Result<Vec<(PolyMatrixGF2, u64)>, String> {
    let n = p_mat.dim;
    let mut cur_p = p_mat.clone();
    let mut factors = Vec::with_capacity(pole_specs.len());

    for &(k_i, q_i, d_i) in pole_specs {
        let fld = GF2kExtension::new(k_i, q_i)?;
        let sys = unfold_hasse_linear_system(&cur_p, d_i, &fld);
        if sys.rank_defect != 0 {
            return Err(format!(
                "Alg 1 linear rank defect {} at pole q=0b{:b} (Birkhoff cell or bad multiplicity).",
                sys.rank_defect, q_i
            ));
        }
        let ks = k_i * d_i;
        let q_pow = poly_pow_u64(q_i, d_i);
        let x_center = centered_particular_solution(&sys, q_pow)
            .ok_or("Missing centered particular solution in Alg 1")?;

        let mut chosen_a = None;
        let max_enum = 1usize << sys.null_basis.len().min(12);
        for mask_idx in 0..max_enum {
            let mut cand_x = x_center.clone();
            for (b_i, nv) in sys.null_basis.iter().take(12).enumerate() {
                if ((mask_idx >> b_i) & 1) != 0 {
                    cand_x.xor_assign(nv);
                }
            }
            let cand_a = decode_monic_a_poly_matrix(&cand_x, n, ks);
            if verify_group_curve(&cand_a, q_pow, group) {
                chosen_a = Some(cand_a);
                break;
            }
        }

        let a_valid = chosen_a.ok_or_else(|| {
            format!("No group-valid solution found in Alg 1 at pole q=0b{:b}.", q_i)
        })?;
        let p_i = invert_factor_for_group(&a_valid, k_i, q_i, d_i, group)?;
        factors.push((p_i, q_pow));
        cur_p = a_valid
            .mul(&cur_p)
            .div_exact_scalar(poly_mul_u64(q_pow, q_pow))?;
    }

    if cur_p != PolyMatrixGF2::identity_scaled(n, 1) {
        return Err("Residual after stripping all poles in Alg 1 did not reduce to I_n.".to_string());
    }
    Ok(factors)
}

#[derive(Clone, Debug)]
pub struct Alg2DecompositionOutcome {
    pub factored: bool,
    pub chosen_s: Option<usize>,
    pub p1: Option<PolyMatrixGF2>,
    pub p2: Option<PolyMatrixGF2>,
    pub gate_trace: Vec<(usize, usize, usize, usize)>,
}

/// Algorithm 2 (Li, Li, & Ye arXiv:2611.33837v1 adapted to GF(2) / GF(2^k))
/// with Theorem 4.5 Linear Rank-Defect Gatekeeper (`2s - 1 < d`).
pub fn decompose_single_pole_alg2(
    p_mat: &PolyMatrixGF2,
    k_deg: usize,
    q_mask: u64,
    d_mult: usize,
    group: &GroupConstraintKind<'_>,
) -> Result<Alg2DecompositionOutcome, String> {
    let n = p_mat.dim;
    let fld = GF2kExtension::new(k_deg, q_mask)?;
    let mut gate_trace = Vec::new();
    let mut s = 1usize;

    while 2 * s - 1 < d_mult {
        let sys = unfold_hasse_linear_system(p_mat, s, &fld);
        gate_trace.push((s, sys.rank_t, sys.rank_aug, sys.rank_defect));
        if sys.rank_defect == 0 {
            let ks = k_deg * s;
            let q_s = poly_pow_u64(q_mask, s);
            if let Some(x_center) = centered_particular_solution(&sys, q_s) {
                let max_enum = 1usize << sys.null_basis.len().min(12);
                for mask_idx in 0..max_enum {
                    let mut cand_x = x_center.clone();
                    for (b_i, nv) in sys.null_basis.iter().take(12).enumerate() {
                        if ((mask_idx >> b_i) & 1) != 0 {
                            cand_x.xor_assign(nv);
                        }
                    }
                    let cand_a = decode_monic_a_poly_matrix(&cand_x, n, ks);
                    if verify_group_curve(&cand_a, q_s, group) {
                        let p1 = invert_factor_for_group(&cand_a, k_deg, q_mask, s, group)?;
                        let p2 = cand_a
                            .mul(p_mat)
                            .div_exact_scalar(poly_mul_u64(q_s, q_s))?;
                        return Ok(Alg2DecompositionOutcome {
                            factored: true,
                            chosen_s: Some(s),
                            p1: Some(p1),
                            p2: Some(p2),
                            gate_trace,
                        });
                    }
                }
            }
        }
        s += 1;
    }

    Ok(Alg2DecompositionOutcome {
        factored: false,
        chosen_s: None,
        p1: None,
        p2: None,
        gate_trace,
    })
}

pub fn build_sp_elementary_factor(
    n: usize,
    pair_idx: usize,
    k: usize,
    q_mask: u64,
) -> PolyMatrixGF2 {
    let q_sq = poly_mul_u64(q_mask, q_mask);
    let r_tail = q_sq ^ (1u64 << (2 * k));
    let u_poly = r_tail >> k;
    let rem_poly = r_tail & ((1u64 << k) - 1);
    let mut p = PolyMatrixGF2::identity_scaled(n, q_mask);
    let u_i = 2 * pair_idx;
    let v_i = 2 * pair_idx + 1;
    p.entries[u_i][u_i] = (1u64 << k) ^ u_poly;
    p.entries[u_i][v_i] = rem_poly;
    p.entries[v_i][u_i] = 1;
    p.entries[v_i][v_i] = 1u64 << k;
    p
}

// ============================================================================
// SECTION 5: LIE DERIVATION INTEGRABILITY, WEISFEILER-FROBENIUS TRANSPORTERS,
//            EXPONENTIAL-FREE H^2 ORBIT COLLAPSE & 2^n SHELL-LIFTING SIEVE
// ============================================================================

/// Extracts exact tangent derivation D = P_{D_tot - 1} + c_{D_tot - 1} I_d at
/// t = infinity for gamma(t) = P(t) / q(t)^d = I_d + t^{-1} D + O(t^{-2}).
pub fn extract_tangent_derivation_at_infinity(
    p_mat: &PolyMatrixGF2,
    q_d_poly: u64,
) -> Vec<Vec<u8>> {
    let n = p_mat.dim;
    let d_tot = poly_deg_u64(q_d_poly).unwrap_or(0);
    let c_sub = if d_tot >= 1 {
        ((q_d_poly >> (d_tot - 1)) & 1) as u8
    } else {
        0
    };
    let mut out = vec![vec![0u8; n]; n];
    for i in 0..n {
        for j in 0..n {
            let p_bit = if d_tot >= 1 {
                ((p_mat.entries[i][j] >> (d_tot - 1)) & 1) as u8
            } else {
                0
            };
            out[i][j] = p_bit ^ if i == j { c_sub } else { 0 };
        }
    }
    out
}

/// Computes exact basis of Der(g) <= gl_d(GF(2)), packed with bit (i*d + j) = D_{i,j}
/// where column j is D(e_j).
pub fn compute_derivation_basis_col_major(alg: &DGridLieAlgebra) -> Vec<DynamicBitVec> {
    let d = alg.dim;
    let num_vars = d * d;
    let mut eq_rows = Vec::new();

    for u in 0..d {
        for v in (u + 1)..d {
            let buv = &alg.br[u][v];
            for k in 0..d {
                let mut row = DynamicBitVec::zero(num_vars);
                for idx_m in buv.iter_ones() {
                    row.flip_bit(k * d + idx_m);
                }
                for i in 0..d {
                    if alg.br[i][v].get_bit(k) {
                        row.flip_bit(i * d + u);
                    }
                    if alg.br[u][i].get_bit(k) {
                        row.flip_bit(i * d + v);
                    }
                }
                if !row.is_zero() {
                    eq_rows.push(row);
                }
            }
        }
    }
    gf2_nullspace(&eq_rows, num_vars)
}

/// Tests the exact characteristic-2 second-order divided-square obstruction
/// [Omega_D] == 0 in H^2(g, g): whether E_2 in gl_d(GF(2)) exists solving
///   E_2([e_u, e_v]) + [E_2 e_u, e_v] + [e_u, E_2 e_v] = [D e_u, D e_v].
pub fn second_order_integrability_check(
    alg: &DGridLieAlgebra,
    d_packed: &DynamicBitVec,
) -> (bool, usize) {
    let d = alg.dim;
    let num_vars = d * d;
    let mut d_cols = vec![DynamicBitVec::zero(d); d];
    for ij in d_packed.iter_ones() {
        d_cols[ij % d].set_bit(ij / d);
    }

    let br_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
        let mut acc = DynamicBitVec::zero(d);
        for ix in x.iter_ones() {
            acc.xor_assign(&alg.ad_on_vec(ix, y));
        }
        acc
    };

    let mut eq_rows = Vec::new();
    let mut rhs_bits = Vec::new();
    for u in 0..d {
        for v in (u + 1)..d {
            let buv = &alg.br[u][v];
            let omega = br_vecs(&d_cols[u], &d_cols[v]);
            for k in 0..d {
                let mut row = DynamicBitVec::zero(num_vars);
                for idx_m in buv.iter_ones() {
                    row.flip_bit(k * d + idx_m);
                }
                for i in 0..d {
                    if alg.br[i][v].get_bit(k) {
                        row.flip_bit(i * d + u);
                    }
                    if alg.br[u][i].get_bit(k) {
                        row.flip_bit(i * d + v);
                    }
                }
                let rb = if omega.get_bit(k) { 1u8 } else { 0u8 };
                if !row.is_zero() || rb != 0 {
                    eq_rows.push(row);
                    rhs_bits.push(rb);
                }
            }
        }
    }
    let (rk_t, rk_aug, _, _) = solve_gf2_linear_system(&eq_rows, &rhs_bits, num_vars);
    (rk_t == rk_aug, rk_aug.saturating_sub(rk_t))
}

fn mat_cols_square(cols: &[DynamicBitVec], d: usize) -> Vec<DynamicBitVec> {
    (0..d)
        .map(|j| {
            let mut acc = DynamicBitVec::zero(d);
            for k in cols[j].iter_ones() {
                acc.xor_assign(&cols[k]);
            }
            acc
        })
        .collect()
}

fn pack_col_major(cols: &[DynamicBitVec], d: usize) -> DynamicBitVec {
    let mut out = DynamicBitVec::zero(d * d);
    for (j, col) in cols.iter().enumerate() {
        for i in col.iter_ones() {
            out.set_bit(i * d + j);
        }
    }
    out
}

/// Computes the canonical GL(d, GF(2))-invariant Frobenius flag F_1..F_4 and
/// Weisfeiler filtration subspaces {N_1, W_1, [U_1, U_1], Z(N_1), ad^r(N_1)},
/// returning `(frob_flag_dims, end_wf_basis)` for End_{WF}(g) <= gl_d(GF(2)).
pub fn compute_weisfeiler_frobenius_transporter_basis(
    alg: &DGridLieAlgebra,
) -> ([usize; 4], Vec<DynamicBitVec>) {
    let d = alg.dim;
    let mut cur_pow: Vec<Vec<DynamicBitVec>> = (0..d)
        .map(|x| (0..d).map(|j| alg.br[x][j].clone()).collect())
        .collect();

    let mut v_bas = LinearBasisGF2::new(d * d);
    for x in 0..d {
        v_bas.insert(&pack_col_major(&cur_pow[x], d));
    }

    let mut flags: Vec<Vec<DynamicBitVec>> = Vec::with_capacity(4);
    let mut flag_dims = [0usize; 4];

    for step in 0..4 {
        for x in 0..d {
            cur_pow[x] = mat_cols_square(&cur_pow[x], d);
        }
        let mut active_bits = BTreeSet::new();
        let mut quot_vecs = Vec::with_capacity(d);
        for x in 0..d {
            let qv = v_bas.reduce_quotient(&pack_col_major(&cur_pow[x], d));
            for b in qv.iter_ones() {
                active_bits.insert(b);
            }
            quot_vecs.push(qv);
        }
        let mut eqs = Vec::with_capacity(active_bits.len());
        for b in active_bits {
            let mut row = DynamicBitVec::zero(d);
            for x in 0..d {
                if quot_vecs[x].get_bit(b) {
                    row.set_bit(x);
                }
            }
            eqs.push(row);
        }
        let f_k = gf2_nullspace(&eqs, d);
        flag_dims[step] = f_k.len();
        flags.push(f_k);

        for x in 0..d {
            v_bas.insert(&pack_col_major(&cur_pow[x], d));
        }
    }

    let br_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
        let mut acc = DynamicBitVec::zero(d);
        for ix in x.iter_ones() {
            acc.xor_assign(&alg.ad_on_vec(ix, y));
        }
        acc
    };

    let sub_from_eqs = |parent: &[DynamicBitVec], eqs: &[DynamicBitVec]| -> Vec<DynamicBitVec> {
        if parent.is_empty() {
            return Vec::new();
        }
        let coords = gf2_nullspace(eqs, parent.len());
        coords
            .into_iter()
            .map(|cm| {
                let mut v = DynamicBitVec::zero(d);
                for idx in cm.iter_ones() {
                    v.xor_assign(&parent[idx]);
                }
                v
            })
            .collect()
    };

    let u1 = &flags[0];
    let u1_ann = if u1.is_empty() {
        Vec::new()
    } else {
        gf2_nullspace(u1, d)
    };

    let mut n1_eqs = Vec::new();
    for y in 0..d {
        let ey = DynamicBitVec::unit(d, y);
        for w in &u1_ann {
            let mut em = DynamicBitVec::zero(u1.len());
            for (idx, ub) in u1.iter().enumerate() {
                if br_vecs(ub, &ey).dot_mod2(w) != 0 {
                    em.set_bit(idx);
                }
            }
            if !em.is_zero() {
                n1_eqs.push(em);
            }
        }
    }
    let n1 = sub_from_eqs(u1, &n1_eqs);

    let mut w1_eqs = Vec::new();
    for ub2 in u1 {
        for w in &u1_ann {
            let mut em = DynamicBitVec::zero(u1.len());
            for (idx, ub) in u1.iter().enumerate() {
                if br_vecs(ub, ub2).dot_mod2(w) != 0 {
                    em.set_bit(idx);
                }
            }
            if !em.is_zero() {
                w1_eqs.push(em);
            }
        }
    }
    let w1 = sub_from_eqs(u1, &w1_eqs);

    let mut bas_u1c = LinearBasisGF2::new(d);
    for i in 0..u1.len() {
        for j in (i + 1)..u1.len() {
            bas_u1c.insert(&br_vecs(&u1[i], &u1[j]));
        }
    }
    let u1_comm: Vec<DynamicBitVec> = bas_u1c.pivots.values().cloned().collect();

    let mut zn1_eqs = Vec::new();
    for nb2 in &n1 {
        for bit_k in 0..d {
            let mut em = DynamicBitVec::zero(n1.len());
            for (idx, nb) in n1.iter().enumerate() {
                if br_vecs(nb, nb2).get_bit(bit_k) {
                    em.set_bit(idx);
                }
            }
            if !em.is_zero() {
                zn1_eqs.push(em);
            }
        }
    }
    let zn1 = sub_from_eqs(&n1, &zn1_eqs);

    let mut filt = Vec::new();
    let mut cur_sub = n1.clone();
    for _ in 0..6 {
        if cur_sub.is_empty() {
            break;
        }
        filt.push(cur_sub.clone());
        let mut bn = LinearBasisGF2::new(d);
        for v in &cur_sub {
            for nv in &n1 {
                bn.insert(&br_vecs(nv, v));
            }
        }
        let nxt: Vec<DynamicBitVec> = bn.pivots.values().cloned().collect();
        if nxt.len() == cur_sub.len() {
            break;
        }
        cur_sub = nxt;
    }

    let mut all_subs = flags;
    all_subs.push(n1);
    all_subs.push(w1);
    all_subs.push(u1_comm);
    all_subs.push(zn1);
    all_subs.extend(filt);

    let mut end_eqs = Vec::new();
    for sb in &all_subs {
        if sb.is_empty() || sb.len() == d {
            continue;
        }
        let ann = gf2_nullspace(sb, d);
        for v_vec in sb {
            let v_ones = v_vec.iter_ones();
            for w_vec in &ann {
                let mut em = DynamicBitVec::zero(d * d);
                for i in w_vec.iter_ones() {
                    for &j in &v_ones {
                        em.flip_bit(i * d + j);
                    }
                }
                if !em.is_zero() {
                    end_eqs.push(em);
                }
            }
        }
    }
    (flag_dims, gf2_nullspace(&end_eqs, d * d))
}

/// Builds the full 2^m-dimensional Witt shell W(1; m) as a `DGridLieAlgebra`
/// (whose indices 0..2^m-1 embed simple Zassenhaus W(1; m)' bracket-for-bracket).
pub fn build_w1_full_shell_dgrid(name: &str, m: u32) -> DGridLieAlgebra {
    let dim = 1usize << m;
    assert!(dim <= 128);
    let mut rows = vec![vec![0u128; dim]; dim];
    for i in 0..dim {
        for j in (i + 1)..dim {
            let k_sum = i + j;
            if k_sum >= 1 && (k_sum - 1) < dim {
                let k = k_sum - 1;
                let c1 = if i == 0 || (((j - 1) & i) == 0) { 1u8 } else { 0u8 };
                let c2 = if j == 0 || (((i - 1) & j) == 0) { 1u8 } else { 0u8 };
                if ((c1 ^ c2) & 1) != 0 {
                    rows[i][j] = 1u128 << k;
                    rows[j][i] = 1u128 << k;
                }
            }
        }
    }
    DGridLieAlgebra::from_u128_brackets(name, dim, &rows)
}

/// Builds the full 2^{m1+m2}-dimensional 2D divided-power Poisson shell O(2; (m1, m2))
/// (retaining both constant 1 and top monomial x_1^{(p1-1)} x_2^{(p2-1)}) using `dp_mul`.
pub fn build_poisson_2d_full_shell_dgrid(name: &str, m1: u32, m2: u32) -> DGridLieAlgebra {
    let p1 = 1u32 << m1;
    let p2 = 1u32 << m2;
    let mut monos = Vec::with_capacity((p1 * p2) as usize);
    let mut idx_of = BTreeMap::new();
    for a in 0..p1 {
        for b in 0..p2 {
            let v = vec![a, b];
            idx_of.insert(v.clone(), monos.len());
            monos.push(v);
        }
    }
    let dim = monos.len();
    assert!(dim <= 128);
    let mut rows = vec![vec![0u128; dim]; dim];
    for u in 0..dim {
        for v in (u + 1)..dim {
            let (a1, a2) = (monos[u][0], monos[u][1]);
            let (b1, b2) = (monos[v][0], monos[v][1]);
            let mut acc = 0u128;
            if a1 > 0 && b2 > 0 {
                if let Some(prod) = dp_mul(&[a1 - 1, a2], &[b1, b2 - 1]) {
                    if let Some(&idx) = idx_of.get(&prod) {
                        acc ^= 1u128 << idx;
                    }
                }
            }
            if a2 > 0 && b1 > 0 {
                if let Some(prod) = dp_mul(&[a1, a2 - 1], &[b1 - 1, b2]) {
                    if let Some(&idx) = idx_of.get(&prod) {
                        acc ^= 1u128 << idx;
                    }
                }
            }
            rows[u][v] = acc;
            rows[v][u] = acc;
        }
    }
    let mut alg = DGridLieAlgebra::from_u128_brackets(name, dim, &rows);
    alg.monomials = monos;
    alg.idx_of = idx_of;
    alg
}

pub fn build_split_central_extension_dgrid(base: &DGridLieAlgebra, ext_dim: usize) -> DGridLieAlgebra {
    let total_d = base.dim + ext_dim;
    assert!(total_d <= 128);
    let mut rows = vec![vec![0u128; total_d]; total_d];
    for i in 0..base.dim {
        for j in 0..base.dim {
            let mut mask = 0u128;
            for b in base.br[i][j].iter_ones() {
                mask |= 1u128 << b;
            }
            rows[i][j] = mask;
        }
    }
    let name = format!("{}_SplitExt{}", base.spec.name, total_d);
    DGridLieAlgebra::from_u128_brackets(&name, total_d, &rows)
}

/// Tests whether a 2nd-order obstructed inner derivation ad_{e_{x_idx}} on a
/// `core_dim` simple core becomes unobstructed when E_2 : core -> shell_alg
/// routes through the ambient shell.
pub fn check_shell_cochain_lift(
    core_dim: usize,
    shell_alg: &DGridLieAlgebra,
    x_idx: usize,
) -> (bool, usize) {
    let sh_d = shell_alg.dim;
    let num_vars = sh_d * core_dim;
    let d_cols: Vec<DynamicBitVec> = (0..core_dim)
        .map(|j| shell_alg.br[x_idx][j].clone())
        .collect();

    let br_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
        let mut acc = DynamicBitVec::zero(sh_d);
        for ix in x.iter_ones() {
            acc.xor_assign(&shell_alg.ad_on_vec(ix, y));
        }
        acc
    };

    let mut eq_rows = Vec::new();
    let mut rhs_bits = Vec::new();
    for u in 0..core_dim {
        for v in (u + 1)..core_dim {
            let buv = &shell_alg.br[u][v];
            let omega = br_vecs(&d_cols[u], &d_cols[v]);
            for k in 0..core_dim {
                let mut row = DynamicBitVec::zero(num_vars);
                for im in buv.iter_ones() {
                    if im < core_dim {
                        row.flip_bit(k * core_dim + im);
                    }
                }
                for ii in 0..sh_d {
                    if shell_alg.br[ii][v].get_bit(k) {
                        row.flip_bit(ii * core_dim + u);
                    }
                    if shell_alg.br[u][ii].get_bit(k) {
                        row.flip_bit(ii * core_dim + v);
                    }
                }
                let rb = if omega.get_bit(k) { 1u8 } else { 0u8 };
                if !row.is_zero() || rb != 0 {
                    eq_rows.push(row);
                    rhs_bits.push(rb);
                }
            }
        }
    }
    let (rk_t, rk_aug, _, _) = solve_gf2_linear_system(&eq_rows, &rhs_bits, num_vars);
    (rk_t == rk_aug, rk_aug.saturating_sub(rk_t))
}

/// Constructs exact rational curve P(t)/q(t)^{d_pole} in Aut(W(1; m_ht)')(GF(2)(t))
/// via divided-power diffeomorphism conjugation Phi_u(x) = x + u * x^{(c_shift)}
/// for popcount(c_shift) >= 2.
pub fn build_witt_dp_conj_curve(
    m_ht: u32,
    c_shift: usize,
    q_mask: u64,
) -> Result<(PolyMatrixGF2, u64, usize), String> {
    if c_shift < 3 || c_shift.count_ones() < 2 {
        return Err("c_shift must satisfy c_shift >= 3 and popcount(c_shift) >= 2.".to_string());
    }
    let dp_pow_c = |c_val: usize, j_val: usize| -> bool {
        if j_val == 0 {
            return true;
        }
        let cj = c_val * j_val;
        let v2 = (cj - (cj.count_ones() as usize))
            .saturating_sub(j_val * (c_val - (c_val.count_ones() as usize)) + (j_val - (j_val.count_ones() as usize)));
        v2 == 0
    };

    let n_alg = 1usize << m_ht;
    let d_core = n_alg - 1;
    let mut phi_u = PolyMatrixGF2::zero(n_alg);
    for k in 0..n_alg {
        for j in 0..=k {
            if dp_pow_c(c_shift, j) {
                let dx1 = k - j;
                let dx2 = c_shift * j;
                if (dx1 & dx2) == 0 && (dx1 | dx2) < n_alg {
                    phi_u.entries[dx1 | dx2][k] ^= 1u64 << j;
                }
            }
        }
    }

    let id_m = PolyMatrixGF2::identity_scaled(n_alg, 1);
    let n_mat = phi_u.add(&id_m);
    let mut phi_inv = id_m.clone();
    let mut cur_p = n_mat.clone();
    for _ in 0..n_alg {
        if cur_p == PolyMatrixGF2::zero(n_alg) {
            break;
        }
        phi_inv = phi_inv.add(&cur_p);
        cur_p = cur_p.mul(&n_mat);
    }

    let mut cols_u = vec![vec![0u64; d_core]; d_core];
    let mut max_u_deg = 0usize;
    for a in 0..d_core {
        let mut inter_u = vec![0u64; n_alg];
        for k in 1..n_alg {
            let uk = phi_inv.entries[k][1];
            if uk != 0 && ((a & (k - 1)) == 0) && ((a | (k - 1)) < n_alg) {
                inter_u[a | (k - 1)] ^= uk;
            }
        }
        let mut out_u = vec![0u64; n_alg];
        for idx_s in 0..n_alg {
            if inter_u[idx_s] != 0 {
                for r_out in 0..n_alg {
                    let prs = phi_u.entries[r_out][idx_s];
                    if prs != 0 {
                        out_u[r_out] ^= poly_mul_u64(prs, inter_u[idx_s]);
                    }
                }
            }
        }
        if out_u[d_core] != 0 {
            return Err("Conjugated derivation leaked onto top Witt monomial.".to_string());
        }
        for r_out in 0..d_core {
            cols_u[r_out][a] = out_u[r_out];
            if let Some(dg) = poly_deg_u64(out_u[r_out]) {
                if dg > max_u_deg {
                    max_u_deg = dg;
                }
            }
        }
    }

    let q_tot = poly_pow_u64(q_mask, max_u_deg);
    let mut p_mat = PolyMatrixGF2::zero(d_core);
    for r_out in 0..d_core {
        for a in 0..d_core {
            let up = cols_u[r_out][a];
            for j_pow in 0..=max_u_deg {
                if ((up >> j_pow) & 1) != 0 {
                    p_mat.entries[r_out][a] ^= poly_pow_u64(q_mask, max_u_deg - j_pow);
                }
            }
        }
    }
    Ok((p_mat, q_tot, max_u_deg))
}

/// Evaluates exponential-free rational-curve orbit collapse on H^2(W(1; 3)', W(1; 3)')
/// (d = 7, dim H^2 = 7, 127 non-zero cocycle classes -> 55 orbits).
pub fn collapse_h2_orbits_on_w1_3(w7: &DGridLieAlgebra) -> Result<(usize, usize, usize), String> {
    let d = w7.dim;
    assert_eq!(d, 7);
    let mut pairs = Vec::new();
    let mut pair_idx = BTreeMap::new();
    for u in 0..d {
        for v in (u + 1)..d {
            pair_idx.insert((u, v), pairs.len());
            pairs.push((u, v));
        }
    }
    let num_c2 = pairs.len() * d;

    let mut z2_eqs = Vec::new();
    for u in 0..d {
        for v in (u + 1)..d {
            for w in (v + 1)..d {
                for out_k in 0..d {
                    let mut rm = DynamicBitVec::zero(num_c2);
                    for &(x_t, (y_t, z_t)) in &[(u, (v, w)), (v, (u, w)), (w, (u, v))] {
                        let p_i = pair_idx[&(y_t.min(z_t), y_t.max(z_t))];
                        for m_i in 0..d {
                            if w7.br[x_t][m_i].get_bit(out_k) {
                                rm.flip_bit(p_i * d + m_i);
                            }
                        }
                    }
                    for &((x_t, y_t), z_t) in &[((u, v), w), ((v, w), u), ((u, w), v)] {
                        for m_i in w7.br[x_t][y_t].iter_ones() {
                            if m_i != z_t {
                                let p_i = pair_idx[&(m_i.min(z_t), m_i.max(z_t))];
                                rm.flip_bit(p_i * d + out_k);
                            }
                        }
                    }
                    if !rm.is_zero() {
                        z2_eqs.push(rm);
                    }
                }
            }
        }
    }
    let z2_basis = gf2_nullspace(&z2_eqs, num_c2);

    let mut b2_bas = LinearBasisGF2::new(num_c2);
    for f_r in 0..d {
        for f_c in 0..d {
            let mut cochain = DynamicBitVec::zero(num_c2);
            for (p_i, &(u, v)) in pairs.iter().enumerate() {
                let mut out_m = DynamicBitVec::zero(d);
                if w7.br[u][v].get_bit(f_c) {
                    out_m.flip_bit(f_r);
                }
                if u == f_c {
                    out_m.xor_assign(&w7.br[f_r][v]);
                }
                if v == f_c {
                    out_m.xor_assign(&w7.br[u][f_r]);
                }
                for k in out_m.iter_ones() {
                    cochain.set_bit(p_i * d + k);
                }
            }
            b2_bas.insert(&cochain);
        }
    }

    let b2_list: Vec<DynamicBitVec> = b2_bas.pivots.values().cloned().collect();
    let mut full_bas = b2_bas.clone();
    let mut h2_reps = Vec::new();
    for zb in &z2_basis {
        if full_bas.insert(zb) {
            h2_reps.push(zb.clone());
        }
    }
    let h2_dim = h2_reps.len();

    let mut cols_all = b2_list.clone();
    cols_all.extend(h2_reps.iter().cloned());
    let mut row_eqs_all = Vec::with_capacity(num_c2);
    for bit_r in 0..num_c2 {
        let mut rvec = DynamicBitVec::zero(cols_all.len());
        for (c_i, cv) in cols_all.iter().enumerate() {
            if cv.get_bit(bit_r) {
                rvec.set_bit(c_i);
            }
        }
        row_eqs_all.push(rvec);
    }

    let ders = compute_derivation_basis_col_major(w7);
    let mut aut_specs: Vec<Vec<Vec<u8>>> = Vec::new();
    for mask_d in 1usize..(1usize << ders.len()) {
        let mut dm = DynamicBitVec::zero(d * d);
        for (bi, db) in ders.iter().enumerate() {
            if ((mask_d >> bi) & 1) != 0 {
                dm.xor_assign(db);
            }
        }
        let mut p_lin = PolyMatrixGF2::identity_scaled(d, 0b11);
        for ij in dm.iter_ones() {
            p_lin.entries[ij / d][ij % d] ^= 1;
        }
        if verify_lie_automorphism_curve(w7, &p_lin, 0b11) {
            aut_specs.push(p_lin.eval_gf2(0));
        }
    }
    for c_sh in [3usize, 5, 6, 7] {
        let (pm_c, _, _) = build_witt_dp_conj_curve(3, c_sh, 0b111)?;
        aut_specs.push(pm_c.eval_gf2(0));
        aut_specs.push(pm_c.eval_gf2(1));
    }

    let mut h2_gens: Vec<Vec<usize>> = Vec::new();
    for phi in &aut_specs {
        let phi_inv = gf2_mat_inv(phi)?;
        let mut cols = Vec::with_capacity(h2_dim);
        for zc in &h2_reps {
            let mut pb = DynamicBitVec::zero(num_c2);
            for (p_i, &(u, v)) in pairs.iter().enumerate() {
                let mut psi_val = 0u8;
                for a in 0..d {
                    if phi[a][u] == 0 {
                        continue;
                    }
                    for b in 0..d {
                        if phi[b][v] == 0 || a == b {
                            continue;
                        }
                        let q_i = pair_idx[&(a.min(b), a.max(b))];
                        for k_bit in 0..d {
                            if zc.get_bit(q_i * d + k_bit) {
                                psi_val ^= 1u8 << k_bit;
                            }
                        }
                    }
                }
                for k in 0..d {
                    let mut bit = 0u8;
                    for m_i in 0..d {
                        if ((psi_val >> m_i) & 1) != 0 && phi_inv[k][m_i] != 0 {
                            bit ^= 1;
                        }
                    }
                    if bit != 0 {
                        pb.set_bit(p_i * d + k);
                    }
                }
            }
            let rhs: Vec<u8> = (0..num_c2).map(|r| if pb.get_bit(r) { 1 } else { 0 }).collect();
            let (rk_t, rk_a, x0_opt, _) =
                solve_gf2_linear_system(&row_eqs_all, &rhs, cols_all.len());
            if rk_t != rk_a {
                return Err("Pullback cochain escaped Z^2.".to_string());
            }
            let x0 = x0_opt.ok_or("Missing H^2 coordinate solution")?;
            let mut coord_mask = 0usize;
            for j in 0..h2_dim {
                if x0.get_bit(b2_list.len() + j) {
                    coord_mask |= 1usize << j;
                }
            }
            cols.push(coord_mask);
        }
        let id_cols: Vec<usize> = (0..h2_dim).map(|j| 1usize << j).collect();
        if cols != id_cols && !h2_gens.contains(&cols) {
            h2_gens.push(cols);
        }
    }

    let mut visited = BTreeSet::new();
    let mut orbits = 0usize;
    let total_nonzero = (1usize << h2_dim) - 1;
    for v in 1..=total_nonzero {
        if visited.contains(&v) {
            continue;
        }
        orbits += 1;
        let mut stack = vec![v];
        visited.insert(v);
        while let Some(cur) = stack.pop() {
            for hm in &h2_gens {
                let mut nxt = 0usize;
                for j in 0..h2_dim {
                    if ((cur >> j) & 1) != 0 {
                        nxt ^= hm[j];
                    }
                }
                if visited.insert(nxt) {
                    stack.push(nxt);
                }
            }
        }
    }

    Ok((h2_dim, total_nonzero, orbits))
}

// ============================================================================
// SECTION 6: CLI AUDIT RUNNER (`--audit-hasse-sieve`) & ATOMIC JSON EXPORT
// ============================================================================

pub fn run_phase1_hasse_sieve_audit() {
    let t0 = Instant::now();
    let quarantine_path = Path::new("discoveries/phase1_hasse_sieve_quarantine.jsonl");
    let cert_path = Path::new("discoveries/phase1_hasse_rational_sieve_audit.json");

    println!("==========================================================================");
    println!(" PHASE 1: HASSE-SCHMIDT RATIONAL CURVE & 2^n SHELL-LIFTING SIEVE (GF(2))");
    println!("==========================================================================");

    // 1. Multi-orbit Sp_4(GF(2)) decomposition across k = 1, 2, 3, 4 + Birkhoff quarantine
    let j4 = make_symplectic_j(4);
    let s_shear = vec![
        vec![1u8, 0, 1, 0],
        vec![0, 1, 0, 0],
        vec![0, 0, 1, 0],
        vec![0, 1, 0, 1],
    ];
    let s_inv = gf2_mat_inv(&s_shear).expect("Symplectic shear must invert");
    let s_p = PolyMatrixGF2::from_gf2_matrix(&s_shear);
    let s_inv_p = PolyMatrixGF2::from_gf2_matrix(&s_inv);

    let poles_4 = vec![(1usize, 0b11u64, 1usize), (2, 0b111, 1), (3, 0b1011, 1), (4, 0b10011, 1)];
    let f_true = vec![
        build_sp_elementary_factor(4, 0, 1, 0b11),
        build_sp_elementary_factor(4, 1, 2, 0b111),
        s_p.mul(&build_sp_elementary_factor(4, 0, 3, 0b1011)).mul(&s_inv_p),
        s_inv_p.mul(&build_sp_elementary_factor(4, 1, 4, 0b10011)).mul(&s_p),
    ];
    let mut p_comp = PolyMatrixGF2::identity_scaled(4, 1);
    for fm in &f_true {
        p_comp = p_comp.mul(fm);
    }
    let grp_sp4 = GroupConstraintKind::Symplectic { j_form: j4.clone() };
    let rec_sp4 = decompose_multi_pole_alg1(&p_comp, &poles_4, &grp_sp4)
        .expect("4-orbit Sp_4 Alg 1 decomposition failed");
    for (idx, (pf, _)) in rec_sp4.iter().enumerate() {
        assert_eq!(pf, &f_true[idx]);
    }

    let mut rev_poles = poles_4.clone();
    rev_poles.reverse();
    if let Err(reason) = decompose_multi_pole_alg1(&p_comp, &rev_poles, &grp_sp4) {
        let _ = append_quarantine_log(quarantine_path, "Sp4_Reversed_Isotropic_Birkhoff_Cell", &reason);
        println!("  [QUARANTINED TRAP] Reversed Sp_4 pole order caught & logged: {}", reason);
    }

    // 2. Theorem 4.5 rank-defect gatekeeper across k = 1, 2, 3, 4
    for (kd, qm) in [(1usize, 0b11u64), (2, 0b111), (3, 0b1011), (4, 0b10011)] {
        let q2 = poly_mul_u64(qm, qm);
        let q4 = poly_mul_u64(q2, q2);
        let mut b1 = PolyMatrixGF2::identity_scaled(4, q2);
        b1.entries[0][1] ^= 1;
        let mut b2 = PolyMatrixGF2::identity_scaled(4, q2);
        b2.entries[1][0] ^= 1;
        let p_d4 = b1.mul(&b2);

        let mut p_d4_ext = PolyMatrixGF2::identity_scaled(6, q4);
        for u in 0..4 {
            for v in 0..4 {
                p_d4_ext.entries[2 + u][2 + v] = p_d4.entries[u][v];
            }
        }
        let fld = GF2kExtension::new(kd, qm).unwrap();
        for s_val in [1usize, 2] {
            let ib = unfold_hasse_linear_system(&p_d4, s_val, &fld);
            let ie = unfold_hasse_linear_system(&p_d4_ext, s_val, &fld);
            assert_eq!(ib.rank_t, 4 * ib.rank_q);
            assert_eq!(ie.rank_t, 6 * ie.rank_q);
            assert_eq!(ib.rank_defect, ie.rank_defect);
        }
        let out_alg2 = decompose_single_pole_alg2(&p_d4, kd, qm, 4, &grp_sp4).unwrap();
        assert!(out_alg2.factored && out_alg2.chosen_s == Some(2));
    }
    println!("  [THEOREM 4.5 PASS] Rank-defect invariance & Alg 2 verified across k = 1, 2, 3, 4.");

    // 3. Seed census across d = 3, 7, 14, 15 (including KK_H3_Pi12I3), 16, 31
    let kk_spec_15 = DGridSpec {
        name: "KK_H3_Pi12I3(1,2;1)_d15".to_string(),
        heights: vec![1, 2, 1],
        symp_pairs: 1,
        phi1_volume_twist: false,
        kk_twists: vec![KkTwistSpec {
            partner_symp_var: 0,
            carrier_monomial: vec![0, 3, 1],
            diag_var: 2,
        }],
        drop_top_monomial: false,
    };

    let seeds: Vec<DGridLieAlgebra> = vec![
        DGridLieAlgebra::build(DGridSpec::plain("W(1;2)_prime_d3", &[2], 0)).unwrap(),
        DGridLieAlgebra::build(DGridSpec::plain("W(1;3)_prime_d7", &[3], 0)).unwrap(),
        DGridLieAlgebra::build(DGridSpec {
            name: "H2(2,2)_Derived_d14".to_string(),
            heights: vec![2, 2],
            symp_pairs: 1,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: true,
        })
        .unwrap(),
        DGridLieAlgebra::build(DGridSpec {
            name: "Kap1(4)_Derived_d14".to_string(),
            heights: vec![1, 1, 1, 1],
            symp_pairs: 0,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: true,
        })
        .unwrap(),
        DGridLieAlgebra::build(DGridSpec::plain("W(1;4)_prime_d15", &[4], 0)).unwrap(),
        DGridLieAlgebra::build(DGridSpec {
            name: "H2(2,2)_Phi1_d15".to_string(),
            heights: vec![2, 2],
            symp_pairs: 1,
            phi1_volume_twist: true,
            kk_twists: Vec::new(),
            drop_top_monomial: false,
        })
        .unwrap(),
        DGridLieAlgebra::build(kk_spec_15).unwrap(),
        build_poisson_2d_full_shell_dgrid("O2(2,2)_PoissonShell_d16", 2, 2),
        build_w1_full_shell_dgrid("W(1;4)_FullShell_d16", 4),
        DGridLieAlgebra::build(DGridSpec::plain("W(1;5)_prime_d31", &[5], 0)).unwrap(),
    ];

    let mut json_rows = Vec::new();
    let mut w15_wf_basis: Vec<DynamicBitVec> = Vec::new();

    for alg in &seeds {
        assert_eq!(alg.jacobi_error_count(), 0);
        let two_cl = compute_two_closure_dim(alg);
        let kill_rk = compute_killing_rank(alg);
        let w20 = compute_weisfeiler_20(alg);
        let (f_dims, wf_basis) = compute_weisfeiler_frobenius_transporter_basis(alg);
        let ders = compute_derivation_basis_col_major(alg);
        let lift2 = ders
            .iter()
            .filter(|dm| second_order_integrability_check(alg, dm).0)
            .count();
        let dense = alg.dim * alg.dim;
        let pct = (wf_basis.len() as f64) * 100.0_f64 / (dense as f64);

        if alg.spec.name == "W(1;4)_prime_d15" {
            w15_wf_basis = wf_basis.clone();
        }

        println!(
            "  [d={:2}] {:<26} | Simp:{:<5} | 2Cl:{:2} | Kill:{:2} | FrobOut:{:?} | WF_Trans:{:3}/{:3} ({:4.1}%) | DerLift:{:2}/{:2}",
            alg.dim,
            alg.spec.name,
            alg.is_simple(),
            two_cl,
            kill_rk,
            w20.frob_out,
            wf_basis.len(),
            dense,
            pct,
            lift2,
            ders.len()
        );

        json_rows.push(format!(
            "    {{\"name\":\"{}\",\"dim\":{},\"simple\":{},\"two_cl\":{},\"kill_rk\":{},\"frob_flag\":{:?},\"wf_transporter_dim\":{},\"dense_gl_dim\":{},\"der_dim\":{},\"der_2nd_lift\":{}}}",
            alg.spec.name,
            alg.dim,
            alg.is_simple(),
            two_cl,
            kill_rk,
            f_dims,
            wf_basis.len(),
            dense,
            ders.len(),
            lift2
        ));
    }

    // 4. Killing-free Aut(W(1;4)') Alg 1 + WF-transporter subspace solver
    let w15 = &seeds[4];
    let (p1_w15, _, d1_w15) = build_witt_dp_conj_curve(4, 3, 0b111).unwrap();
    let (p2_w15, _, d2_w15) = build_witt_dp_conj_curve(4, 12, 0b1011).unwrap();
    let prod_w15 = p1_w15.mul(&p2_w15);
    let grp_w15 = GroupConstraintKind::LieAutomorphism { alg: w15 };
    let rec_w15 = decompose_multi_pole_alg1(
        &prod_w15,
        &[(2, 0b111, d1_w15), (3, 0b1011, d2_w15)],
        &grp_w15,
    )
    .unwrap();
    assert_eq!(rec_w15[0].0, p1_w15);
    assert_eq!(rec_w15[1].0, p2_w15);

    let fld_k2 = GF2kExtension::new(2, 0b111).unwrap();
    let red_rep =
        solve_subspace_restricted_hasse_system(&prod_w15, d1_w15, &fld_k2, &w15_wf_basis);
    assert_eq!(red_rep.rank_defect_red, 0);
    assert_eq!(red_rep.corank_red, 0);
    let p1_from_red = invert_single_pole_via_hasse_self_solve(
        red_rep.a_pmat.as_ref().unwrap(),
        2,
        0b111,
        d1_w15,
    )
    .unwrap();
    assert_eq!(p1_from_red, p1_w15);

    // 5. Exponential-free H^2 orbit collapse on W(1;3)' (d = 7)
    let (h2_dim, h2_nonzero, h2_orbits) = collapse_h2_orbits_on_w1_3(&seeds[1]).unwrap();
    println!(
        "  [H^2 ORBIT COLLAPSE] W(1;3)' (d=7): dim H^2 = {}, {} non-zero cocycles -> {} rational Aut-orbits (no exp!).",
        h2_dim, h2_nonzero, h2_orbits
    );

    // 6. Split vs Non-Split 2^n Shell-Lifting Sieve (14->16, 15->16, 31->32)
    let w16_split = build_split_central_extension_dgrid(w15, 1);
    let w16_dp = &seeds[8];
    let (_, def16_sp) = check_shell_cochain_lift(15, &w16_split, 8);
    let (ok16_ns, def16_ns) = check_shell_cochain_lift(15, w16_dp, 8);
    assert_eq!(def16_sp, 1);
    assert!(ok16_ns && def16_ns == 0);

    let w31 = &seeds[9];
    let w32_split = build_split_central_extension_dgrid(w31, 1);
    let w32_dp = build_w1_full_shell_dgrid("W(1;5)_FullShell_d32", 5);
    let (_, def32_sp) = check_shell_cochain_lift(31, &w32_split, 16);
    let (ok32_ns, def32_ns) = check_shell_cochain_lift(31, &w32_dp, 16);
    assert_eq!(def32_sp, 1);
    assert!(ok32_ns && def32_ns == 0);

    println!(
        "  [2^n SHELL SIEVE] x^(8)d_x (15->16): split_def={}, W16_def={} | x^(16)d_x (31->32): split_def={}, W32_def={}",
        def16_sp, def16_ns, def32_sp, def32_ns
    );

    let elapsed_s = t0.elapsed().as_secs_f64();
    let payload = format!(
        "{{\n  \"stage\": \"phase1_hasse_rational_sieve\",\n  \"wf_compressed_w15_vars\": [{}, {}],\n  \"w7_h2_orbit_collapse\": [{}, {}],\n  \"shell_cochain_rescues\": {{\"w15_to_16\": [{}, {}], \"w31_to_32\": [{}, {}]}},\n  \"elapsed_seconds\": {:.4},\n  \"seeds\": [\n{}\n  ]\n}}\n",
        red_rep.dense_vars,
        red_rep.reduced_vars,
        h2_nonzero,
        h2_orbits,
        def16_sp,
        def16_ns,
        def32_sp,
        def32_ns,
        elapsed_s * 1.0_f64,
        json_rows.join(",\n")
    );

    if let Err(e) = atomic_write_ascii(cert_path, &payload) {
        eprintln!("  [WARN] Could not write {}: {}", cert_path.display(), e);
    } else {
        println!(
            "\n[+] Exported Phase 1 Hasse-Schmidt Rational Sieve certificate to `{}` in {:.3}s",
            cert_path.display(),
            elapsed_s
        );
    }
}

// ============================================================================
// SECTION 7: UNIT TESTS (`cargo test --release hasse_rational_sieve`)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rabin_and_hasse_leibniz() {
        assert!(verify_gf2_poly_rabin(1, 0b11));
        assert!(verify_gf2_poly_rabin(1, 0b10));
        assert!(verify_gf2_poly_rabin(2, 0b111));
        assert!(!verify_gf2_poly_rabin(2, 0b101));
        assert!(verify_gf2_poly_rabin(3, 0b1011));
        assert!(!verify_gf2_poly_rabin(3, 0b1001));
        assert!(verify_gf2_poly_rabin(4, 0b10011));
        assert!(!verify_gf2_poly_rabin(4, 0b10101));

        for (kd, pm) in [(1usize, 0b11u64), (2, 0b111), (3, 0b1011), (4, 0b10011)] {
            let fld = GF2kExtension::new(kd, pm).unwrap();
            let mut a = PolyMatrixGF2::zero(2);
            a.entries = vec![vec![0b1011, 0b110], vec![0b101, 0b1101]];
            let mut p = PolyMatrixGF2::zero(2);
            p.entries = vec![vec![0b11101, 0b11], vec![0b1001, 0b10111]];
            let ap = a.mul(&p);
            for l in 0..6 {
                let lhs = hasse_deriv_pmat_at_zeta(&ap, l, &fld);
                let mut rhs = vec![vec![0u64; 2]; 2];
                for j in 0..=l {
                    let aj = hasse_deriv_pmat_at_zeta(&a, l - j, &fld);
                    let pj = hasse_deriv_pmat_at_zeta(&p, j, &fld);
                    let term = gf2k_mat_mul(&aj, &pj, &fld);
                    for r in 0..2 {
                        for c in 0..2 {
                            rhs[r][c] ^= term[r][c];
                        }
                    }
                }
                assert_eq!(lhs, rhs);
            }
        }
    }

    #[test]
    fn test_alg1_sp4_four_orbits_and_prop27() {
        let j2 = make_symplectic_j(2);
        let g1 = build_sp_elementary_factor(2, 0, 2, 0b111);
        let s2 = PolyMatrixGF2::from_gf2_matrix(&[vec![1u8, 1], vec![0, 1]]);
        let g2 = s2.mul(&build_sp_elementary_factor(2, 0, 3, 0b1011)).mul(&s2);
        let prod = g1.mul(&g2);
        let grp = GroupConstraintKind::Symplectic { j_form: j2 };

        let fwd = decompose_multi_pole_alg1(&prod, &[(2, 0b111, 1), (3, 0b1011, 1)], &grp).unwrap();
        let rev = decompose_multi_pole_alg1(&prod, &[(3, 0b1011, 1), (2, 0b111, 1)], &grp).unwrap();
        assert_eq!(fwd[0].0, g1);
        assert_eq!(fwd[1].0, g2);
        assert_eq!(rev[0].0.mul(&rev[1].0), prod);
        assert_ne!(rev[0].0, g2);
    }

    #[test]
    fn test_theorem45_gatekeeper_and_alg2() {
        let j4 = make_symplectic_j(4);
        let grp = GroupConstraintKind::Symplectic { j_form: j4 };
        for (kd, qm) in [(1usize, 0b11u64), (2, 0b111), (3, 0b1011), (4, 0b10011)] {
            let q2 = poly_mul_u64(qm, qm);
            let q4 = poly_mul_u64(q2, q2);
            let mut b1 = PolyMatrixGF2::identity_scaled(4, q2);
            b1.entries[0][1] ^= 1;
            let mut b2 = PolyMatrixGF2::identity_scaled(4, q2);
            b2.entries[1][0] ^= 1;
            let p_d4 = b1.mul(&b2);

            let mut p_ext = PolyMatrixGF2::identity_scaled(6, q4);
            for u in 0..4 {
                for v in 0..4 {
                    p_ext.entries[2 + u][2 + v] = p_d4.entries[u][v];
                }
            }
            let fld = GF2kExtension::new(kd, qm).unwrap();
            let ib1 = unfold_hasse_linear_system(&p_d4, 1, &fld);
            let ie1 = unfold_hasse_linear_system(&p_ext, 1, &fld);
            assert_eq!(ib1.rank_defect, 1);
            assert_eq!(ie1.rank_defect, 1);

            let out = decompose_single_pole_alg2(&p_d4, kd, qm, 4, &grp).unwrap();
            assert!(out.factored && out.chosen_s == Some(2));
            assert_eq!(out.p1.unwrap(), b1);
            assert_eq!(out.p2.unwrap(), b2);
        }
    }

    #[test]
    fn test_group_split_and_killing_free_aut_w15() {
        let j2 = make_symplectic_j(2);
        let u_hyp2 = vec![vec![0u8, 1], vec![0, 0]];
        let u_ell2 = vec![vec![1u8, 1], vec![0, 1]];
        let g_sp2 = build_sp_elementary_factor(2, 0, 2, 0b111);
        assert!(verify_symplectic_curve(&g_sp2, 0b111, &j2));
        assert!(verify_orthogonal_curve(&g_sp2, 0b111, &u_ell2));
        assert!(!verify_orthogonal_curve(&g_sp2, 0b111, &u_hyp2));

        let w15 = DGridLieAlgebra::build(DGridSpec::plain("W(1;4)_prime_d15", &[4], 0)).unwrap();
        assert_eq!(compute_killing_rank(&w15), 0);
        let (p1, q1, d1) = build_witt_dp_conj_curve(4, 3, 0b111).unwrap();
        let (p2, _, d2) = build_witt_dp_conj_curve(4, 12, 0b1011).unwrap();
        let d_tan = extract_tangent_derivation_at_infinity(&p1, q1);
        let mut d_packed = DynamicBitVec::zero(15 * 15);
        for i in 0..15 {
            for j in 0..15 {
                if d_tan[i][j] != 0 {
                    d_packed.set_bit(i * 15 + j);
                }
            }
        }
        assert!(second_order_integrability_check(&w15, &d_packed).0);

        let prod = p1.mul(&p2);
        let grp = GroupConstraintKind::LieAutomorphism { alg: &w15 };
        let rec = decompose_multi_pole_alg1(&prod, &[(2, 0b111, d1), (3, 0b1011, d2)], &grp).unwrap();
        assert_eq!(rec[0].0, p1);
        assert_eq!(rec[1].0, p2);
    }

    #[test]
    fn test_wf_transporter_and_shell_sieve_d3_to_d31() {
        let h14 = DGridLieAlgebra::build(DGridSpec {
            name: "H2(2,2)_Derived_d14".to_string(),
            heights: vec![2, 2],
            symp_pairs: 1,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: true,
        })
        .unwrap();
        let kap14 = DGridLieAlgebra::build(DGridSpec {
            name: "Kap1(4)_Derived_d14".to_string(),
            heights: vec![1, 1, 1, 1],
            symp_pairs: 0,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: true,
        })
        .unwrap();
        let (_, wf_h14) = compute_weisfeiler_frobenius_transporter_basis(&h14);
        let (_, wf_kap14) = compute_weisfeiler_frobenius_transporter_basis(&kap14);
        assert_eq!((wf_h14.len(), wf_kap14.len()), (107, 113));

        let w31 = DGridLieAlgebra::build(DGridSpec::plain("W(1;5)_prime_d31", &[5], 0)).unwrap();
        let (_, wf_w31) = compute_weisfeiler_frobenius_transporter_basis(&w31);
        assert_eq!(wf_w31.len(), 530);

        let w32_sp = build_split_central_extension_dgrid(&w31, 1);
        let w32_dp = build_w1_full_shell_dgrid("W32", 5);
        assert_eq!(check_shell_cochain_lift(31, &w32_sp, 16), (false, 1));
        assert_eq!(check_shell_cochain_lift(31, &w32_dp, 16), (true, 0));

        // Bordered 14 -> 16 symplectic shell escape from Theorem 4.5
        let q_m = 0b111u64;
        let q2_m = poly_mul_u64(q_m, q_m);
        let mut p_core = PolyMatrixGF2::identity_scaled(14, q2_m);
        p_core.entries[0][1] ^= 1;
        let mut p_split = PolyMatrixGF2::identity_scaled(16, q2_m);
        for r in 0..14 {
            for c in 0..14 {
                p_split.entries[r][c] = p_core.entries[r][c];
            }
        }
        let mut f_l = PolyMatrixGF2::identity_scaled(16, q_m);
        f_l.entries[0][15] ^= 1;
        f_l.entries[14][1] ^= 1;
        let mut f_r = PolyMatrixGF2::identity_scaled(16, q_m);
        f_r.entries[0][14] ^= 1;
        f_r.entries[15][1] ^= 1;
        let p_ns = f_l.mul(&f_r);

        let fld = GF2kExtension::new(2, q_m).unwrap();
        assert_eq!(unfold_hasse_linear_system(&p_core, 1, &fld).rank_defect, 1);
        assert_eq!(unfold_hasse_linear_system(&p_split, 1, &fld).rank_defect, 1);
        assert_eq!(unfold_hasse_linear_system(&p_ns, 1, &fld).rank_defect, 0);
    }

    #[test]
    fn test_sandwich_equivalence_and_h2_orbit_collapse() {
        let w7 = DGridLieAlgebra::build(DGridSpec::plain("W(1;3)_prime_d7", &[3], 0)).unwrap();
        let (_, _, sq0_cnt, sand_opt) = w7.basis_rank_and_sandwich_stats(true);
        assert_eq!((sq0_cnt, sand_opt), (3, Some(3)));
        let (h2_dim, h2_nz, orbits) = collapse_h2_orbits_on_w1_3(&w7).unwrap();
        assert_eq!((h2_dim, h2_nz, orbits), (7, 127, 55));
    }
}

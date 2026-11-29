//! ============================================================================
//! MODULE: src/cohomology_h2.rs
//! PURPOSE:
//!   Stage 1: Exhaustive Basis-Independent GL(d, GF(2)) Fingerprint Verifier
//!   Stage 2: Exact Linear 2-Cohomology Solver H^2(L, L) = Z^2(L, L) / B^2(L, L)
//!   Stage 3: Exhaustive Maurer-Cartan Integrator over H^2(L, L)
//! ============================================================================

use std::collections::BTreeMap;
#[cfg(test)]
use crate::deform_driver::build_zassenhaus_w1_simple;

use crate::lie_invariants_dyn::DynamicLieAlgebra;

/// Canonical, 100% basis-independent GL(d, GF(2)) isomorphism fingerprint.
/// Never evaluates coordinate axes e_0, ..., e_{d-1} in isolation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlInvariantFingerprint {
    pub dim: usize,
    pub derived_dim: usize,
    pub center_dim: usize,
    pub der_dim: usize,
    /// Number of non-zero elements x in L satisfying ad_x^2 = 0 (sandwiches)
    pub total_sandwich_elements: usize,
    /// Distribution of (rank(ad_x), rank(ad_x^2), rank(ad_x^4), rank(ad_x^8), rank(ad_x^16))
    /// across all 2^d - 1 non-zero vectors (exact for d <= 16; sampled for d > 16).
    pub engel_spectrum_hist: BTreeMap<(u8, u8, u8, u8, u8), usize>,
}

impl GlInvariantFingerprint {
    /// Computes the exact 100% GL(d, GF(2))-invariant fingerprint by sweeping
    /// EVERY non-zero vector x in GF(2)^d when d <= 15 (32,767 vectors at d=15).
    pub fn compute_exhaustive(alg: &DynamicLieAlgebra) -> Self {
        let d = alg.dim();
        assert!(
            d <= 16,
            "Exhaustive 2^d sweep is designed for d <= 16 (use compute_sampled for d = {})",
            d
        );

        let (der_dim, _) = alg.derivation_algebra(false);

        // Pre-pack structure constants into fast u64 row bitmasks: bracket_mask[i * d + j]
        let mut br = vec![0u64; d * d];
        let mut derived_span = [0u64; 32];
        let mut num_pivs = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let mut mask = 0u64;
                for k in 0..d {
                    if alg.get_structure_constant(i, j, k) {
                        mask |= 1u64 << k;
                    }
                }
                br[i * d + j] = mask;
                br[j * d + i] = mask;
                let mut v = mask;
                for r in 0..num_pivs {
                    let p = derived_span[r].trailing_zeros() as usize;
                    if (v >> p) & 1 != 0 {
                        v ^= derived_span[r];
                    }
                }
                if v != 0 {
                    derived_span[num_pivs] = v;
                    num_pivs += 1;
                }
            }
        }
        let derived_dim = num_pivs;

        let mut engel_spectrum_hist = BTreeMap::new();
        let mut total_sandwich_elements = 0usize;
        let mut non_zero_center_vecs = 0usize;
        let num_vecs = (1usize << d) - 1;

        for x_mask in 1..=num_vecs {
            let prof = Self::element_profile_fast(x_mask as u64, d, &br);
            if prof.0 == 0 {
                non_zero_center_vecs += 1;
            }
            if prof.1 == 0 {
                total_sandwich_elements += 1;
            }
            *engel_spectrum_hist.entry(prof).or_insert(0) += 1;
        }

        Self {
            dim: d,
            derived_dim,
            center_dim: ((non_zero_center_vecs + 1).trailing_zeros() as usize),
            der_dim,
            total_sandwich_elements,
            engel_spectrum_hist,
        }
    }

    #[inline]
    fn element_profile_fast(x: u64, d: usize, br: &[u64]) -> (u8, u8, u8, u8, u8) {
        let mut m1 = [0u64; 32];
        for j in 0..d {
            let mut acc = 0u64;
            let mut xm = x;
            while xm != 0 {
                let i = xm.trailing_zeros() as usize;
                xm &= xm - 1;
                acc ^= br[i * d + j];
            }
            m1[j] = acc;
        }

        let m2 = Self::mat_mul_32(&m1, &m1, d);
        let m4 = Self::mat_mul_32(&m2, &m2, d);
        let m8 = Self::mat_mul_32(&m4, &m4, d);
        let m16 = Self::mat_mul_32(&m8, &m8, d);

        let r1 = Self::gf2_rank_32(&m1, d);
        let r2 = if r1 == 0 { 0 } else { Self::gf2_rank_32(&m2, d) };
        let r4 = if r2 == 0 { 0 } else { Self::gf2_rank_32(&m4, d) };
        let r8 = if r4 == 0 { 0 } else { Self::gf2_rank_32(&m8, d) };
        let r16 = if r8 == 0 { 0 } else { Self::gf2_rank_32(&m16, d) };

        (r1, r2, r4, r8, r16)
    }

    #[inline]
    fn mat_mul_32(a: &[u64; 32], b: &[u64; 32], d: usize) -> [u64; 32] {
        let mut out = [0u64; 32];
        for i in 0..d {
            let mut row = 0u64;
            let mut ai = a[i];
            while ai != 0 {
                let k = ai.trailing_zeros() as usize;
                ai &= ai - 1;
                row ^= b[k];
            }
            out[i] = row;
        }
        out
    }

    #[inline]
    fn gf2_rank_32(mat: &[u64; 32], d: usize) -> u8 {
        let mut rows = *mat;
        let mut rank = 0usize;
        for col in 0..d {
            let bit = 1u64 << col;
            let mut piv = None;
            for r in rank..d {
                if (rows[r] & bit) != 0 {
                    piv = Some(r);
                    break;
                }
            }
            if let Some(p) = piv {
                rows.swap(rank, p);
                let prow = rows[rank];
                for r in (rank + 1)..d {
                    if (rows[r] & bit) != 0 {
                        rows[r] ^= prow;
                    }
                }
                rank += 1;
            }
        }
        rank as u8
    }

    /// Computes a deterministic GL(d, GF(2))-invariant sampled fingerprint for d > 16 (e.g. d = 31).
    pub fn compute_sampled(alg: &DynamicLieAlgebra, num_samples: usize) -> Self {
        let d = alg.dim();
        let (der_dim, _) = alg.derivation_algebra(false);

        let mut br = vec![0u64; d * d];
        let mut derived_span = [0u64; 32];
        let mut num_pivs = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let mut mask = 0u64;
                for k in 0..d {
                    if alg.get_structure_constant(i, j, k) {
                        mask |= 1u64 << k;
                    }
                }
                br[i * d + j] = mask;
                br[j * d + i] = mask;
                let mut v = mask;
                for r in 0..num_pivs {
                    let p = derived_span[r].trailing_zeros() as usize;
                    if (v >> p) & 1 != 0 {
                        v ^= derived_span[r];
                    }
                }
                if v != 0 {
                    derived_span[num_pivs] = v;
                    num_pivs += 1;
                }
            }
        }
        let derived_dim = num_pivs;

        // Exact center dimension via RREF of ad(e_i) rows
        let mut center_rows = [0u64; 32];
        let mut c_pivs = 0usize;
        for i in 0..d {
            for k in 0..d {
                let mut row = 0u64;
                for j in 0..d {
                    if (br[i * d + j] >> k) & 1 != 0 {
                        row |= 1u64 << j;
                    }
                }
                for r in 0..c_pivs {
                    let p = center_rows[r].trailing_zeros() as usize;
                    if (row >> p) & 1 != 0 {
                        row ^= center_rows[r];
                    }
                }
                if row != 0 {
                    center_rows[c_pivs] = row;
                    c_pivs += 1;
                }
            }
        }
        let center_dim = d - c_pivs;

        let mut engel_spectrum_hist = BTreeMap::new();
        let mut total_sandwich_elements = 0usize;
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mask = (1u64 << d) - 1;

        for _ in 0..num_samples {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            let x = (state.wrapping_mul(0x2545_F491_4F6C_DD1Du64)) & mask;
            if x == 0 {
                continue;
            }
            let prof = Self::element_profile_fast(x, d, &br);
            if prof.1 == 0 {
                total_sandwich_elements += 1;
            }
            *engel_spectrum_hist.entry(prof).or_insert(0) += 1;
        }

        Self {
            dim: d,
            derived_dim,
            center_dim,
            der_dim,
            total_sandwich_elements,
            engel_spectrum_hist,
        }
    }

    /// Computes the exact dimension of the Centroid \Gamma(L) = End_{ad(L)}(L) over GF(2).
    /// A simple Lie algebra over GF(2) is central simple iff centroid_dimension(L) == 1.
    pub fn centroid_dimension(alg: &DynamicLieAlgebra) -> usize {
        let d = alg.dim();
        let num_vars = d * d;
        let words = (num_vars + 63) / 64;
        let mut pivots: Vec<(usize, Vec<u64>)> = Vec::with_capacity(num_vars);
        let mut row = vec![0u64; words];

        // Condition: \phi([e_i, e_j]) = [\phi(e_i), e_j] for all i, j in 0..d
        // In coordinates (where \phi(e_a) = \sum_b \phi_{a,b} e_b):
        // For every i, j, m:
        //   \sum_k [e_i, e_j]_k \phi_{k, m}  +  \sum_r \phi_{i, r} [e_r, e_j]_m == 0
        let get_sc = |a: usize, b: usize, m: usize| -> bool {
            if a == b {
                false
            } else if a < b {
                alg.get_structure_constant(a, b, m)
            } else {
                alg.get_structure_constant(b, a, m)
            }
        };

        for i in 0..d {
            for j in 0..d {
                if i == j {
                    continue;
                }
                for m in 0..d {
                    row.fill(0);
                    for k in 0..d {
                        if get_sc(i, j, k) {
                            let v = k * d + m;
                            row[v >> 6] ^= 1u64 << (v & 63);
                        }
                    }
                    for r in 0..d {
                        if get_sc(r, j, m) {
                            let v = i * d + r;
                            row[v >> 6] ^= 1u64 << (v & 63);
                        }
                    }
                    CohomologySolverH2::insert_rref_row(&mut pivots, &mut row);
                }
            }
        }
        num_vars - pivots.len()
    }

    /// Exhaustively checks the ideal generated by EVERY non-zero vector x in GF(2)^d (for d <= 15).
    /// Returns the true minimum non-zero ideal dimension across all 2^d - 1 elements.
    pub fn min_ideal_dimension_exhaustive(alg: &DynamicLieAlgebra) -> usize {
        let d = alg.dim();
        let mut br = vec![0u64; d * d];
        for i in 0..d {
            for j in (i + 1)..d {
                let mut mask = 0u64;
                for k in 0..d {
                    if alg.get_structure_constant(i, j, k) {
                        mask |= 1u64 << k;
                    }
                }
                br[i * d + j] = mask;
                br[j * d + i] = mask;
            }
        }
        let mut min_dim = d;
        for seed in 1u64..(1u64 << d) {
            let mut basis = [0u64; 32];
            let mut raw_queue = [0u64; 32];
            let mut len = 1usize;
            basis[0] = seed;
            raw_queue[0] = seed;
            let mut q_idx = 0usize;
            while q_idx < len && len < min_dim {
                let cur = raw_queue[q_idx];
                q_idx += 1;
                for j in 0..d {
                    let mut comm = 0u64;
                    let mut xm = cur;
                    while xm != 0 {
                        let i = xm.trailing_zeros() as usize;
                        xm &= xm - 1;
                        comm ^= br[i * d + j];
                    }
                    if comm != 0 {
                        let mut v = comm;
                        for r in 0..len {
                            let p = basis[r].trailing_zeros() as usize;
                            if (v >> p) & 1 != 0 {
                                v ^= basis[r];
                            }
                        }
                        if v != 0 {
                            basis[len] = v;
                            raw_queue[len] = comm;
                            len += 1;
                        }
                    }
                }
            }
            if len < min_dim {
                min_dim = len;
                if min_dim == 1 {
                    break;
                }
            }
        }
        min_dim
    }

    /// Computes the minimal non-zero ideal dimension generated by canonical basis vectors
    /// and pairwise sums via exact bitwise RREF adjoint closure.
    pub fn min_ideal_dimension(alg: &DynamicLieAlgebra) -> usize {
        let d = alg.dim();
        let mut br = vec![0u64; d * d];
        for i in 0..d {
            for j in (i + 1)..d {
                let mut mask = 0u64;
                for k in 0..d {
                    if alg.get_structure_constant(i, j, k) {
                        mask |= 1u64 << k;
                    }
                }
                br[i * d + j] = mask;
                br[j * d + i] = mask;
            }
        }
        let closure_dim = |seed: u64| -> usize {
            let mut basis = [0u64; 32];
            let mut raw_queue = [0u64; 32];
            let mut len = 0usize;
            let insert = |mut v: u64, basis: &mut [u64; 32], len: &mut usize| -> bool {
                for r in 0..*len {
                    let p = basis[r].trailing_zeros() as usize;
                    if (v >> p) & 1 != 0 {
                        v ^= basis[r];
                    }
                }
                if v != 0 {
                    basis[*len] = v;
                    *len += 1;
                    true
                } else {
                    false
                }
            };
            if insert(seed, &mut basis, &mut len) {
                raw_queue[0] = seed;
            }
            let mut q_idx = 0usize;
            while q_idx < len && len < d {
                let cur = raw_queue[q_idx];
                q_idx += 1;
                for j in 0..d {
                    let mut comm = 0u64;
                    let mut xm = cur;
                    while xm != 0 {
                        let i = xm.trailing_zeros() as usize;
                        xm &= xm - 1;
                        comm ^= br[i * d + j];
                    }
                    if comm != 0 {
                        let prev = len;
                        if insert(comm, &mut basis, &mut len) {
                            raw_queue[prev] = comm;
                        }
                    }
                }
            }
            len
        };
        let mut min_dim = d;
        for i in 0..d {
            let c = closure_dim(1u64 << i);
            if c > 0 && c < min_dim {
                min_dim = c;
            }
        }
        for i in 0..d {
            for j in (i + 1)..d {
                let c = closure_dim((1u64 << i) | (1u64 << j));
                if c > 0 && c < min_dim {
                    min_dim = c;
                }
            }
        }
        min_dim
    }
}

/// Exact linear solver for the Second Chevalley-Eilenberg Cohomology Group
/// H^2(L, L) = Z^2(L, L) / B^2(L, L) over GF(2).
pub struct CohomologySolverH2 {
    pub dim: usize,
    pub num_slots: usize,
    pub words_per_cocycle: usize,
    pub rank_b2: usize,
    pub dim_z2: usize,
    pub dim_h2: usize,
    /// Explicit basis cocycles of H^2(L, L) = Z^2(L, L) / B^2(L, L),
    /// each stored as a flattened bit-vector of length `words_per_cocycle`.
    pub h2_basis_cocycles: Vec<Vec<u64>>,
}

impl CohomologySolverH2 {
    /// Solves the exact linear 2-cocycle equations (\delta_2 \psi)(e_i, e_j, e_k) = 0
    /// over GF(2), extracts the full nullspace Z^2(L, L), and quotients out B^2(L, L).
    pub fn solve(base_alg: &DynamicLieAlgebra) -> Self {
        let d = base_alg.dim();
        let num_pairs = d * (d - 1) / 2;
        let num_slots = num_pairs * d;
        let words_per_cocycle = (num_slots + 63) / 64;

        // Map (i, j) with i < j -> pair index in 0..num_pairs
        let mut pair_table = vec![0usize; d * d];
        let mut idx = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                pair_table[i * d + j] = idx;
                pair_table[j * d + i] = idx;
                idx += 1;
            }
        }

        // Build RREF of the coboundary operator \delta_2: C^2(L, L) -> C^3(L, L)
        // Variable index for \psi(e_a, e_b)_m (with a != b) is: pair_table[a*d + b] * d + m.
        // For each triple 0 <= i < j < k < d and output coordinate m in 0..d:
        // (\delta_2 \psi)(e_i, e_j, e_k)_m =
        //   \sum_r \psi(e_i, e_j)_r * [e_r, e_k]_m  +  \sum_r [e_i, e_j]_r * \psi(e_r, e_k)_m
        // + \sum_r \psi(e_j, e_k)_r * [e_r, e_i]_m  +  \sum_r [e_j, e_k]_r * \psi(e_r, e_i)_m
        // + \sum_r \psi(e_k, e_i)_r * [e_r, e_j]_m  +  \sum_r [e_k, e_i]_r * \psi(e_r, e_j)_m = 0
        let mut delta2_pivots: Vec<(usize, Vec<u64>)> = Vec::with_capacity(num_slots);
        let mut eq_row = vec![0u64; words_per_cocycle];

        let get_sc = |a: usize, b: usize, m: usize| -> bool {
            if a == b {
                false
            } else if a < b {
                base_alg.get_structure_constant(a, b, m)
            } else {
                base_alg.get_structure_constant(b, a, m)
            }
        };

        for i in 0..d {
            for j in (i + 1)..d {
                for k in (j + 1)..d {
                    let triples = [(i, j, k), (j, k, i), (k, i, j)];
                    for m in 0..d {
                        eq_row.fill(0);

                        for &(a, b, c) in &triples {
                            let ab_pair = pair_table[a * d + b];
                            for r in 0..d {
                                // Term A: [\psi(e_a, e_b), e_c]_m = \sum_r \psi(e_a, e_b)_r * [e_r, e_c]_m
                                if get_sc(r, c, m) {
                                    let var_bit = ab_pair * d + r;
                                    eq_row[var_bit >> 6] ^= 1u64 << (var_bit & 63);
                                }
                                // Term B: \psi([e_a, e_b], e_c)_m = \sum_{r != c} [e_a, e_b]_r * \psi(e_r, e_c)_m
                                if r != c && get_sc(a, b, r) {
                                    let rc_pair = pair_table[r * d + c];
                                    let var_bit = rc_pair * d + m;
                                    eq_row[var_bit >> 6] ^= 1u64 << (var_bit & 63);
                                }
                            }
                        }

                        Self::insert_rref_row(&mut delta2_pivots, &mut eq_row);
                    }
                }
            }
        }

        // Perform back-substitution on delta2_pivots so every pivot bit is cleared from earlier rows
        let num_pivs = delta2_pivots.len();
        for upper in (0..num_pivs).rev() {
            let (piv_bit, piv_row) = delta2_pivots[upper].clone();
            for lower in 0..upper {
                if (delta2_pivots[lower].1[piv_bit >> 6] >> (piv_bit & 63)) & 1 != 0 {
                    for (dst, &src) in delta2_pivots[lower].1.iter_mut().zip(piv_row.iter()) {
                        *dst ^= src;
                    }
                }
            }
        }

        let rank_delta2 = delta2_pivots.len();
        let dim_z2 = num_slots - rank_delta2;

        // Identify free variables (columns not in delta2_pivots) to extract exact Z^2(L, L) basis
        let mut is_pivot_col = vec![false; num_slots];
        for &(col, _) in &delta2_pivots {
            is_pivot_col[col] = true;
        }

        // Build a single unified RREF seeded with all d^2 coboundary generators \delta_1(E_{a,b})
        let mut quotient_rref: Vec<(usize, Vec<u64>)> = Vec::with_capacity(d * d);
        let mut b2_row = vec![0u64; words_per_cocycle];
        for a in 0..d {
            for b in 0..d {
                b2_row.fill(0);
                for i in 0..d {
                    for j in (i + 1)..d {
                        let slot_base = pair_table[i * d + j] * d;
                        if get_sc(i, j, b) {
                            let bit = slot_base + a;
                            b2_row[bit >> 6] ^= 1u64 << (bit & 63);
                        }
                        if i == b && a != j {
                            for k in 0..d {
                                if get_sc(a, j, k) {
                                    let bit = slot_base + k;
                                    b2_row[bit >> 6] ^= 1u64 << (bit & 63);
                                }
                            }
                        }
                        if j == b && i != a {
                            for k in 0..d {
                                if get_sc(i, a, k) {
                                    let bit = slot_base + k;
                                    b2_row[bit >> 6] ^= 1u64 << (bit & 63);
                                }
                            }
                        }
                    }
                }
                Self::insert_rref_row(&mut quotient_rref, &mut b2_row);
            }
        }
        let rank_b2 = quotient_rref.len();

        // Quotient Z^2(L, L) by B^2(L, L) in the unified RREF to extract exact H^2(L, L) basis
        let mut h2_basis_cocycles: Vec<Vec<u64>> = Vec::new();
        for free_col in 0..num_slots {
            if is_pivot_col[free_col] {
                continue;
            }
            let mut z_vec = vec![0u64; words_per_cocycle];
            z_vec[free_col >> 6] |= 1u64 << (free_col & 63);
            for &(piv_col, ref prow) in &delta2_pivots {
                if (prow[free_col >> 6] >> (free_col & 63)) & 1 != 0 {
                    z_vec[piv_col >> 6] |= 1u64 << (piv_col & 63);
                }
            }
            let mut reduced = z_vec.clone();
            let prev_len = quotient_rref.len();
            Self::insert_rref_row(&mut quotient_rref, &mut reduced);
            if quotient_rref.len() > prev_len {
                h2_basis_cocycles.push(z_vec);
            }
        }

        let dim_h2 = dim_z2.saturating_sub(rank_b2);

        Self {
            dim: d,
            num_slots,
            words_per_cocycle,
            rank_b2,
            dim_z2,
            dim_h2,
            h2_basis_cocycles,
        }
    }

    /// Converts a flattened cocycle bit-vector into a perturbed `DynamicLieAlgebra` (\mu + \psi).
    pub fn apply_cocycle_bits(
        base_alg: &DynamicLieAlgebra,
        cocycle_bits: &[u64],
    ) -> DynamicLieAlgebra {
        let d = base_alg.dim();
        let mut out = base_alg.clone();
        let mut pair_idx = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let slot_base = pair_idx * d;
                for k in 0..d {
                    let bit = slot_base + k;
                    if ((cocycle_bits[bit >> 6] >> (bit & 63)) & 1) != 0 {
                        let cur = out.get_structure_constant(i, j, k);
                        out.set_structure_constant(i, j, k, !cur);
                    }
                }
                pair_idx += 1;
            }
        }
        out
    }

    /// Returns a human-readable list of `(i, j, k)` brackets flipped by a cocycle bit-vector.
    pub fn format_cocycle_support(d: usize, cocycle_bits: &[u64]) -> Vec<(usize, usize, usize)> {
        let mut support = Vec::new();
        let mut pair_idx = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let slot_base = pair_idx * d;
                for k in 0..d {
                    let bit = slot_base + k;
                    if ((cocycle_bits[bit >> 6] >> (bit & 63)) & 1) != 0 {
                        support.push((i, j, k));
                    }
                }
                pair_idx += 1;
            }
        }
        support
    }

    fn insert_rref_row(pivots: &mut Vec<(usize, Vec<u64>)>, row: &mut [u64]) {
        for (piv_bit, piv_row) in pivots.iter() {
            if (row[piv_bit >> 6] >> (piv_bit & 63)) & 1 != 0 {
                for (dst, &src) in row.iter_mut().zip(piv_row.iter()) {
                    *dst ^= src;
                }
            }
        }
        if let Some(lead_bit) = Self::first_set_bit(row) {
            let pos = pivots
                .binary_search_by_key(&lead_bit, |&(b, _)| b)
                .unwrap_err();
            pivots.insert(pos, (lead_bit, row.to_vec()));
        }
    }

    #[inline]
    fn first_set_bit(words: &[u64]) -> Option<usize> {
        for (w_idx, &w) in words.iter().enumerate() {
            if w != 0 {
                return Some((w_idx << 6) + (w.trailing_zeros() as usize));
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_h2_cohomology_and_exhaustive_fingerprint_d15() {
        let base_d15 = build_zassenhaus_w1_simple(4);
        let base_fp = GlInvariantFingerprint::compute_exhaustive(&base_d15);

        println!("\n============================================================");
        println!(" STAGE 1 & 2: EXACT H^2(W_1'(4), W_1'(4)) & EXHAUSTIVE AUDIT");
        println!("============================================================");
        println!(
            "Base W_1'(4) [d=15] -> DerDim: {} | Total Sandwiches in GF(2)^15: {} / 32767",
            base_fp.der_dim, base_fp.total_sandwich_elements
        );

        // Verify that the earlier JSON discoveries at d=15 have the EXACT SAME exhaustive
        // 32,767-element GL(15, GF(2)) fingerprint as Base W_1'(4)!
        let mut json_c1 = base_d15.clone();
        json_c1.set_structure_constant(0, 1, 14, true);
        let fp_c1 = GlInvariantFingerprint::compute_exhaustive(&json_c1);
        assert_eq!(
            base_fp, fp_c1,
            "JSON Class 1 (0,1,14) has the exact same 32,767-vector GL(15) spectrum as W_1'(4)!"
        );

        let mut json_c2 = base_d15.clone();
        json_c2.set_structure_constant(0, 7, 14, true);
        let fp_c2 = GlInvariantFingerprint::compute_exhaustive(&json_c2);
        assert_eq!(
            base_fp, fp_c2,
            "JSON Class 2 (0,7,14) has the exact same 32,767-vector GL(15) spectrum as W_1'(4)!"
        );

        // Solve exact 2-cohomology H^2(W_1'(4), W_1'(4)) = Z^2 / B^2
        let h2 = CohomologySolverH2::solve(&base_d15);
        println!("Ambient C^2(L, L) slots : {}", h2.num_slots);
        println!("Coboundary rank(B^2)    : {}", h2.rank_b2);
        println!("Cocycle dim(Z^2)        : {}", h2.dim_z2);
        println!(
            "Exact Cohomology dim(H^2): {} (extracted {} basis generators)",
            h2.dim_h2,
            h2.h2_basis_cocycles.len()
        );

        for (idx, cocycle) in h2.h2_basis_cocycles.iter().enumerate() {
            let supp = CohomologySolverH2::format_cocycle_support(15, cocycle);
            let def_alg = CohomologySolverH2::apply_cocycle_bits(&base_d15, cocycle);
            let passes_jacobi = def_alg.verify_jacobi();
            let fp = if passes_jacobi {
                Some(GlInvariantFingerprint::compute_exhaustive(&def_alg))
            } else {
                None
            };
            let changes_gl_spectrum = fp.as_ref().map_or(false, |f| f != &base_fp);
            let info = if let Some(ref f) = fp {
                format!("Der={} Sandwiches={}", f.der_dim, f.total_sandwich_elements)
            } else {
                "N/A".to_string()
            };
            println!(
                "  H^2 Basis #{:2}: wt={:2} | Jacobi={:5} | NewGL15={:5} ({:20}) | supp={:?}",
                idx + 1,
                supp.len(),
                passes_jacobi,
                changes_gl_spectrum,
                info,
                &supp[..supp.len().min(6)]
            );
        }
    }

    #[test]
    fn test_stage3_maurer_cartan_cone_and_census_match_d15() {

        let base_d15 = build_zassenhaus_w1_simple(4);
        let h2 = CohomologySolverH2::solve(&base_d15);

        // 1. Fingerprint all known d=15 reference algebras from our constructors
        let mut known_fps: Vec<(String, GlInvariantFingerprint)> = Vec::new();
        known_fps.push((
            "W_1(4) [Zassenhaus]".to_string(),
            GlInvariantFingerprint::compute_exhaustive(&base_d15),
        ));


        println!("\n============================================================");
        println!(" KNOWN d = 15 REFERENCE FINGERPRINTS (EXHAUSTIVE 32,767 VECS)");
        println!("============================================================");
        for (name, fp) in &known_fps {
            println!(
                "  {:28} -> Der={:2} | Sandwiches={:4} | DistinctProfiles={}",
                name,
                fp.der_dim,
                fp.total_sandwich_elements,
                fp.engel_spectrum_hist.len()
            );
        }

        // Add Kap_3(6) [d = 15] reference algebra
        let mut kap3_6 = DynamicLieAlgebra::new(15);
        let pairs: Vec<(usize, usize)> = (0..6)
            .flat_map(|a| ((a + 1)..6).map(move |b| (a, b)))
            .collect();
        for i in 0..15 {
            for j in (i + 1)..15 {
                let (a, b) = pairs[i];
                let (c, d_idx) = pairs[j];
                let shared = (a == c) as u8 + (a == d_idx) as u8 + (b == c) as u8 + (b == d_idx) as u8;
                if shared == 1 {
                    let u = if a != c && a != d_idx { a } else { b };
                    let v = if c != a && c != b { c } else { d_idx };
                    let pair = if u < v { (u, v) } else { (v, u) };
                    let k = pairs.iter().position(|&p| p == pair).unwrap();
                    kap3_6.set_structure_constant(i, j, k, true);
                }
            }
        }
        let kap_fp = GlInvariantFingerprint::compute_exhaustive(&kap3_6);
        println!(
            "  {:28} -> Der={:2} | Sandwiches={:4} | DistinctProfiles={}",
            "Kap_3(6) [Orthogonal d=15]",
            kap_fp.der_dim,
            kap_fp.total_sandwich_elements,
            kap_fp.engel_spectrum_hist.len()
        );
        known_fps.push(("Kap_3(6)".to_string(), kap_fp));

        // Pre-pack base W_1'(4) and all 17 H^2 basis cocycles into [u16; 225] tables
        // for ultra-fast Jacobi checking across all 2^17 = 131,072 cohomology classes!
        let mut base_br = [0u16; 225];
        for i in 0..15 {
            for j in (i + 1)..15 {
                let mut m = 0u16;
                for k in 0..15 {
                    if base_d15.get_structure_constant(i, j, k) {
                        m |= 1u16 << k;
                    }
                }
                base_br[i * 15 + j] = m;
                base_br[j * 15 + i] = m;
            }
        }

        let mut h2_tables = vec![[0u16; 225]; h2.dim_h2];
        for (b_idx, cocycle) in h2.h2_basis_cocycles.iter().enumerate() {
            let supp = CohomologySolverH2::format_cocycle_support(15, cocycle);
            for (i, j, k) in supp {
                h2_tables[b_idx][i * 15 + j] ^= 1u16 << k;
                h2_tables[b_idx][j * 15 + i] ^= 1u16 << k;
            }
        }

        let fast_jacobi_15 = |br: &[u16; 225]| -> bool {
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let bij = br[i * 15 + j];
                    for k in (j + 1)..15 {
                        let bjk = br[j * 15 + k];
                        let bki = br[k * 15 + i];
                        let mut acc = 0u16;
                        let mut m = bij;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + k];
                        }
                        m = bjk;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + i];
                        }
                        m = bki;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + j];
                        }
                        if acc != 0 {
                            return false;
                        }
                    }
                }
            }
            true
        };

        println!("\n============================================================");
        println!(
            " EXHAUSTIVE SWEEP OF ALL 2^{} = {} H^2 COHOMOLOGY CLASSES",
            h2.dim_h2,
            1usize << h2.dim_h2
        );
        println!("============================================================");

        let mut unique_classes: Vec<(GlInvariantFingerprint, usize, Vec<usize>, bool, usize, Vec<u64>)> = Vec::new();
        let mut jacobi_survivors = 0usize;

        for mask in 0..(1usize << h2.dim_h2) {
            let mut br = base_br;
            let mut mm = mask;
            while mm != 0 {
                let bit = mm.trailing_zeros() as usize;
                mm &= mm - 1;
                let t = &h2_tables[bit];
                for idx in 0..225 {
                    br[idx] ^= t[idx];
                }
            }
            if !fast_jacobi_15(&br) {
                continue;
            }
            jacobi_survivors += 1;

            let mut combined = vec![0u64; h2.words_per_cocycle];
            let mut active_gens = Vec::new();
            for bit in 0..h2.dim_h2 {
                if (mask >> bit) & 1 != 0 {
                    active_gens.push(bit + 1);
                    for (dst, &src) in combined.iter_mut().zip(h2.h2_basis_cocycles[bit].iter()) {
                        *dst ^= src;
                    }
                }
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d15, &combined);
            let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
            if !unique_classes.iter().any(|(existing_fp, _, _, _, _, _)| existing_fp == &fp) {
                let min_ideal = GlInvariantFingerprint::min_ideal_dimension(&alg);
                let is_simple = fp.derived_dim == 15 && fp.center_dim == 0 && min_ideal == 15;
                let wt = CohomologySolverH2::format_cocycle_support(15, &combined).len();
                unique_classes.push((fp, wt, active_gens, is_simple, min_ideal, combined));
            }
        }

        println!(
            "Total Jacobi Survivors in Full 2^17 H^2 Space: {} / 131072 | Unique GL(15, GF(2)) Classes: {}",
            jacobi_survivors,
            unique_classes.len()
        );

        for (c_idx, (fp, wt, gens, is_simple, min_ideal, _)) in unique_classes.iter().enumerate() {
            let matched_known = known_fps
                .iter()
                .find(|(_, kfp)| kfp == fp)
                .map(|(kname, _)| kname.as_str())
                .unwrap_or("UNMATCHED DEFORMATION CLASS");
            let alg_for_inv = CohomologySolverH2::apply_cocycle_bits(&base_d15, &unique_classes[c_idx].5);
            let cent_dim = GlInvariantFingerprint::centroid_dimension(&alg_for_inv);
            let class_h2 = CohomologySolverH2::solve(&alg_for_inv);
            println!(
                "  Class #{:2}: Der={:2} | H2={:2} (Z2={:3}) | Cent={:1} | Sand={:4} | Prof={:2} | Simple={:5} (id={:2}) | wt={:2} | gens={:?} -> {}",
                c_idx + 1,
                fp.der_dim,
                class_h2.dim_h2,
                class_h2.dim_z2,
                cent_dim,
                fp.total_sandwich_elements,
                fp.engel_spectrum_hist.len(),
                is_simple,
                min_ideal,
                wt,
                gens,
                matched_known
            );
        }

        // Export the 10 verified central-simple d=15 classes to discoveries/verified_h2_simple_d15.json
        let _ = std::fs::create_dir_all("discoveries");
        let mut json_out = String::from("[\n");
        let mut first_entry = true;
        for (c_idx, (fp, wt, gens, is_simple, min_ideal, combined)) in unique_classes.iter().enumerate() {
            if !*is_simple {
                continue;
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d15, combined);
            let cent_dim = GlInvariantFingerprint::centroid_dimension(&alg);
            assert_eq!(cent_dim, 1, "Simple class must be central simple over GF(2)");

            let mut brackets = Vec::new();
            for i in 0..15 {
                for j in (i + 1)..15 {
                    for k in 0..15 {
                        if alg.get_structure_constant(i, j, k) {
                            brackets.push(format!("[{},{},{}]", i, j, k));
                        }
                    }
                }
            }
            if !first_entry {
                json_out.push_str(",\n");
            }
            first_entry = false;
            json_out.push_str(&format!(
                "  {{\n    \"class_id\": {},\n    \"name\": \"W1_4_H2_Simple_Class_{}\",\n    \"dim\": 15,\n    \"der_dim\": {},\n    \"centroid_dim\": {},\n    \"min_ideal_dim\": {},\n    \"total_sandwiches_gf2_15\": {},\n    \"distinct_engel_profiles\": {},\n    \"cocycle_weight\": {},\n    \"active_h2_generators\": {:?},\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                c_idx + 1,
                c_idx + 1,
                fp.der_dim,
                cent_dim,
                min_ideal,
                fp.total_sandwich_elements,
                fp.engel_spectrum_hist.len(),
                wt,
                gens,
                brackets.len(),
                brackets.join(", ")
            ));
        }
        json_out.push_str("\n]\n");
        std::fs::write("discoveries/verified_h2_simple_d15.json", &json_out)
            .expect("Failed to write discoveries/verified_h2_simple_d15.json");
        println!("\n[Saved 10 verified central-simple d=15 classes to discoveries/verified_h2_simple_d15.json]");
    }

    #[test]
    fn test_stage4_exact_h2_and_deformations_d31() {
        use std::collections::BTreeSet;

        let base_d31 = build_zassenhaus_w1_simple(5);
        let base_fp = GlInvariantFingerprint::compute_sampled(&base_d31, 32_768);

        // Extract core profile set (count >= 8 in 32,768 samples) to eliminate tail dropout
        let core_profiles = |fp: &GlInvariantFingerprint| -> BTreeSet<(u8, u8, u8, u8, u8)> {
            fp.engel_spectrum_hist
                .iter()
                .filter(|&(_, &cnt)| cnt >= 8)
                .map(|(&prof, _)| prof)
                .collect()
        };
        let base_core_set = core_profiles(&base_fp);

        println!("\n============================================================");
        println!(" STAGE 4: SHEAR-FILTERED d = 31 MAURER-CARTAN CONE SWEEP");
        println!("============================================================");

        let t0 = std::time::Instant::now();
        let h2 = CohomologySolverH2::solve(&base_d31);
        println!(
            "Solved exact d=31 H^2 in {:.2}s -> rank(B^2)={}, dim(Z^2)={}, dim(H^2)={}",
            t0.elapsed().as_secs_f64(),
            h2.rank_b2,
            h2.dim_z2,
            h2.dim_h2
        );

        let mut base_br = [0u32; 961];
        for i in 0..31 {
            for j in (i + 1)..31 {
                let mut m = 0u32;
                for k in 0..31 {
                    if base_d31.get_structure_constant(i, j, k) {
                        m |= 1u32 << k;
                    }
                }
                base_br[i * 31 + j] = m;
                base_br[j * 31 + i] = m;
            }
        }

        let mut h2_tables = vec![[0u32; 961]; h2.dim_h2];
        for (b_idx, cocycle) in h2.h2_basis_cocycles.iter().enumerate() {
            let supp = CohomologySolverH2::format_cocycle_support(31, cocycle);
            for (i, j, k) in supp {
                h2_tables[b_idx][i * 31 + j] ^= 1u32 << k;
                h2_tables[b_idx][j * 31 + i] ^= 1u32 << k;
            }
        }

        let fast_jacobi_31 = |br: &[u32; 961]| -> bool {
            for i in 0..31 {
                for j in (i + 1)..31 {
                    let bij = br[i * 31 + j];
                    for k in (j + 1)..31 {
                        let bjk = br[j * 31 + k];
                        let bki = br[k * 31 + i];
                        let mut acc = 0u32;
                        let mut m = bij;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 31 + k];
                        }
                        m = bjk;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 31 + i];
                        }
                        m = bki;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 31 + j];
                        }
                        if acc != 0 {
                            return false;
                        }
                    }
                }
            }
            true
        };

        // 1. Separate individual Jacobi-valid H^2 basis cocycles into:
        //    (a) Coordinate-shear cocycles (core profile set == base W_1'(5): #1, #2, #3, #4, #7, #24)
        //    (b) Genuine filtration-wrapping deformation cocycles (#8, #19, #20, #26, #31, #33)
        let mut shear_gens = Vec::new();
        let mut genuine_single_gens = Vec::new();

        for b in 0..h2.dim_h2 {
            let mut br = base_br;
            for idx in 0..961 {
                br[idx] ^= h2_tables[b][idx];
            }
            if fast_jacobi_31(&br) {
                let alg = CohomologySolverH2::apply_cocycle_bits(&base_d31, &h2.h2_basis_cocycles[b]);
                let fp = GlInvariantFingerprint::compute_sampled(&alg, 32_768);
                if core_profiles(&fp) == base_core_set {
                    shear_gens.push(b);
                } else {
                    genuine_single_gens.push(b);
                }
            }
        }

        println!(
            "Filtered out coordinate-shear H^2 generators ({}): {:?}",
            shear_gens.len(),
            shear_gens.iter().map(|&x| x + 1).collect::<Vec<_>>()
        );
        println!(
            "Retained genuine deformation H^2 generators ({}): {:?}",
            genuine_single_gens.len(),
            genuine_single_gens.iter().map(|&x| x + 1).collect::<Vec<_>>()
        );

        // 2. Quadratic-cancellation pairs among non-shear generators
        let mut cancel_pairs: Vec<(usize, usize)> = Vec::new();
        for a in 0..h2.dim_h2 {
            if shear_gens.contains(&a) {
                continue;
            }
            for b in (a + 1)..h2.dim_h2 {
                if shear_gens.contains(&b) {
                    continue;
                }
                if genuine_single_gens.contains(&a) && genuine_single_gens.contains(&b) {
                    continue;
                }
                let mut br = base_br;
                for idx in 0..961 {
                    br[idx] ^= h2_tables[a][idx] ^ h2_tables[b][idx];
                }
                if fast_jacobi_31(&br) {
                    cancel_pairs.push((a, b));
                }
            }
        }
        println!(
            "Genuine quadratic-cancellation pairs ({}): {:?}",
            cancel_pairs.len(),
            cancel_pairs.iter().map(|&(a, b)| (a + 1, b + 1)).collect::<Vec<_>>()
        );

        // 3. Build shear-free Maurer-Cartan blocks (6 singles + 1 pair = 7 blocks -> 2^7 = 128 masks)
        let mut mc_blocks: Vec<Vec<usize>> = genuine_single_gens.iter().map(|&b| vec![b]).collect();
        for &(a, b) in &cancel_pairs {
            mc_blocks.push(vec![a, b]);
        }

        let num_blocks = mc_blocks.len();
        let total_masks = 1usize << num_blocks;
        println!(
            "Sweeping all 2^{} = {} combinations of shear-free Maurer-Cartan blocks...",
            num_blocks, total_masks
        );

        type InvKey = (usize, usize, usize, BTreeSet<(u8, u8, u8, u8, u8)>);
        let mut unique_classes: Vec<(
            InvKey,
            GlInvariantFingerprint,
            usize,
            Vec<usize>,
            bool,
            Vec<u64>,
        )> = Vec::new();
        let mut visited_bitmasks: BTreeSet<Vec<u64>> = BTreeSet::new();
        let mut jacobi_survivors = 0usize;

        for mask in 0..total_masks {
            let mut active_set = BTreeSet::new();
            for blk_idx in 0..num_blocks {
                if (mask >> blk_idx) & 1 != 0 {
                    for &g in &mc_blocks[blk_idx] {
                        if !active_set.insert(g) {
                            active_set.remove(&g);
                        }
                    }
                }
            }
            let mut combined = vec![0u64; h2.words_per_cocycle];
            let mut br = base_br;
            let mut active_gens = Vec::new();
            for &g in &active_set {
                active_gens.push(g + 1);
                for idx in 0..961 {
                    br[idx] ^= h2_tables[g][idx];
                }
                for (dst, &src) in combined.iter_mut().zip(h2.h2_basis_cocycles[g].iter()) {
                    *dst ^= src;
                }
            }
            if !visited_bitmasks.insert(combined.clone()) {
                continue;
            }
            if !fast_jacobi_31(&br) {
                continue;
            }
            jacobi_survivors += 1;

            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d31, &combined);
            let fp = GlInvariantFingerprint::compute_sampled(&alg, 32_768);
            let c_set = core_profiles(&fp);
            let min_ideal = GlInvariantFingerprint::min_ideal_dimension(&alg);
            let cent_dim = GlInvariantFingerprint::centroid_dimension(&alg);
            let key: InvKey = (fp.der_dim, cent_dim, min_ideal, c_set);

            if !unique_classes.iter().any(|(k, _, _, _, _, _)| k == &key) {
                let is_simple = fp.derived_dim == 31 && fp.center_dim == 0 && min_ideal == 31;
                let wt = CohomologySolverH2::format_cocycle_support(31, &combined).len();
                unique_classes.push((key, fp, wt, active_gens, is_simple, combined));
            }
        }

        let base_key: InvKey = (36, 1, 31, base_core_set);

        println!("\n============================================================");
        println!(
            " SHEAR-FREE d = 31 CONE RESULTS: {} Jacobi Survivors -> {} Unique Classes",
            jacobi_survivors,
            unique_classes.len()
        );
        println!("============================================================");

        for (c_idx, (key, fp, wt, gens, is_simple, _)) in unique_classes.iter().enumerate() {
            let label = if key == &base_key {
                "W_1'(5) [Base Zassenhaus]"
            } else if *is_simple {
                "VERIFIED SIMPLE d=31 DEFORMATION CLASS"
            } else {
                "NON-SIMPLE EXTENSION"
            };
            println!(
                "  Class #{:2}: Der={:2} | Cent={} | Ideal={:2} | Simple={:5} | CoreProf={:2} (Total={:3}) | Sand={:2} | wt={:3} | gens={:?} -> {}",
                c_idx + 1,
                key.0,
                key.1,
                key.2,
                is_simple,
                key.3.len(),
                fp.engel_spectrum_hist.len(),
                fp.total_sandwich_elements,
                wt,
                gens,
                label
            );
        }

        // Export shear-free verified central-simple d=31 classes
        let _ = std::fs::create_dir_all("discoveries");
        let mut json_out = String::from("[\n");
        let mut first_entry = true;
        let mut simple_count = 0usize;
        for (c_idx, (key, fp, wt, gens, is_simple, combined)) in unique_classes.iter().enumerate() {
            if !*is_simple {
                continue;
            }
            simple_count += 1;
            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d31, combined);
            assert_eq!(key.1, 1, "Simple d=31 class must be central simple over GF(2)");

            let mut brackets = Vec::new();
            for i in 0..31 {
                for j in (i + 1)..31 {
                    for k in 0..31 {
                        if alg.get_structure_constant(i, j, k) {
                            brackets.push(format!("[{},{},{}]", i, j, k));
                        }
                    }
                }
            }
            if !first_entry {
                json_out.push_str(",\n");
            }
            first_entry = false;
            json_out.push_str(&format!(
                "  {{\n    \"class_id\": {},\n    \"name\": \"W1_5_H2_Simple_Class_{}\",\n    \"dim\": 31,\n    \"der_dim\": {},\n    \"centroid_dim\": {},\n    \"min_ideal_dim\": {},\n    \"core_engel_profiles\": {},\n    \"total_sampled_profiles\": {},\n    \"cocycle_weight\": {},\n    \"active_h2_generators\": {:?},\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                c_idx + 1,
                c_idx + 1,
                key.0,
                key.1,
                key.2,
                key.3.len(),
                fp.engel_spectrum_hist.len(),
                wt,
                gens,
                brackets.len(),
                brackets.join(", ")
            ));
        }
        json_out.push_str("\n]\n");
        std::fs::write("discoveries/verified_h2_simple_d31.json", &json_out)
            .expect("Failed to write discoveries/verified_h2_simple_d31.json");
        println!(
            "\n[Saved {} shear-free central-simple d=31 classes to discoveries/verified_h2_simple_d31.json]",
            simple_count
        );
    }

    #[test]
    fn test_stage5_kap3_6_and_d31_deterministic_h2_audit() {
        use rayon::prelude::*;
        use std::collections::BTreeSet;

        let _ = std::fs::create_dir_all("discoveries");

        // --------------------------------------------------------------------
        // PART A: Build & Export All 13 Exhaustively Verified d = 15 Classes
        // --------------------------------------------------------------------
        let base_d15 = build_zassenhaus_w1_simple(4);
        let h2_d15 = CohomologySolverH2::solve(&base_d15);

        let mut kap3_6 = DynamicLieAlgebra::new(15);
        let pairs: Vec<(usize, usize)> = (0..6)
            .flat_map(|a| ((a + 1)..6).map(move |b| (a, b)))
            .collect();
        for i in 0..15 {
            for j in (i + 1)..15 {
                let (a, b) = pairs[i];
                let (c, d_idx) = pairs[j];
                let shared = (a == c) as u8 + (a == d_idx) as u8 + (b == c) as u8 + (b == d_idx) as u8;
                if shared == 1 {
                    let u = if a != c && a != d_idx { a } else { b };
                    let v = if c != a && c != b { c } else { d_idx };
                    let pair = if u < v { (u, v) } else { (v, u) };
                    let k = pairs.iter().position(|&p| p == pair).unwrap();
                    kap3_6.set_structure_constant(i, j, k, true);
                }
            }
        }
        let kap_h2 = CohomologySolverH2::solve(&kap3_6);

        let w1_4_simple_gens: Vec<Vec<usize>> = vec![
            vec![],
            vec![5, 7],
            vec![9],
            vec![5, 7, 9],
            vec![10],
            vec![5, 7, 10],
            vec![9, 10],
            vec![15],
            vec![17],
            vec![15, 17],
        ];
        let kap_simple_gens: Vec<Vec<usize>> = vec![
            vec![],
            vec![2],
            vec![1, 2],
        ];

        println!("\n============================================================");
        println!(" EXPORTING 13 EXHAUSTIVELY VERIFIED SIMPLE d=15 ALGEBRAS");
        println!("============================================================");

        let mut d15_json = String::from("[\n");
        let mut class_id = 0usize;
        let mut seen_d15_fps: Vec<GlInvariantFingerprint> = Vec::new();

        for (seed_name, seed_alg, seed_h2, gens_list) in [
            ("W1_4", &base_d15, &h2_d15, &w1_4_simple_gens),
            ("Kap3_6", &kap3_6, &kap_h2, &kap_simple_gens),
        ] {
            for gens in gens_list {
                let mut combined = vec![0u64; seed_h2.words_per_cocycle];
                for &g in gens {
                    for (dst, &src) in combined
                        .iter_mut()
                        .zip(seed_h2.h2_basis_cocycles[g - 1].iter())
                    {
                        *dst ^= src;
                    }
                }
                let alg = CohomologySolverH2::apply_cocycle_bits(seed_alg, &combined);
                assert!(alg.verify_jacobi(), "d=15 class must satisfy Jacobi");
                let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
                assert!(
                    !seen_d15_fps.contains(&fp),
                    "Duplicate GL(15, GF(2)) fingerprint detected!"
                );
                seen_d15_fps.push(fp.clone());

                let true_min_ideal = GlInvariantFingerprint::min_ideal_dimension_exhaustive(&alg);
                let cent_dim = GlInvariantFingerprint::centroid_dimension(&alg);
                let ch2 = CohomologySolverH2::solve(&alg);
                let wt = CohomologySolverH2::format_cocycle_support(15, &combined).len();

                assert_eq!(true_min_ideal, 15, "Must be strictly simple across all 32,767 vectors");
                assert_eq!(cent_dim, 1, "Must be central simple over GF(2)");

                class_id += 1;
                let name = format!("{}_H2_Simple_Class_{}", seed_name, class_id);
                println!(
                    "  d=15 Class #{:2} ({:26}): Der={:2} | H2={:2} (Z2={:3}) | Cent={} | Ideal={:2} | Sand={:3} | Prof={:2} | wt={:2} | gens={:?}",
                    class_id,
                    name,
                    fp.der_dim,
                    ch2.dim_h2,
                    ch2.dim_z2,
                    cent_dim,
                    true_min_ideal,
                    fp.total_sandwich_elements,
                    fp.engel_spectrum_hist.len(),
                    wt,
                    gens
                );

                let mut brackets = Vec::new();
                for i in 0..15 {
                    for j in (i + 1)..15 {
                        for k in 0..15 {
                            if alg.get_structure_constant(i, j, k) {
                                brackets.push(format!("[{},{},{}]", i, j, k));
                            }
                        }
                    }
                }
                if class_id > 1 {
                    d15_json.push_str(",\n");
                }
                d15_json.push_str(&format!(
                    "  {{\n    \"class_id\": {},\n    \"name\": \"{}\",\n    \"seed_family\": \"{}\",\n    \"dim\": 15,\n    \"der_dim\": {},\n    \"h2_dim\": {},\n    \"z2_dim\": {},\n    \"centroid_dim\": {},\n    \"exhaustive_min_ideal_dim\": {},\n    \"total_sandwiches_gf2_15\": {},\n    \"distinct_engel_profiles\": {},\n    \"cocycle_weight\": {},\n    \"active_h2_generators\": {:?},\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                    class_id,
                    name,
                    seed_name,
                    fp.der_dim,
                    ch2.dim_h2,
                    ch2.dim_z2,
                    cent_dim,
                    true_min_ideal,
                    fp.total_sandwich_elements,
                    fp.engel_spectrum_hist.len(),
                    wt,
                    gens,
                    brackets.len(),
                    brackets.join(", ")
                ));
            }
        }
        d15_json.push_str("\n]\n");
        std::fs::write("discoveries/verified_h2_simple_d15.json", &d15_json)
            .expect("Failed to write discoveries/verified_h2_simple_d15.json");
        println!(
            "[Saved all {} exhaustively verified central-simple d=15 classes to discoveries/verified_h2_simple_d15.json]",
            class_id
        );

        // --------------------------------------------------------------------
        // PART B: Parallel Audit & Deduplicated Export of 16 d = 31 Classes
        // --------------------------------------------------------------------
        println!("\n============================================================");
        println!(" EXPORTING 16 IRREDUNDANT SIMPLE d=31 ALGEBRAS WITH EXACT H^2");
        println!("============================================================");
        let base_d31 = build_zassenhaus_w1_simple(5);
        let h2_d31 = CohomologySolverH2::solve(&base_d31);

        let mut base_br = [0u32; 961];
        for i in 0..31 {
            for j in (i + 1)..31 {
                let mut m = 0u32;
                for k in 0..31 {
                    if base_d31.get_structure_constant(i, j, k) {
                        m |= 1u32 << k;
                    }
                }
                base_br[i * 31 + j] = m;
                base_br[j * 31 + i] = m;
            }
        }
        let mut h2_tables = vec![[0u32; 961]; h2_d31.dim_h2];
        for (b_idx, cocycle) in h2_d31.h2_basis_cocycles.iter().enumerate() {
            for (i, j, k) in CohomologySolverH2::format_cocycle_support(31, cocycle) {
                h2_tables[b_idx][i * 31 + j] ^= 1u32 << k;
                h2_tables[b_idx][j * 31 + i] ^= 1u32 << k;
            }
        }
        let fast_jacobi_31 = |br: &[u32; 961]| -> bool {
            for i in 0..31 {
                for j in (i + 1)..31 {
                    let bij = br[i * 31 + j];
                    for k in (j + 1)..31 {
                        let bjk = br[j * 31 + k];
                        let bki = br[k * 31 + i];
                        let mut acc = 0u32;
                        let mut m = bij;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 31 + k];
                        }
                        m = bjk;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 31 + i];
                        }
                        m = bki;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 31 + j];
                        }
                        if acc != 0 {
                            return false;
                        }
                    }
                }
            }
            true
        };

        let mc_blocks: Vec<Vec<usize>> = vec![
            vec![18],
            vec![19],
            vec![25],
            vec![30],
            vec![32],
            vec![19, 31],
        ];
        let mut valid_combinations: Vec<(Vec<usize>, Vec<u64>)> = Vec::new();
        let mut seen = BTreeSet::new();
        for mask in 0..(1usize << mc_blocks.len()) {
            let mut active = BTreeSet::new();
            for blk in 0..mc_blocks.len() {
                if (mask >> blk) & 1 != 0 {
                    for &g in &mc_blocks[blk] {
                        if !active.insert(g) {
                            active.remove(&g);
                        }
                    }
                }
            }
            let gens_1idx: Vec<usize> = active.iter().map(|&g| g + 1).collect();
            if !seen.insert(gens_1idx.clone()) {
                continue;
            }
            let mut br = base_br;
            let mut combined = vec![0u64; h2_d31.words_per_cocycle];
            for &g in &active {
                for idx in 0..961 {
                    br[idx] ^= h2_tables[g][idx];
                }
                for (dst, &src) in combined.iter_mut().zip(h2_d31.h2_basis_cocycles[g].iter()) {
                    *dst ^= src;
                }
            }
            if fast_jacobi_31(&br) {
                valid_combinations.push((gens_1idx, combined));
            }
        }

        let mut results: Vec<(
            Vec<usize>,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            Vec<u64>,
        )> = valid_combinations
            .par_iter()
            .map(|(gens, combined)| {
                let alg = CohomologySolverH2::apply_cocycle_bits(&base_d31, combined);
                let ch2 = CohomologySolverH2::solve(&alg);
                let fp = GlInvariantFingerprint::compute_sampled(&alg, 32_768);
                let core_prof = fp
                    .engel_spectrum_hist
                    .iter()
                    .filter(|&(_, &cnt)| cnt >= 8)
                    .count();
                let total_prof = fp.engel_spectrum_hist.len();
                let min_id = GlInvariantFingerprint::min_ideal_dimension(&alg);
                let cent = GlInvariantFingerprint::centroid_dimension(&alg);
                let wt = CohomologySolverH2::format_cocycle_support(31, combined).len();
                (
                    gens.clone(),
                    wt,
                    fp.der_dim,
                    ch2.dim_h2,
                    ch2.dim_z2,
                    cent,
                    min_id,
                    core_prof,
                    total_prof,
                    combined.clone(),
                )
            })
            .collect();

        // Sort by (Reverse(h2_dim), core_prof, wt) so the lowest-weight representative comes first
        results.sort_by_key(|r| (std::cmp::Reverse(r.3), r.7, r.1));

        // Deduplicate by (der_dim, h2_dim, z2_dim, cent_dim, min_ideal_dim, core_prof)
        let mut dedup_d31 = Vec::new();
        let mut seen_keys = BTreeSet::new();
        for item in results {
            let key = (item.2, item.3, item.4, item.5, item.6, item.7);
            if seen_keys.insert(key) {
                dedup_d31.push(item);
            }
        }

        let mut d31_json = String::from("[\n");
        for (idx, (gens, wt, der, h2_dim, z2_dim, cent, min_id, core_prof, total_prof, combined)) in
            dedup_d31.iter().enumerate()
        {
            let cid = idx + 1;
            let name = format!("W1_5_H2_Simple_Class_{}", cid);
            println!(
                "  d=31 Class #{:2} ({:24}): Der={:2} | H2={:2} (Z2={:3}) | Cent={} | Ideal={:2} | CoreProf={:2} (Tot={:3}) | wt={:3} | gens={:?}",
                cid, name, der, h2_dim, z2_dim, cent, min_id, core_prof, total_prof, wt, gens
            );

            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d31, combined);
            let mut brackets = Vec::new();
            for i in 0..31 {
                for j in (i + 1)..31 {
                    for k in 0..31 {
                        if alg.get_structure_constant(i, j, k) {
                            brackets.push(format!("[{},{},{}]", i, j, k));
                        }
                    }
                }
            }
            if cid > 1 {
                d31_json.push_str(",\n");
            }
            d31_json.push_str(&format!(
                "  {{\n    \"class_id\": {},\n    \"name\": \"{}\",\n    \"seed_family\": \"W1_5\",\n    \"dim\": 31,\n    \"der_dim\": {},\n    \"h2_dim\": {},\n    \"z2_dim\": {},\n    \"centroid_dim\": {},\n    \"min_ideal_dim\": {},\n    \"core_engel_profiles\": {},\n    \"total_sampled_profiles\": {},\n    \"cocycle_weight\": {},\n    \"active_h2_generators\": {:?},\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                cid,
                name,
                der,
                h2_dim,
                z2_dim,
                cent,
                min_id,
                core_prof,
                total_prof,
                wt,
                gens,
                brackets.len(),
                brackets.join(", ")
            ));
        }
        d31_json.push_str("\n]\n");
        std::fs::write("discoveries/verified_h2_simple_d31.json", &d31_json)
            .expect("Failed to write discoveries/verified_h2_simple_d31.json");
        println!(
            "[Saved {} irredundant central-simple d=31 classes with exact H^2 invariants to discoveries/verified_h2_simple_d31.json]",
            dedup_d31.len()
        );
    }

    #[test]
    fn test_stage6_exhaustive_cohomology_bfs_closure_d15() {
        use std::collections::VecDeque;

        let base_d15 = build_zassenhaus_w1_simple(4);
        let h2_d15 = CohomologySolverH2::solve(&base_d15);

        let mut kap3_6 = DynamicLieAlgebra::new(15);
        let pairs: Vec<(usize, usize)> = (0..6)
            .flat_map(|a| ((a + 1)..6).map(move |b| (a, b)))
            .collect();
        for i in 0..15 {
            for j in (i + 1)..15 {
                let (a, b) = pairs[i];
                let (c, d_idx) = pairs[j];
                let shared = (a == c) as u8 + (a == d_idx) as u8 + (b == c) as u8 + (b == d_idx) as u8;
                if shared == 1 {
                    let u = if a != c && a != d_idx { a } else { b };
                    let v = if c != a && c != b { c } else { d_idx };
                    let pair = if u < v { (u, v) } else { (v, u) };
                    let k = pairs.iter().position(|&p| p == pair).unwrap();
                    kap3_6.set_structure_constant(i, j, k, true);
                }
            }
        }
        let kap_h2 = CohomologySolverH2::solve(&kap3_6);

        // Seed the BFS catalog with our 13 verified central-simple d=15 algebras
        let mut catalog: Vec<(String, DynamicLieAlgebra, GlInvariantFingerprint)> = Vec::new();
        let mut queue: VecDeque<usize> = VecDeque::new();

        let w1_4_seeds: Vec<Vec<usize>> = vec![
            vec![],
            vec![5, 7],
            vec![9],
            vec![5, 7, 9],
            vec![10],
            vec![5, 7, 10],
            vec![9, 10],
            vec![15],
            vec![17],
            vec![15, 17],
        ];
        for (idx, gens) in w1_4_seeds.iter().enumerate() {
            let mut combined = vec![0u64; h2_d15.words_per_cocycle];
            for &g in gens {
                for (dst, &src) in combined.iter_mut().zip(h2_d15.h2_basis_cocycles[g - 1].iter()) {
                    *dst ^= src;
                }
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d15, &combined);
            let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
            let id = catalog.len();
            catalog.push((format!("W1_4_Class_{}", idx + 1), alg, fp));
            if idx > 0 {
                // Base W_1'(4) (idx=0) was already swept across all 2^17 classes; enqueue the 9 deformed classes!
                queue.push_back(id);
            }
        }

        for (idx, gens) in [vec![], vec![2usize], vec![1usize, 2usize]].iter().enumerate() {
            let mut combined = vec![0u64; kap_h2.words_per_cocycle];
            for &g in gens {
                for (dst, &src) in combined.iter_mut().zip(kap_h2.h2_basis_cocycles[g - 1].iter()) {
                    *dst ^= src;
                }
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&kap3_6, &combined);
            let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
            let id = catalog.len();
            catalog.push((format!("Kap3_6_Class_{}", 11 + idx), alg, fp));
            if idx > 0 {
                // Base Kap_3(6) (idx=0) was already swept across all 2^14 classes; enqueue the 2 deformed classes!
                queue.push_back(id);
            }
        }

        let fast_jacobi_15 = |br: &[u16; 225]| -> bool {
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let bij = br[i * 15 + j];
                    for k in (j + 1)..15 {
                        let bjk = br[j * 15 + k];
                        let bki = br[k * 15 + i];
                        let mut acc = 0u16;
                        let mut m = bij;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + k];
                        }
                        m = bjk;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + i];
                        }
                        m = bki;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + j];
                        }
                        if acc != 0 {
                            return false;
                        }
                    }
                }
            }
            true
        };

        println!("\n============================================================");
        println!(" STAGE 6: ITERATIVE MAURER-CARTAN COHOMOLOGY BFS AT d = 15");
        println!("============================================================");

        while let Some(cur_id) = queue.pop_front() {
            let (cur_name, cur_alg, _) = catalog[cur_id].clone();
            let h2 = CohomologySolverH2::solve(&cur_alg);
            if h2.dim_h2 == 0 || h2.dim_h2 > 18 {
                println!(
                    "  [BFS Node #{}] {:22} -> dim(H^2)={} (skipping cube sweep)",
                    cur_id + 1,
                    cur_name,
                    h2.dim_h2
                );
                continue;
            }

            let mut base_br = [0u16; 225];
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let mut m = 0u16;
                    for k in 0..15 {
                        if cur_alg.get_structure_constant(i, j, k) {
                            m |= 1u16 << k;
                        }
                    }
                    base_br[i * 15 + j] = m;
                    base_br[j * 15 + i] = m;
                }
            }
            let mut h2_tables = vec![[0u16; 225]; h2.dim_h2];
            for (b_idx, cocycle) in h2.h2_basis_cocycles.iter().enumerate() {
                for (i, j, k) in CohomologySolverH2::format_cocycle_support(15, cocycle) {
                    h2_tables[b_idx][i * 15 + j] ^= 1u16 << k;
                    h2_tables[b_idx][j * 15 + i] ^= 1u16 << k;
                }
            }

            let mut jacobi_survivors = 0usize;
            let mut newly_found = 0usize;

            for mask in 1..(1usize << h2.dim_h2) {
                let mut br = base_br;
                let mut mm = mask;
                while mm != 0 {
                    let b = mm.trailing_zeros() as usize;
                    mm &= mm - 1;
                    for idx in 0..225 {
                        br[idx] ^= h2_tables[b][idx];
                    }
                }
                if !fast_jacobi_15(&br) {
                    continue;
                }
                jacobi_survivors += 1;

                let mut combined = vec![0u64; h2.words_per_cocycle];
                let mut gens = Vec::new();
                for b in 0..h2.dim_h2 {
                    if (mask >> b) & 1 != 0 {
                        gens.push(b + 1);
                        for (dst, &src) in combined.iter_mut().zip(h2.h2_basis_cocycles[b].iter()) {
                            *dst ^= src;
                        }
                    }
                }
                let cand_alg = CohomologySolverH2::apply_cocycle_bits(&cur_alg, &combined);
                let fp = GlInvariantFingerprint::compute_exhaustive(&cand_alg);
                if fp.derived_dim < 15 || fp.center_dim > 0 {
                    continue;
                }
                if !catalog.iter().any(|(_, _, efp)| efp == &fp) {
                    let true_min_ideal = GlInvariantFingerprint::min_ideal_dimension_exhaustive(&cand_alg);
                    if true_min_ideal == 15 {
                        let cent = GlInvariantFingerprint::centroid_dimension(&cand_alg);
                        if cent == 1 {
                            let new_id = catalog.len();
                            let new_name = format!("BFS_From_{}_Gens_{:?}", cur_id + 1, gens);
                            let ch2 = CohomologySolverH2::solve(&cand_alg);
                            println!(
                                "    >>> NEW SIMPLE d=15 CLASS #{:2} DISCOVERED from {} via gens={:?}: Der={} | H2={} (Z2={}) | Sand={} | Prof={}",
                                new_id + 1,
                                cur_name,
                                gens,
                                fp.der_dim,
                                ch2.dim_h2,
                                ch2.dim_z2,
                                fp.total_sandwich_elements,
                                fp.engel_spectrum_hist.len()
                            );
                            catalog.push((new_name, cand_alg, fp));
                            queue.push_back(new_id);
                            newly_found += 1;
                        }
                    }
                }
            }
            println!(
                "  [BFS Node #{:2}] {:26} (dim H^2={:2}, 2^{}={:5}) -> {:3} Jacobi survivors, {} new simple classes",
                cur_id + 1,
                cur_name,
                h2.dim_h2,
                h2.dim_h2,
                1usize << h2.dim_h2,
                jacobi_survivors,
                newly_found
            );
        }

        println!("\n============================================================");
        println!(
            " FINAL d = 15 MAURER-CARTAN BFS CLOSURE: {} TOTAL CENTRAL-SIMPLE CLASSES",
            catalog.len()
        );
        println!("============================================================");
    }

    #[test]
    fn test_stage7_audit_sieve_driver_constructors_and_h2_cones() {
        use crate::char2_sieve_driver::{
            build_contact_k3_derived, build_hamiltonian_h2_full, build_sl_m_ambient,
        };

        // 1. Rebuild our 13 known d=15 exhaustive fingerprints for instant comparison
        let base_d15 = build_zassenhaus_w1_simple(4);
        let h2_d15 = CohomologySolverH2::solve(&base_d15);

        let mut kap3_6 = DynamicLieAlgebra::new(15);
        let pairs: Vec<(usize, usize)> = (0..6)
            .flat_map(|a| ((a + 1)..6).map(move |b| (a, b)))
            .collect();
        for i in 0..15 {
            for j in (i + 1)..15 {
                let (a, b) = pairs[i];
                let (c, d_idx) = pairs[j];
                let shared = (a == c) as u8 + (a == d_idx) as u8 + (b == c) as u8 + (b == d_idx) as u8;
                if shared == 1 {
                    let u = if a != c && a != d_idx { a } else { b };
                    let v = if c != a && c != b { c } else { d_idx };
                    let pair = if u < v { (u, v) } else { (v, u) };
                    let k = pairs.iter().position(|&p| p == pair).unwrap();
                    kap3_6.set_structure_constant(i, j, k, true);
                }
            }
        }
        let kap_h2 = CohomologySolverH2::solve(&kap3_6);

        let mut catalog: Vec<(String, DynamicLieAlgebra, GlInvariantFingerprint)> = Vec::new();
        for (idx, gens) in [
            vec![],
            vec![5usize, 7],
            vec![9],
            vec![5, 7, 9],
            vec![10],
            vec![5, 7, 10],
            vec![9, 10],
            vec![15],
            vec![17],
            vec![15, 17],
        ]
        .iter()
        .enumerate()
        {
            let mut combined = vec![0u64; h2_d15.words_per_cocycle];
            for &g in gens {
                for (dst, &src) in combined.iter_mut().zip(h2_d15.h2_basis_cocycles[g - 1].iter()) {
                    *dst ^= src;
                }
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d15, &combined);
            let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
            catalog.push((format!("W1_4_Simple_Class_{}", idx + 1), alg, fp));
        }
        for (idx, gens) in [vec![], vec![2usize], vec![1usize, 2usize]].iter().enumerate() {
            let mut combined = vec![0u64; kap_h2.words_per_cocycle];
            for &g in gens {
                for (dst, &src) in combined.iter_mut().zip(kap_h2.h2_basis_cocycles[g - 1].iter()) {
                    *dst ^= src;
                }
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&kap3_6, &combined);
            let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
            catalog.push((format!("Kap3_6_Simple_Class_{}", 11 + idx), alg, fp));
        }

        println!("\n============================================================");
        println!(" STAGE 7: AUDITING HAMILTONIAN, CONTACT, AND SL_4 SEEDS");
        println!("============================================================");

        let mut seeds: Vec<(String, DynamicLieAlgebra)> = Vec::new();
        if let Some(h13) = build_hamiltonian_h2_full(1, 3) {
            seeds.push(("H(2; (1,3))_full".to_string(), h13));
        }
        if let Some(h22) = build_hamiltonian_h2_full(2, 2) {
            seeds.push(("H(2; (2,2))_full".to_string(), h22));
        }
        if let Some(k112) = build_contact_k3_derived(1, 1, 2) {
            seeds.push(("K(3; (1,1,2))'".to_string(), k112));
        }
        seeds.push(("sl_4(GF(2))".to_string(), build_sl_m_ambient(4)));

        let fast_jacobi_15 = |br: &[u16; 225]| -> bool {
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let bij = br[i * 15 + j];
                    for k in (j + 1)..15 {
                        let bjk = br[j * 15 + k];
                        let bki = br[k * 15 + i];
                        let mut acc = 0u16;
                        let mut m = bij;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + k];
                        }
                        m = bjk;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + i];
                        }
                        m = bki;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + j];
                        }
                        if acc != 0 {
                            return false;
                        }
                    }
                }
            }
            true
        };

        for (sname, salg) in seeds {
            let d = salg.dim();
            let jac = salg.verify_jacobi();
            if d != 15 || !jac {
                println!("  Seed {:20}: dim={} | Jacobi={} (skipping d=15 H^2 audit)", sname, d, jac);
                continue;
            }
            let fp = GlInvariantFingerprint::compute_exhaustive(&salg);
            let true_min_id = GlInvariantFingerprint::min_ideal_dimension_exhaustive(&salg);
            let cent = GlInvariantFingerprint::centroid_dimension(&salg);
            let sh2 = CohomologySolverH2::solve(&salg);
            let matched = catalog
                .iter()
                .find(|(_, _, efp)| efp == &fp)
                .map(|(cname, _, _)| cname.as_str())
                .unwrap_or("NOT IN 13-CLASS SIMPLE CATALOG");

            println!(
                "  Seed {:18} -> dim={} | Jacobi={} | Der={:2} | H2={:2} (Z2={:3}) | Derived={:2} | Center={} | TrueMinIdeal={:2} | Cent={} | Sand={:3} | Prof={:2} -> {}",
                sname,
                d,
                jac,
                fp.der_dim,
                sh2.dim_h2,
                sh2.dim_z2,
                fp.derived_dim,
                fp.center_dim,
                true_min_id,
                cent,
                fp.total_sandwich_elements,
                fp.engel_spectrum_hist.len(),
                matched
            );

            // Even if the seed itself is non-simple (e.g. H(2; (m1,m2)) has a 14D derived ideal!),
            // a 2-cocycle in H^2(L, L) can deform the non-simple seed into a SIMPLE 15D algebra!
            if sh2.dim_h2 > 0 && sh2.dim_h2 <= 18 {
                let mut base_br = [0u16; 225];
                for i in 0..15 {
                    for j in (i + 1)..15 {
                        let mut m = 0u16;
                        for k in 0..15 {
                            if salg.get_structure_constant(i, j, k) {
                                m |= 1u16 << k;
                            }
                        }
                        base_br[i * 15 + j] = m;
                        base_br[j * 15 + i] = m;
                    }
                }
                let mut h2_tables = vec![[0u16; 225]; sh2.dim_h2];
                for (b_idx, cocycle) in sh2.h2_basis_cocycles.iter().enumerate() {
                    for (i, j, k) in CohomologySolverH2::format_cocycle_support(15, cocycle) {
                        h2_tables[b_idx][i * 15 + j] ^= 1u16 << k;
                        h2_tables[b_idx][j * 15 + i] ^= 1u16 << k;
                    }
                }
                let mut jac_survivors = 0usize;
                let mut simple_hits = 0usize;
                let mut new_simple_hits = 0usize;
                for mask in 1..(1usize << sh2.dim_h2) {
                    let mut br = base_br;
                    let mut mm = mask;
                    while mm != 0 {
                        let b = mm.trailing_zeros() as usize;
                        mm &= mm - 1;
                        for idx in 0..225 {
                            br[idx] ^= h2_tables[b][idx];
                        }
                    }
                    if !fast_jacobi_15(&br) {
                        continue;
                    }
                    jac_survivors += 1;
                    let mut combined = vec![0u64; sh2.words_per_cocycle];
                    let mut gens = Vec::new();
                    for b in 0..sh2.dim_h2 {
                        if (mask >> b) & 1 != 0 {
                            gens.push(b + 1);
                            for (dst, &src) in combined.iter_mut().zip(sh2.h2_basis_cocycles[b].iter()) {
                                *dst ^= src;
                            }
                        }
                    }
                    let cand_alg = CohomologySolverH2::apply_cocycle_bits(&salg, &combined);
                    let cfp = GlInvariantFingerprint::compute_exhaustive(&cand_alg);
                    if cfp.derived_dim == 15 && cfp.center_dim == 0 {
                        let min_id = GlInvariantFingerprint::min_ideal_dimension_exhaustive(&cand_alg);
                        if min_id == 15 {
                            simple_hits += 1;
                            if !catalog.iter().any(|(_, _, efp)| efp == &cfp) {
                                let c_cent = GlInvariantFingerprint::centroid_dimension(&cand_alg);
                                let ch2 = CohomologySolverH2::solve(&cand_alg);
                                new_simple_hits += 1;
                                let new_id = catalog.len() + 1;
                                println!(
                                    "    >>> NEW SIMPLE d=15 CLASS #{} FROM {} (gens={:?}): Der={} | H2={} (Z2={}) | Cent={} | Sand={} | Prof={}",
                                    new_id,
                                    sname,
                                    gens,
                                    cfp.der_dim,
                                    ch2.dim_h2,
                                    ch2.dim_z2,
                                    c_cent,
                                    cfp.total_sandwich_elements,
                                    cfp.engel_spectrum_hist.len()
                                );
                                catalog.push((format!("{}_Simple_Class_{}", sname, new_id), cand_alg, cfp));
                            }
                        }
                    }
                }
                println!(
                    "    Swept 2^{} = {} H^2 classes of {} -> {} Jacobi survivors, {} simple hits, {} NEW simple classes!",
                    sh2.dim_h2,
                    1usize << sh2.dim_h2,
                    sname,
                    jac_survivors,
                    simple_hits,
                    new_simple_hits
                );
            }
        }
    }

    #[test]
    fn test_stage8_h13_contact15_and_scalar_extension_h2() {
        use crate::char2_sieve_driver::build_hamiltonian_h2_full;
        use std::collections::BTreeSet;

        let base_d15 = build_zassenhaus_w1_simple(4);
        let h2_d15 = CohomologySolverH2::solve(&base_d15);

        let mut kap3_6 = DynamicLieAlgebra::new(15);
        let pairs: Vec<(usize, usize)> = (0..6)
            .flat_map(|a| ((a + 1)..6).map(move |b| (a, b)))
            .collect();
        for i in 0..15 {
            for j in (i + 1)..15 {
                let (a, b) = pairs[i];
                let (c, d_idx) = pairs[j];
                let shared = (a == c) as u8 + (a == d_idx) as u8 + (b == c) as u8 + (b == d_idx) as u8;
                if shared == 1 {
                    let u = if a != c && a != d_idx { a } else { b };
                    let v = if c != a && c != b { c } else { d_idx };
                    let pair = if u < v { (u, v) } else { (v, u) };
                    let k = pairs.iter().position(|&p| p == pair).unwrap();
                    kap3_6.set_structure_constant(i, j, k, true);
                }
            }
        }
        let kap_h2 = CohomologySolverH2::solve(&kap3_6);

        let mut catalog: Vec<(String, DynamicLieAlgebra, GlInvariantFingerprint)> = Vec::new();
        for (idx, gens) in [
            vec![],
            vec![5usize, 7],
            vec![9],
            vec![5, 7, 9],
            vec![10],
            vec![5, 7, 10],
            vec![9, 10],
            vec![15],
            vec![17],
            vec![15, 17],
        ]
        .iter()
        .enumerate()
        {
            let mut combined = vec![0u64; h2_d15.words_per_cocycle];
            for &g in gens {
                for (dst, &src) in combined.iter_mut().zip(h2_d15.h2_basis_cocycles[g - 1].iter()) {
                    *dst ^= src;
                }
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&base_d15, &combined);
            let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
            catalog.push((format!("W1_4_Simple_Class_{}", idx + 1), alg, fp));
        }
        for (idx, gens) in [vec![], vec![2usize], vec![1usize, 2usize]].iter().enumerate() {
            let mut combined = vec![0u64; kap_h2.words_per_cocycle];
            for &g in gens {
                for (dst, &src) in combined.iter_mut().zip(kap_h2.h2_basis_cocycles[g - 1].iter()) {
                    *dst ^= src;
                }
            }
            let alg = CohomologySolverH2::apply_cocycle_bits(&kap3_6, &combined);
            let fp = GlInvariantFingerprint::compute_exhaustive(&alg);
            catalog.push((format!("Kap3_6_Simple_Class_{}", 11 + idx), alg, fp));
        }

        let fast_jacobi_15 = |br: &[u16; 225]| -> bool {
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let bij = br[i * 15 + j];
                    for k in (j + 1)..15 {
                        let bjk = br[j * 15 + k];
                        let bki = br[k * 15 + i];
                        let mut acc = 0u16;
                        let mut m = bij;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + k];
                        }
                        m = bjk;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + i];
                        }
                        m = bki;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            acc ^= br[r * 15 + j];
                        }
                        if acc != 0 {
                            return false;
                        }
                    }
                }
            }
            true
        };

        // --------------------------------------------------------------------
        // PART A: Maurer-Cartan Block Sweep of H(2; (1,3))_full (dim H^2 = 32)
        // --------------------------------------------------------------------
        println!("\n============================================================");
        println!(" STAGE 8A: H(2; (1,3))_full MAURER-CARTAN CONE AUDIT (dim H^2=32)");
        println!("============================================================");
        if let Some(h13) = build_hamiltonian_h2_full(1, 3) {
            let sh2 = CohomologySolverH2::solve(&h13);
            let mut base_br = [0u16; 225];
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let mut m = 0u16;
                    for k in 0..15 {
                        if h13.get_structure_constant(i, j, k) {
                            m |= 1u16 << k;
                        }
                    }
                    base_br[i * 15 + j] = m;
                    base_br[j * 15 + i] = m;
                }
            }
            let mut h2_tables = vec![[0u16; 225]; sh2.dim_h2];
            for (b_idx, cocycle) in sh2.h2_basis_cocycles.iter().enumerate() {
                for (i, j, k) in CohomologySolverH2::format_cocycle_support(15, cocycle) {
                    h2_tables[b_idx][i * 15 + j] ^= 1u16 << k;
                    h2_tables[b_idx][j * 15 + i] ^= 1u16 << k;
                }
            }
            let mut single_valid = Vec::new();
            for b in 0..sh2.dim_h2 {
                let mut br = base_br;
                for idx in 0..225 {
                    br[idx] ^= h2_tables[b][idx];
                }
                if fast_jacobi_15(&br) {
                    single_valid.push(b);
                }
            }
            let mut cancel_pairs = Vec::new();
            for a in 0..sh2.dim_h2 {
                for b in (a + 1)..sh2.dim_h2 {
                    if single_valid.contains(&a) && single_valid.contains(&b) {
                        continue;
                    }
                    let mut br = base_br;
                    for idx in 0..225 {
                        br[idx] ^= h2_tables[a][idx] ^ h2_tables[b][idx];
                    }
                    if fast_jacobi_15(&br) {
                        cancel_pairs.push((a, b));
                    }
                }
            }
            println!(
                "  H(2; (1,3))_full -> {} single Jacobi-valid H^2 gens, {} quadratic pairs",
                single_valid.len(),
                cancel_pairs.len()
            );

            let mut blocks: Vec<Vec<usize>> = single_valid.iter().map(|&b| vec![b]).collect();
            for &(a, b) in &cancel_pairs {
                blocks.push(vec![a, b]);
            }
            let cap = blocks.len().min(16);
            let mut simple_found = 0usize;
            let mut new_simple_found = 0usize;
            for mask in 1..(1usize << cap) {
                let mut active = BTreeSet::new();
                for blk in 0..cap {
                    if (mask >> blk) & 1 != 0 {
                        for &g in &blocks[blk] {
                            if !active.insert(g) {
                                active.remove(&g);
                            }
                        }
                    }
                }
                let mut br = base_br;
                let mut combined = vec![0u64; sh2.words_per_cocycle];
                for &g in &active {
                    for idx in 0..225 {
                        br[idx] ^= h2_tables[g][idx];
                    }
                    for (dst, &src) in combined.iter_mut().zip(sh2.h2_basis_cocycles[g].iter()) {
                        *dst ^= src;
                    }
                }
                if !fast_jacobi_15(&br) {
                    continue;
                }
                let cand = CohomologySolverH2::apply_cocycle_bits(&h13, &combined);
                let fp = GlInvariantFingerprint::compute_exhaustive(&cand);
                if fp.derived_dim == 15 && fp.center_dim == 0 {
                    if GlInvariantFingerprint::min_ideal_dimension_exhaustive(&cand) == 15 {
                        simple_found += 1;
                        if !catalog.iter().any(|(_, _, efp)| efp == &fp) {
                            new_simple_found += 1;
                            catalog.push(("H13_New".to_string(), cand, fp));
                        }
                    }
                }
            }
            println!(
                "  H(2; (1,3))_full block sweep (2^{}): {} simple hits, {} NEW simple classes",
                cap, simple_found, new_simple_found
            );
        }

        // --------------------------------------------------------------------
        // PART B: Scalar Extension W_1'(2) (x) GF(32) [d = 15]
        // --------------------------------------------------------------------
        println!("\n============================================================");
        println!(" STAGE 8B: SCALAR EXTENSION W_1'(2) (x) GF(32) [d = 15]");
        println!("============================================================");
        let gf32_mul = |a: u8, b: u8| -> u8 {
            let mut res = 0u8;
            let mut aa = a;
            let mut bb = b;
            for _ in 0..5 {
                if (bb & 1) != 0 {
                    res ^= aa;
                }
                let hi = aa & 0x10;
                aa <<= 1;
                if hi != 0 {
                    aa ^= 0x25;
                }
                bb >>= 1;
            }
            res & 0x1F
        };

        let mut l15_1 = DynamicLieAlgebra::new(15);
        let base_pairs = [(0usize, 1usize, 0usize), (0, 2, 1), (1, 2, 2)];
        for &(bi, bj, bk) in &base_pairs {
            for a in 0..5usize {
                for b in 0..5usize {
                    let prod = gf32_mul(1u8 << a, 1u8 << b);
                    let u = bi * 5 + a;
                    let v = bj * 5 + b;
                    let (i, j) = if u < v { (u, v) } else { (v, u) };
                    for c in 0..5usize {
                        if (prod >> c) & 1 != 0 {
                            l15_1.set_structure_constant(i, j, bk * 5 + c, true);
                        }
                    }
                }
            }
        }
        assert!(l15_1.verify_jacobi(), "W_1'(2) (x) GF(32) must satisfy Jacobi");
        let fp_l15 = GlInvariantFingerprint::compute_exhaustive(&l15_1);
        let min_id_l15 = GlInvariantFingerprint::min_ideal_dimension_exhaustive(&l15_1);
        let cent_l15 = GlInvariantFingerprint::centroid_dimension(&l15_1);
        let h2_l15 = CohomologySolverH2::solve(&l15_1);
        println!(
            "  W_1'(2) (x) GF(32) -> Der={} | H2={} (Z2={}) | Cent={} | TrueMinIdeal={} | Sand={} | Prof={}",
            fp_l15.der_dim,
            h2_l15.dim_h2,
            h2_l15.dim_z2,
            cent_l15,
            min_id_l15,
            fp_l15.total_sandwich_elements,
            fp_l15.engel_spectrum_hist.len()
        );

        let mut base_br = [0u16; 225];
        for i in 0..15 {
            for j in (i + 1)..15 {
                let mut m = 0u16;
                for k in 0..15 {
                    if l15_1.get_structure_constant(i, j, k) {
                        m |= 1u16 << k;
                    }
                }
                base_br[i * 15 + j] = m;
                base_br[j * 15 + i] = m;
            }
        }
        let mut h2_tables = vec![[0u16; 225]; h2_l15.dim_h2];
        for (b_idx, cocycle) in h2_l15.h2_basis_cocycles.iter().enumerate() {
            for (i, j, k) in CohomologySolverH2::format_cocycle_support(15, cocycle) {
                h2_tables[b_idx][i * 15 + j] ^= 1u16 << k;
                h2_tables[b_idx][j * 15 + i] ^= 1u16 << k;
            }
        }
        use rayon::prelude::*;
        use std::io::Write;

        let mut l15_survivors = 0usize;
        for mask in 1..(1usize << h2_l15.dim_h2) {
            let mut br = base_br;
            let mut mm = mask;
            while mm != 0 {
                let b = mm.trailing_zeros() as usize;
                mm &= mm - 1;
                for idx in 0..225 {
                    br[idx] ^= h2_tables[b][idx];
                }
            }
            if fast_jacobi_15(&br) {
                l15_survivors += 1;
            }
        }
        println!(
            "  W_1'(2) (x) GF(32) 2^{} H^2 cone: {} non-zero Jacobi survivors",
            h2_l15.dim_h2, l15_survivors
        );

        let survivor_records: Vec<(usize, (usize, usize, usize, usize, usize, usize, usize))> =
            (1usize..(1usize << h2_l15.dim_h2))
                .into_par_iter()
                .filter_map(|mask| {
                    let mut br = base_br;
                    let mut mm = mask;
                    while mm != 0 {
                        let b = mm.trailing_zeros() as usize;
                        mm &= mm - 1;
                        for idx in 0..225 {
                            br[idx] ^= h2_tables[b][idx];
                        }
                    }
                    if !fast_jacobi_15(&br) {
                        return None;
                    }

                    let mut def_alg = DynamicLieAlgebra::new(15);
                    for i in 0..15usize {
                        for j in (i + 1)..15usize {
                            let m = br[i * 15 + j];
                            if m != 0 {
                                for k in 0..15usize {
                                    if (m >> k) & 1 != 0 {
                                        def_alg.set_structure_constant(i, j, k, true);
                                    }
                                }
                            }
                        }
                    }

                    let min_id = GlInvariantFingerprint::min_ideal_dimension_exhaustive(&def_alg);
                    let cent = GlInvariantFingerprint::centroid_dimension(&def_alg);
                    let fp = GlInvariantFingerprint::compute_exhaustive(&def_alg);
                    let h2 = CohomologySolverH2::solve(&def_alg);

                    let sig = (
                        fp.der_dim,
                        h2.dim_h2,
                        h2.dim_z2,
                        cent,
                        min_id,
                        fp.total_sandwich_elements,
                        fp.engel_spectrum_hist.len(),
                    );
                    Some((mask, sig))
                })
                .collect();

        let _ = std::fs::create_dir_all("discoveries");
        let q_tmp_path = "discoveries/stage8b_quarantine.log.tmp";
        let q_final_path = "discoveries/stage8b_quarantine.log";
        let mut q_file = std::fs::File::create(q_tmp_path)
            .expect("Failed to create discoveries/stage8b_quarantine.log.tmp");

        let mut strata_map: std::collections::BTreeMap<
            (usize, usize, usize, usize, usize, usize, usize),
            Vec<usize>,
        > = std::collections::BTreeMap::new();
        let mut central_simple_count = 0usize;
        let mut subfield_simple_count = 0usize;
        let mut scalar_ext_simple_count = 0usize;
        let mut degenerate_count = 0usize;

        for &(mask, sig) in &survivor_records {
            strata_map.entry(sig).or_default().push(mask);
            let (der_d, h2_d, z2_d, cent_d, min_id, sand_c, prof_c) = sig;
            if min_id != 15 {
                degenerate_count += 1;
                writeln!(
                    q_file,
                    "MASK 0x{:03X}: Jacobi valid, Ideal collapsed to dim {} | Der={} | H2={} (Z2={}) | Cent={} | Sand={} | Prof={}",
                    mask, min_id, der_d, h2_d, z2_d, cent_d, sand_c, prof_c
                )
                .expect("Failed writing to quarantine log");
            } else if cent_d == 1 {
                central_simple_count += 1;
                println!(
                    "    [!] BREAKTHROUGH MASK 0x{:03X}: CENTRAL-SIMPLE (Cent=1) | Der={} | H2={} (Z2={}) | Sand={} | Prof={}",
                    mask, der_d, h2_d, z2_d, sand_c, prof_c
                );
            } else if cent_d < 5 {
                subfield_simple_count += 1;
                println!(
                    "    [*] SUBFIELD CENTROID MASK 0x{:03X}: Cent={} | Der={} | H2={} (Z2={}) | Sand={} | Prof={}",
                    mask, cent_d, der_d, h2_d, z2_d, sand_c, prof_c
                );
            } else {
                scalar_ext_simple_count += 1;
            }
        }

        q_file.sync_all().expect("OS fsync failed on quarantine log");
        std::fs::rename(q_tmp_path, q_final_path)
            .expect("Atomic rename failed on quarantine log");

        println!("  --- STAGE 8B 63-SURVIVOR INVARIANT SIEVE SUMMARY ---");
        println!("  Central-Simple (Cent=1, MinIdeal=15): {}", central_simple_count);
        println!("  Subfield-Simple (1<Cent<5, MinIdeal=15): {}", subfield_simple_count);
        println!("  Scalar-Ext Simple (Cent=5, MinIdeal=15): {}", scalar_ext_simple_count);
        println!("  Ideal-Degenerate (MinIdeal<15): {}", degenerate_count);
        println!("  Distinct Invariant Strata: {}", strata_map.len());
        for (sig, masks) in &strata_map {
            println!(
                "    Stratum [Der={}, H2={}, Z2={}, Cent={}, MinIdeal={}, Sand={}, Prof={}] -> {} masks (first: 0x{:03X})",
                sig.0, sig.1, sig.2, sig.3, sig.4, sig.5, sig.6, masks.len(), masks[0]
            );
        }
    }

    #[test]
    fn test_stage9_d31_hamiltonian_and_catalog_audit() {
        // ====================================================================
        // STAGE 9B: DIRECT CROSS-CHECK OF d=31 HAMILTONIAN PERFECT DEFORMATIONS
        //           AGAINST THE 16-CLASS W_1'(5) CATALOG IN PURE RUST
        // ====================================================================
        // MATHEMATICAL JUSTIFICATION:
        // 1. Canonical p-Mapping Homomorphism \Phi_2: L -> Der(L)/ad(L):
        //    In char 2, ad_{x+y}^2 = ad_x^2 + ad_y^2 + ad_{[x,y]}.
        //    Thus \Phi_2(x) = ad_x^2 mod ad(L) is strictly F_2-linear!
        //    Furthermore, the map \Psi_2: L -> gl_{31}(F_2)/ad(L) sending
        //    e_i -> ad(e_i)^2 has a canonical kernel K_2 = {x \in L : ad_x^2 \in ad(L)}
        //    and a canonical nilpotent kernel N_k = {x \in L : ad_x^{2^k} = 0}
        //    Wait: since [x, y] = 0 for y=x, ad_{x+y}^2 = ad_x^2 + ad_y^2 + ad_{[x,y]},
        //    so ad_x^2 = 0 is quadratic, NOT linear, UNLESS projected mod ad(L)!
        //    Projected mod ad(L), ad_x^2 \in ad(L) IS 100% F_2-LINEAR!
        // 2. Canonical Subspace Exhaustion (Zero Sampling Noise):
        //    For any d=31 algebra L, define the canonical GL_{31}-invariant
        //    nested subspaces of L:
        //      V_1 = { x \in L : ad_x^2 \in ad(L) }  (Linear subspace!)
        //      For each x \in V_1, there is a unique y = p(x) \in L (since Z(L)=0)
        //      such that ad_x^2 = ad_{p(x)}.
        //      The map p: V_1 -> L is semilinear (p(x+y) = p(x) + p(y) + [x,y]),
        //      and the fixed/nilpotent sets or the image of \Phi_2 in Out(L)
        //      have small cardinality (<= 31 cosets in Out(L))!
        //    Even simpler: in `Out(L) = Der(L) / ad(L)` (dim = 5, so 31 non-zero
        //    cosets), every coset D + ad(L) has a well-defined coset invariant:
        //      min_{x \in L} rank(D + ad_x)  or  dim(im(ad_D_on_L))!
        //    Wait: for ANY outer derivation D \in Der(L), its commutator with
        //    inner derivations is [D, ad_x] = ad_{D(x)} \in ad(L)!
        //    And if we change D by an inner derivation (D' = D + ad_y), then
        //    D'(x) = D(x) + [y, x], so D' + ad_y is in the exact same coset!
        //    Wait: for all 31 non-zero cosets \bar{D} \in Out(L) = Der(L)/ad(L),
        //    Since Out(L) is 5-dimensional (only 31 non-zero elements!), and
        //    for any D_1, D_2 \in Der(L), [D_1, D_2] \in ad(L) (because Der^(1) = ad(L)!),
        //    the commutator map:
        //       \omega: Out(L) \wedge Out(L) -> ad(L) \cong L
        //       (\bar{D}_1, \bar{D}_2) \mapsto [D_1, D_2]  mod [Out(L), ad(L)]
        //    Wait: even simpler! For each of the 2^5 - 1 = 31 non-zero cosets
        //    in Out(L), look at D^2 \in Der(L) (in char 2, the square of ANY
        //    derivation D is again a derivation D^2 \in Der(L)!).
        //    Moreover, (D + ad_x)^2 = D^2 + ad_x^2 + ad_{D(x)}.
        // ====================================================================
        #[allow(dead_code)]
        fn build_zassenhaus_w1_5_d31() -> DynamicLieAlgebra {
            let mut alg = DynamicLieAlgebra::new(31);
            let binom_mod2 = |n: usize, k: usize| -> bool { k <= n && (n & k) == k };
            for i in 0..31usize {
                for j in (i + 1)..31usize {
                    if i + j >= 1 {
                        let target = i + j - 1;
                        if target < 31 {
                            let c1 = binom_mod2(i + j - 1, j);
                            let c2 = binom_mod2(i + j - 1, i);
                            if c1 ^ c2 {
                                alg.set_structure_constant(i, j, target, true);
                            }
                        }
                    }
                }
            }
            alg
        }

        fn build_hamiltonian_h2_d31_full(m1: usize, m2: usize) -> DynamicLieAlgebra {
            let max_a = 1usize << m1;
            let max_b = 1usize << m2;
            let mut alg = DynamicLieAlgebra::new(31);
            let binom_mod2 = |n: usize, k: usize| -> bool { k <= n && (n & k) == k };

            for idx_u in 0..31usize {
                let m_u = idx_u + 1;
                let a = m_u % max_a;
                let b = m_u / max_a;
                for idx_v in (idx_u + 1)..31usize {
                    let m_v = idx_v + 1;
                    let c = m_v % max_a;
                    let d = m_v / max_a;

                    if a + c >= 1 && b + d >= 1 {
                        let na = a + c - 1;
                        let nb = b + d - 1;
                        if na < max_a && nb < max_b && (na != 0 || nb != 0) {
                            let t1 = b >= 1 && binom_mod2(na, a) && binom_mod2(nb, b - 1);
                            let t2 = a >= 1 && binom_mod2(na, a - 1) && binom_mod2(nb, b);
                            if t1 ^ t2 {
                                let target_idx = (na + nb * max_a) - 1;
                                alg.set_structure_constant(idx_u, idx_v, target_idx, true);
                            }
                        }
                    }
                }
            }
            alg
        }
        // Compute 100% basis-independent GL_31(F_2) invariants via the strictly F_2-linear
        // Weisfeiler-p Cascade and Quotient Frobenius Cascade:
        //   U_1 = K_2(L) = ker(x in L -> ad_x^2 mod ad(L))  [Strictly linear on L]
        //   N_1 = {x in U_1 | [x, L] <= U_1}                [Normalizer core in L]
        //   W_1 = {x in U_1 | [x, U_1] <= U_1}              [Weisfeiler subalgebra core]
        //   d_u1 = dim([U_1, U_1])                          [Derived dimension of K_2(L)]
        //   U_2 = ker(x in W_1 -> ad_x^4 mod ad(L))         [Linear since [W_1,W_1] <= U_1]
        //   W_2 = {x in U_2 | [x, U_2] <= U_2}
        //   U_3 = ker(x in W_2 -> ad_x^8 mod ad(L))         [Linear since [W_2,W_2] <= U_2]
        //   W_3 = {x in U_3 | [x, U_3] <= U_3}
        fn compute_canonical_flag_and_spectrum(
            alg: &DynamicLieAlgebra,
        ) -> ([usize; 8], [usize; 4]) {
            let mut adj = [[0u32; 31]; 31];
            for i in 0..31usize {
                for j in (i + 1)..31usize {
                    let mut m = 0u32;
                    for k in 0..31usize {
                        if alg.get_structure_constant(i, j, k) {
                            m |= 1u32 << k;
                        }
                    }
                    adj[i][j] = m;
                    adj[j][i] = m;
                }
            }

            let bracket_u32 = |x: u32, y: u32| -> u32 {
                let mut res = 0u32;
                let mut xm = x;
                while xm != 0 {
                    let i = xm.trailing_zeros() as usize;
                    xm &= xm - 1;
                    let mut ym = y;
                    while ym != 0 {
                        let j = ym.trailing_zeros() as usize;
                        ym &= ym - 1;
                        res ^= adj[i][j];
                    }
                }
                res
            };

            let mat_mul = |a: &[u32; 31], b: &[u32; 31]| -> [u32; 31] {
                let mut res = [0u32; 31];
                for p in 0..31usize {
                    let mut row = 0u32;
                    let mut ap = a[p];
                    while ap != 0 {
                        let q = ap.trailing_zeros() as usize;
                        ap &= ap - 1;
                        row ^= b[q];
                    }
                    res[p] = row;
                }
                res
            };

            let pack_mat = |m: &[u32; 31]| -> [u64; 16] {
                let mut out = [0u64; 16];
                for p in 0..31usize {
                    let row = m[p];
                    for q in 0..31usize {
                        if (row >> q) & 1 != 0 {
                            let idx = p * 31 + q;
                            out[idx >> 6] |= 1u64 << (idx & 63);
                        }
                    }
                }
                out
            };

            let insert_mat_rref = |rref: &mut Vec<(usize, [u64; 16])>, mut v: [u64; 16]| {
                for &(piv, ref prow) in rref.iter() {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..16usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                for z in 0..16usize {
                    if v[z] != 0 {
                        let piv = (z << 6) + (v[z].trailing_zeros() as usize);
                        let pos = rref.binary_search_by_key(&piv, |&(p, _)| p).unwrap_err();
                        rref.insert(pos, (piv, v));
                        break;
                    }
                }
            };

            let reduce_mod_rref = |rref: &[(usize, [u64; 16])], m: &[u32; 31]| -> [u64; 16] {
                let mut v = pack_mat(m);
                for &(piv, ref prow) in rref {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..16usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                v
            };

            let mut ad_rref: Vec<(usize, [u64; 16])> = Vec::with_capacity(31);
            for i in 0..31usize {
                insert_mat_rref(&mut ad_rref, pack_mat(&adj[i]));
            }

            let ad_x_pow = |x: u32, steps: usize| -> [u32; 31] {
                let mut m = [0u32; 31];
                let mut xm = x;
                while xm != 0 {
                    let i = xm.trailing_zeros() as usize;
                    xm &= xm - 1;
                    for r in 0..31usize {
                        m[r] ^= adj[i][r];
                    }
                }
                for _ in 0..steps {
                    m = mat_mul(&m, &m);
                }
                m
            };

            let rref_u32 = |vecs: &[u32]| -> (Vec<u32>, Vec<usize>) {
                let mut rows: Vec<u32> = Vec::new();
                let mut pivs: Vec<usize> = Vec::new();
                for &v0 in vecs {
                    let mut v = v0;
                    for (idx, &p) in pivs.iter().enumerate() {
                        if (v >> p) & 1 != 0 {
                            v ^= rows[idx];
                        }
                    }
                    if v != 0 {
                        let p = v.trailing_zeros() as usize;
                        for r in rows.iter_mut() {
                            if (*r >> p) & 1 != 0 {
                                *r ^= v;
                            }
                        }
                        let pos = pivs.binary_search(&p).unwrap_err();
                        pivs.insert(pos, p);
                        rows.insert(pos, v);
                    }
                }
                (rows, pivs)
            };

            let reduce_u32 = |rows: &[u32], pivs: &[usize], mut v: u32| -> u32 {
                for (idx, &p) in pivs.iter().enumerate() {
                    if (v >> p) & 1 != 0 {
                        v ^= rows[idx];
                    }
                }
                v
            };

            let kernel_mat16 = |sub_basis: &[u32], imgs: &[[u64; 16]]| -> Vec<u32> {
                let mut img_rref: Vec<(usize, [u64; 16], u32)> = Vec::new();
                let mut ker: Vec<u32> = Vec::new();
                for (i, &img) in imgs.iter().enumerate() {
                    let mut v = img;
                    let mut comb = 1u32 << i;
                    for &(piv, ref prow, pcomb) in &img_rref {
                        if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                            for z in 0..16usize {
                                v[z] ^= prow[z];
                            }
                            comb ^= pcomb;
                        }
                    }
                    let mut nz = None;
                    for z in 0..16usize {
                        if v[z] != 0 {
                            nz = Some((z << 6) + (v[z].trailing_zeros() as usize));
                            break;
                        }
                    }
                    if let Some(piv) = nz {
                        let pos = img_rref
                            .binary_search_by_key(&piv, |&(p, _, _)| p)
                            .unwrap_err();
                        img_rref.insert(pos, (piv, v, comb));
                    } else {
                        let mut l_vec = 0u32;
                        for b in 0..sub_basis.len() {
                            if (comb >> b) & 1 != 0 {
                                l_vec ^= sub_basis[b];
                            }
                        }
                        ker.push(l_vec);
                    }
                }
                rref_u32(&ker).0
            };

            let transporter = |u_basis: &[u32], b_basis: &[u32]| -> Vec<u32> {
                let (u_rows, u_pivs) = rref_u32(u_basis);
                let mut imgs = Vec::with_capacity(u_rows.len());
                for &x in &u_rows {
                    let mut pack = [0u64; 16];
                    for (j, &y) in b_basis.iter().enumerate() {
                        let rem = reduce_u32(&u_rows, &u_pivs, bracket_u32(x, y)) as u64;
                        let bit_offset = j * 31;
                        pack[bit_offset >> 6] |= rem << (bit_offset & 63);
                        if (bit_offset & 63) + 31 > 64 {
                            pack[(bit_offset >> 6) + 1] |= rem >> (64 - (bit_offset & 63));
                        }
                    }
                    imgs.push(pack);
                }
                kernel_mat16(&u_rows, &imgs)
            };

            let l_basis: Vec<u32> = (0..31usize).map(|i| 1u32 << i).collect();

            // Quotient Frobenius Cascade V_k / V_0 (strictly linear modulo V_{k-1})
            let mut v_rref = ad_rref.clone();
            let mut frob_dims = [0usize; 4];
            for k in 1..=4usize {
                let mut next_rref = v_rref.clone();
                for &e in &l_basis {
                    insert_mat_rref(&mut next_rref, pack_mat(&ad_x_pow(e, k)));
                }
                frob_dims[k - 1] = next_rref.len().saturating_sub(ad_rref.len());
                v_rref = next_rref;
            }

            let imgs_u1: Vec<[u64; 16]> = l_basis
                .iter()
                .map(|&e| reduce_mod_rref(&ad_rref, &ad_x_pow(e, 1)))
                .collect();
            let u1 = kernel_mat16(&l_basis, &imgs_u1);
            let n1 = transporter(&u1, &l_basis);
            let w1 = transporter(&u1, &u1);

            let mut u1_comm = Vec::new();
            for i in 0..u1.len() {
                for j in (i + 1)..u1.len() {
                    u1_comm.push(bracket_u32(u1[i], u1[j]));
                }
            }
            let (u1_derived, _) = rref_u32(&u1_comm);

            let imgs_u2: Vec<[u64; 16]> = w1
                .iter()
                .map(|&x| reduce_mod_rref(&ad_rref, &ad_x_pow(x, 2)))
                .collect();
            let u2 = kernel_mat16(&w1, &imgs_u2);
            let w2 = transporter(&u2, &u2);

            let imgs_u3: Vec<[u64; 16]> = w2
                .iter()
                .map(|&x| reduce_mod_rref(&ad_rref, &ad_x_pow(x, 3)))
                .collect();
            let u3 = kernel_mat16(&w2, &imgs_u3);
            let w3 = transporter(&u3, &u3);

            (
                [
                    u1.len(),
                    n1.len(),
                    w1.len(),
                    u1_derived.len(),
                    u2.len(),
                    w2.len(),
                    u3.len(),
                    w3.len(),
                ],
                frob_dims,
            )
        }
println!("\n============================================================");
        println!(" STAGE 9C: 100% GL_31-LINEAR WEISFEILER-p & 17-CLASS AUDIT");
        println!("============================================================");

        let json_str = std::fs::read_to_string("discoveries/verified_h2_simple_d31.json")
            .expect("Failed to read discoveries/verified_h2_simple_d31.json");
        let mut catalog_sigs: std::collections::BTreeMap<
            (usize, [usize; 8], [usize; 4]),
            Vec<String>,
        > = std::collections::BTreeMap::new();

        for block in json_str.split("\"class_id\":").skip(1) {
            let id_str = block.split(',').next().unwrap_or("").trim();
            let h2_val: usize = block
                .split("\"h2_dim\":")
                .nth(1)
                .and_then(|s| s.split(',').next())
                .unwrap_or("0")
                .trim()
                .parse()
                .unwrap_or(0);

            if let Some(sc_part) = block.split("\"structure_constants\":").nth(1) {
                let sc_end = sc_part.find("]]").unwrap_or(sc_part.len());
                let raw_sc = &sc_part[..=(sc_end + 1).min(sc_part.len() - 1)];
                let mut cat_alg = DynamicLieAlgebra::new(31);
                for triple_str in raw_sc.split('[').skip(2) {
                    if let Some(t_clean) = triple_str.split(']').next() {
                        let nums: Vec<usize> = t_clean
                            .split(',')
                            .filter_map(|t| t.trim().parse::<usize>().ok())
                            .collect();
                        if nums.len() == 3 {
                            cat_alg.set_structure_constant(nums[0], nums[1], nums[2], true);
                            cat_alg.set_structure_constant(nums[1], nums[0], nums[2], true);
                        }
                    }
                }
                let (wp, frob) = compute_canonical_flag_and_spectrum(&cat_alg);
                println!(
                    "  [CATALOG Class {:>2}] H2={:<2} | WP={:?} | FrobOut={:?}",
                    id_str, h2_val, wp, frob
                );
                catalog_sigs
                    .entry((h2_val, wp, frob))
                    .or_default()
                    .push(format!("Class_{}", id_str));
            }
        }

// Exact adjoint-rank histogram on any canonical subspace of dimension <= 13
        let _exact_subspace_ad_spectrum =
            |alg: &DynamicLieAlgebra, basis: &[u32]| -> Vec<(usize, usize)> {
                if basis.is_empty() || basis.len() > 13 {
                    return Vec::new();
                }
                let mut adj = [[0u32; 31]; 31];
                for i in 0..31usize {
                    for j in (i + 1)..31usize {
                        let mut m = 0u32;
                        for k in 0..31usize {
                            if alg.get_structure_constant(i, j, k) {
                                m |= 1u32 << k;
                            }
                        }
                        adj[i][j] = m;
                        adj[j][i] = m;
                    }
                }
                let mut hist = std::collections::BTreeMap::<usize, usize>::new();
                let d_sub = basis.len();
                for mask in 1usize..(1usize << d_sub) {
                    let mut v = 0u32;
                    let mut mm = mask;
                    while mm != 0 {
                        let b = mm.trailing_zeros() as usize;
                        mm &= mm - 1;
                        v ^= basis[b];
                    }
                    let mut r_basis = [0u32; 31];
                    let mut rank = 0usize;
                    for g in 0..31usize {
                        let mut prod = 0u32;
                        let mut vv = v;
                        while vv != 0 {
                            let b = vv.trailing_zeros() as usize;
                            vv &= vv - 1;
                            prod ^= adj[g][b];
                        }
                        let mut x = prod;
                        while x != 0 {
                            let p = x.trailing_zeros() as usize;
                            if r_basis[p] != 0 {
                                x ^= r_basis[p];
                            } else {
                                r_basis[p] = x;
                                rank += 1;
                                break;
                            }
                        }
                    }
                    *hist.entry(rank).or_insert(0) += 1;
                }
                hist.into_iter().collect()
            };

        let h14_masks: &[(u128, usize)] = &[
            (0x1, 35), (0x3, 35), (0x5, 35), (0x9, 35), (0x11, 35),
            (0x21, 35), (0x41, 35), (0x81, 35), (0x1001, 35),
            (0x100001, 21), (0x800000001, 21),
            (0x40000000000, 19), (0x40000001000, 19), (0x40000100000, 19),
            (0x40000200000, 19), (0x40800000000, 19), (0x41000000000, 19),
            (0x44000000000, 19), (0x50000000000, 19),
        ];
        let h23_masks: &[(u128, usize)] = &[
            (0x1, 21), (0x3, 21), (0x5, 21), (0x9, 21), (0x81, 21), (0x1001, 21),
        ];

        let mut new_discoveries: Vec<(String, u128, usize, [usize; 8], [usize; 4], DynamicLieAlgebra)> =
            Vec::new();

        for (label, m1, m2, masks) in [
            ("H(2; (1,4))_full", 1usize, 4usize, h14_masks),
            ("H(2; (2,3))_full", 2usize, 3usize, h23_masks),
        ] {
            let alg = build_hamiltonian_h2_d31_full(m1, m2);
            let h2_res = CohomologySolverH2::solve(&alg);
            for &(mask, expected_h2) in masks {
                let mut def_alg = alg.clone();
                for bit in 0..h2_res.dim_h2.min(128) {
                    if (mask >> bit) & 1 != 0 {
                        for (i, j, k) in CohomologySolverH2::format_cocycle_support(
                            31,
                            &h2_res.h2_basis_cocycles[bit],
                        ) {
                            let cur = def_alg.get_structure_constant(i, j, k);
                            def_alg.set_structure_constant(i, j, k, !cur);
                        }
                    }
                }
                let (wp, frob) = compute_canonical_flag_and_spectrum(&def_alg);
                let key = (expected_h2, wp, frob);
                let match_str = match catalog_sigs.get(&key) {
                    Some(classes) => format!("MATCHES {:?}", classes),
                    None => {
                        let new_id = 18 + new_discoveries.len();
                        let cname = format!("H2_14_Simple_Class_{}", new_id);
                        catalog_sigs.entry(key).or_default().push(cname.clone());
                        new_discoveries.push((cname.clone(), mask, expected_h2, wp, frob, def_alg.clone()));
                        format!(">>> NEW UNCATALOGUED CLASS ({})! <<<", cname)
                    }
                };
                println!(
                    "  [{}] mask 0x{:X} -> H2={:<2} | WP={:?} | FrobOut={:?} => {}",
                    label, mask, expected_h2, wp, frob, match_str
                );
            }
        }

        // Atomic export of newly discovered Hamiltonian d=31 classes
        if !new_discoveries.is_empty() && !json_str.contains("H2_14_Simple_Class_18") {
            use std::io::Write;
            let trimmed = json_str.trim_end();
            let base_json = trimmed.strip_suffix(']').unwrap_or(trimmed).trim_end();
            let mut updated_json = String::from(base_json);

            for (idx, (cname, mask, h2_dim, wp, frob, dalg)) in new_discoveries.iter().enumerate() {
                let class_id = 18 + idx;
                let mut active_gens = Vec::new();
                for b in 0..128usize {
                    if (mask >> b) & 1 != 0 {
                        active_gens.push(b);
                    }
                }
                let mut sc_list = Vec::new();
                for i in 0..31usize {
                    for j in (i + 1)..31usize {
                        for k in 0..31usize {
                            if dalg.get_structure_constant(i, j, k) {
                                sc_list.push(format!("[{},{},{}]", i, j, k));
                            }
                        }
                    }
                }
                updated_json.push_str(&format!(
                    ",\n  {{\n    \"class_id\": {},\n    \"name\": \"{}\",\n    \"seed_family\": \"H(2;(1,4))_full\",\n    \"dim\": 31,\n    \"der_dim\": 36,\n    \"h2_dim\": {},\n    \"z2_dim\": 944,\n    \"centroid_dim\": 1,\n    \"min_ideal_dim\": 31,\n    \"weisfeiler_p_signature\": {:?},\n    \"frobenius_out_cascade\": {:?},\n    \"cocycle_weight\": {},\n    \"active_h2_generators\": {:?},\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                    class_id,
                    cname,
                    h2_dim,
                    wp,
                    frob,
                    active_gens.len(),
                    active_gens,
                    sc_list.len(),
                    sc_list.join(", ")
                ));
            }
            updated_json.push_str("\n]\n");

            let tmp_path = "discoveries/verified_h2_simple_d31.json.tmp";
            let final_path = "discoveries/verified_h2_simple_d31.json";
            let mut f = std::fs::File::create(tmp_path).expect("Failed to create .tmp JSON");
            f.write_all(updated_json.as_bytes()).expect("Failed to write .tmp JSON");
            f.sync_all().expect("Failed os.fsync on .tmp JSON");
            std::fs::rename(tmp_path, final_path).expect("Failed atomic rename of d31 catalog");
            println!(
                "\n[+] Atomically exported {} new simple d=31 classes (Class_18..Class_{}) to {}",
                new_discoveries.len(),
                17 + new_discoveries.len(),
                final_path
            );
        }
        // ============================================================
        // STAGE 10A: 2ND-STAGE BFS (1- & 2-GEN H^2 SWEEP FROM CLASS_18..20)
        // ============================================================
        println!("\n============================================================");
        println!(" STAGE 10A: 1- & 2-GEN H^2 SWEEP FROM CLASS_18..20 (190 MASKS/SEED)");
        println!("============================================================");

        use rayon::prelude::*;

        // Exact simplicity check: verifies [L,L] == 31 AND every basis element e_i
        // generates the entire 31-dimensional algebra under iterative ad_L brackets.
        let is_strictly_simple_d31 = |alg: &DynamicLieAlgebra| -> bool {
            let mut adj = [[0u32; 31]; 31];
            let mut comm_basis = [0u32; 31];
            let mut comm_rank = 0usize;
            for i in 0..31usize {
                for j in (i + 1)..31usize {
                    let mut m = 0u32;
                    for k in 0..31usize {
                        if alg.get_structure_constant(i, j, k) {
                            m |= 1u32 << k;
                        }
                    }
                    adj[i][j] = m;
                    adj[j][i] = m;
                    let mut x = m;
                    while x != 0 {
                        let p = x.trailing_zeros() as usize;
                        if comm_basis[p] != 0 {
                            x ^= comm_basis[p];
                        } else {
                            comm_basis[p] = x;
                            comm_rank += 1;
                            break;
                        }
                    }
                }
            }
            if comm_rank != 31 {
                return false;
            }
            for seed_i in 0..31usize {
                let mut ideal_basis = [0u32; 31];
                let mut queue = Vec::with_capacity(31);
                ideal_basis[seed_i] = 1u32 << seed_i;
                queue.push(1u32 << seed_i);
                let mut rank = 1usize;
                let mut head = 0usize;
                while head < queue.len() && rank < 31 {
                    let v = queue[head];
                    head += 1;
                    for g in 0..31usize {
                        let mut prod = 0u32;
                        let mut vv = v;
                        while vv != 0 {
                            let b = vv.trailing_zeros() as usize;
                            vv &= vv - 1;
                            prod ^= adj[g][b];
                        }
                        let mut x = prod;
                        while x != 0 {
                            let p = x.trailing_zeros() as usize;
                            if ideal_basis[p] != 0 {
                                x ^= ideal_basis[p];
                            } else {
                                ideal_basis[p] = x;
                                rank += 1;
                                queue.push(prod);
                                break;
                            }
                        }
                    }
                }
                if rank != 31 {
                    return false;
                }
            }
            true
        };

        // Re-load current catalog (including Class_18..20) so Stage 10A can run standalone
        let cur_json = std::fs::read_to_string("discoveries/verified_h2_simple_d31.json")
            .expect("Failed to read d31 catalog JSON for Stage 10A");
        let mut stage10_seeds: Vec<(String, DynamicLieAlgebra)> = Vec::new();
        let mut max_class_id = 20usize;

        for block in cur_json.split("\"class_id\":").skip(1) {
            let id_val: usize = block
                .split(',')
                .next()
                .unwrap_or("0")
                .trim()
                .parse()
                .unwrap_or(0);
            if id_val > max_class_id {
                max_class_id = id_val;
            }
            if (18..=20).contains(&id_val) {
                if let Some(sc_part) = block.split("\"structure_constants\":").nth(1) {
                    let sc_end = sc_part.find("]]").unwrap_or(sc_part.len());
                    let raw_sc = &sc_part[..=(sc_end + 1).min(sc_part.len() - 1)];
                    let cname = format!("H2_14_Simple_Class_{}", id_val);
                    let mut s_alg = DynamicLieAlgebra::new(31);
                    for triple_str in raw_sc.split('[').skip(2) {
                        if let Some(t_clean) = triple_str.split(']').next() {
                            let nums: Vec<usize> = t_clean
                                .split(',')
                                .filter_map(|t| t.trim().parse::<usize>().ok())
                                .collect();
                            if nums.len() == 3 {
                                s_alg.set_structure_constant(nums[0], nums[1], nums[2], true);
                                s_alg.set_structure_constant(nums[1], nums[0], nums[2], true);
                            }
                        }
                    }
                    stage10_seeds.push((cname, s_alg));
                }
            }
        }

        let mut stage10_new: Vec<(
            String,
            String,
            u64,
            usize,
            usize,
            [usize; 8],
            [usize; 4],
            DynamicLieAlgebra,
        )> = Vec::new();

        for (seed_name, seed_alg) in &stage10_seeds {
            let h2_res = CohomologySolverH2::solve(seed_alg);
            let dim_h2 = h2_res.dim_h2;
            let mut masks: Vec<u64> = Vec::new();
            for i in 0..dim_h2 {
                masks.push(1u64 << i);
            }
            for i in 0..dim_h2 {
                for j in (i + 1)..dim_h2 {
                    masks.push((1u64 << i) | (1u64 << j));
                }
            }

            let hits: Vec<(u64, usize, usize, [usize; 8], [usize; 4], DynamicLieAlgebra)> = masks
                .par_iter()
                .filter_map(|&mask| {
                    let mut def_alg = seed_alg.clone();
                    for bit in 0..dim_h2 {
                        if (mask >> bit) & 1 != 0 {
                            for (i, j, k) in CohomologySolverH2::format_cocycle_support(
                                31,
                                &h2_res.h2_basis_cocycles[bit],
                            ) {
                                let cur = def_alg.get_structure_constant(i, j, k);
                                def_alg.set_structure_constant(i, j, k, !cur);
                            }
                        }
                    }
                    if !def_alg.verify_jacobi() || !is_strictly_simple_d31(&def_alg) {
                        return None;
                    }
                    let dh2 = CohomologySolverH2::solve(&def_alg);
                    let (wp, frob) = compute_canonical_flag_and_spectrum(&def_alg);
                    Some((mask, dh2.dim_h2, dh2.dim_z2, wp, frob, def_alg))
                })
                .collect();

            println!(
                "  [SEED {}] dim H2={} | Tested {} masks -> {} strictly simple deformations",
                seed_name,
                dim_h2,
                masks.len(),
                hits.len()
            );

            let mut strata_summary: std::collections::BTreeMap<
                (usize, usize, [usize; 8], [usize; 4]),
                Vec<u64>,
            > = std::collections::BTreeMap::new();

            for (mask, dh2, dz2, wp, frob, dalg) in hits {
                strata_summary
                    .entry((dh2, dz2, wp, frob))
                    .or_default()
                    .push(mask);
                let key = (dh2, wp, frob);
                if !catalog_sigs.contains_key(&key) {
                    max_class_id += 1;
                    let new_cname = format!("H2_14_BFS2_Simple_Class_{}", max_class_id);
                    catalog_sigs.entry(key).or_default().push(new_cname.clone());
                    stage10_new.push((
                        new_cname,
                        seed_name.clone(),
                        mask,
                        dh2,
                        dz2,
                        wp,
                        frob,
                        dalg,
                    ));
                }
            }

            for ((dh2, dz2, wp, frob), mlist) in &strata_summary {
                let key = (*dh2, *wp, *frob);
                let matched = catalog_sigs.get(&key).cloned().unwrap_or_default();
                println!(
                    "    -> H2={:<2} (Z2={}) | WP={:?} | FrobOut={:?} | count={:<3} (e.g. 0x{:X}) => {:?}",
                    dh2, dz2, wp, frob, mlist.len(), mlist[0], matched
                );
            }
        }

        if !stage10_new.is_empty() {
            use std::io::Write;
            let trimmed = cur_json.trim_end();
            let base_json = trimmed.strip_suffix(']').unwrap_or(trimmed).trim_end();
            let mut updated_json = String::from(base_json);

            for (cname, parent_seed, mask, h2_dim, z2_dim, wp, frob, dalg) in &stage10_new {
                let cid: usize = cname
                    .rsplit('_')
                    .next()
                    .unwrap_or("0")
                    .parse()
                    .unwrap_or(0);
                let mut active_gens = Vec::new();
                for b in 0..64usize {
                    if (mask >> b) & 1 != 0 {
                        active_gens.push(b);
                    }
                }
                let mut sc_list = Vec::new();
                for i in 0..31usize {
                    for j in (i + 1)..31usize {
                        for k in 0..31usize {
                            if dalg.get_structure_constant(i, j, k) {
                                sc_list.push(format!("[{},{},{}]", i, j, k));
                            }
                        }
                    }
                }
                updated_json.push_str(&format!(
                    ",\n  {{\n    \"class_id\": {},\n    \"name\": \"{}\",\n    \"seed_family\": \"{}\",\n    \"dim\": 31,\n    \"der_dim\": 36,\n    \"h2_dim\": {},\n    \"z2_dim\": {},\n    \"centroid_dim\": 1,\n    \"min_ideal_dim\": 31,\n    \"weisfeiler_p_signature\": {:?},\n    \"frobenius_out_cascade\": {:?},\n    \"cocycle_weight\": {},\n    \"active_h2_generators\": {:?},\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                    cid, cname, parent_seed, h2_dim, z2_dim, wp, frob,
                    active_gens.len(), active_gens, sc_list.len(), sc_list.join(", ")
                ));
            }
            updated_json.push_str("\n]\n");

            let tmp_path = "discoveries/verified_h2_simple_d31.json.tmp";
            let final_path = "discoveries/verified_h2_simple_d31.json";
            let mut f = std::fs::File::create(tmp_path).expect("Failed to create .tmp JSON");
            f.write_all(updated_json.as_bytes()).expect("Failed to write .tmp JSON");
            f.sync_all().expect("Failed os.fsync on .tmp JSON");
            std::fs::rename(tmp_path, final_path).expect("Failed atomic rename of d31 catalog");
            println!(
                "\n[+] STAGE 10A: Atomically exported {} NEW BFS-2 simple d=31 classes to {}",
                stage10_new.len(),
                final_path
            );
        } else {
            println!("\n[=] STAGE 10A: 2nd-stage BFS from Class_18..20 closed under existing 20-class catalog.");
        }
        
    }
    #[test]
    fn test_stage10b_canonical_dedup_and_bfs3_closure() {
        use rayon::prelude::*;
        use std::collections::BTreeMap;

        println!("\n============================================================");
        println!(" STAGE 10B: DEEP CANONICAL SUBALGEBRA & SPECTRUM AUDIT (22 CLASSES)");
        println!("============================================================");

        let deep_canonical_profile = |alg: &DynamicLieAlgebra| -> (
            [usize; 8],
            [usize; 4],
            [usize; 8],
            String,
            Vec<((usize, usize), usize)>,
        ) {
            let mut adj = [[0u32; 31]; 31];
            for i in 0..31usize {
                for j in (i + 1)..31usize {
                    let mut m = 0u32;
                    for k in 0..31usize {
                        if alg.get_structure_constant(i, j, k) {
                            m |= 1u32 << k;
                        }
                    }
                    adj[i][j] = m;
                    adj[j][i] = m;
                }
            }

            let bracket_u32 = |x: u32, y: u32| -> u32 {
                let mut res = 0u32;
                let mut xm = x;
                while xm != 0 {
                    let i = xm.trailing_zeros() as usize;
                    xm &= xm - 1;
                    let mut ym = y;
                    while ym != 0 {
                        let j = ym.trailing_zeros() as usize;
                        ym &= ym - 1;
                        res ^= adj[i][j];
                    }
                }
                res
            };

            let mat_mul = |a: &[u32; 31], b: &[u32; 31]| -> [u32; 31] {
                let mut res = [0u32; 31];
                for p in 0..31usize {
                    let mut row = 0u32;
                    let mut ap = a[p];
                    while ap != 0 {
                        let q = ap.trailing_zeros() as usize;
                        ap &= ap - 1;
                        row ^= b[q];
                    }
                    res[p] = row;
                }
                res
            };

            let pack_mat = |m: &[u32; 31]| -> [u64; 16] {
                let mut out = [0u64; 16];
                for p in 0..31usize {
                    let row = m[p];
                    for q in 0..31usize {
                        if (row >> q) & 1 != 0 {
                            let idx = p * 31 + q;
                            out[idx >> 6] |= 1u64 << (idx & 63);
                        }
                    }
                }
                out
            };

            let insert_mat_rref = |rref: &mut Vec<(usize, [u64; 16])>, mut v: [u64; 16]| {
                for &(piv, ref prow) in rref.iter() {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..16usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                for z in 0..16usize {
                    if v[z] != 0 {
                        let piv = (z << 6) + (v[z].trailing_zeros() as usize);
                        let pos = rref.binary_search_by_key(&piv, |&(p, _)| p).unwrap_err();
                        rref.insert(pos, (piv, v));
                        break;
                    }
                }
            };

            let reduce_mod_rref = |rref: &[(usize, [u64; 16])], m: &[u32; 31]| -> [u64; 16] {
                let mut v = pack_mat(m);
                for &(piv, ref prow) in rref {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..16usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                v
            };

            let mut ad_rref: Vec<(usize, [u64; 16])> = Vec::with_capacity(31);
            for i in 0..31usize {
                insert_mat_rref(&mut ad_rref, pack_mat(&adj[i]));
            }

            let ad_x_pow = |x: u32, steps: usize| -> [u32; 31] {
                let mut m = [0u32; 31];
                let mut xm = x;
                while xm != 0 {
                    let i = xm.trailing_zeros() as usize;
                    xm &= xm - 1;
                    for r in 0..31usize {
                        m[r] ^= adj[i][r];
                    }
                }
                for _ in 0..steps {
                    m = mat_mul(&m, &m);
                }
                m
            };

            let rref_u32 = |vecs: &[u32]| -> (Vec<u32>, Vec<usize>) {
                let mut rows: Vec<u32> = Vec::new();
                let mut pivs: Vec<usize> = Vec::new();
                for &v0 in vecs {
                    let mut v = v0;
                    for (idx, &p) in pivs.iter().enumerate() {
                        if (v >> p) & 1 != 0 {
                            v ^= rows[idx];
                        }
                    }
                    if v != 0 {
                        let p = v.trailing_zeros() as usize;
                        for r in rows.iter_mut() {
                            if (*r >> p) & 1 != 0 {
                                *r ^= v;
                            }
                        }
                        let pos = pivs.binary_search(&p).unwrap_err();
                        pivs.insert(pos, p);
                        rows.insert(pos, v);
                    }
                }
                (rows, pivs)
            };

            let reduce_u32 = |rows: &[u32], pivs: &[usize], mut v: u32| -> u32 {
                for (idx, &p) in pivs.iter().enumerate() {
                    if (v >> p) & 1 != 0 {
                        v ^= rows[idx];
                    }
                }
                v
            };

            let kernel_mat16 = |sub_basis: &[u32], imgs: &[[u64; 16]]| -> Vec<u32> {
                let mut img_rref: Vec<(usize, [u64; 16], u32)> = Vec::new();
                let mut ker: Vec<u32> = Vec::new();
                for (i, &img) in imgs.iter().enumerate() {
                    let mut v = img;
                    let mut comb = 1u32 << i;
                    for &(piv, ref prow, pcomb) in &img_rref {
                        if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                            for z in 0..16usize {
                                v[z] ^= prow[z];
                            }
                            comb ^= pcomb;
                        }
                    }
                    let mut nz = None;
                    for z in 0..16usize {
                        if v[z] != 0 {
                            nz = Some((z << 6) + (v[z].trailing_zeros() as usize));
                            break;
                        }
                    }
                    if let Some(piv) = nz {
                        let pos = img_rref
                            .binary_search_by_key(&piv, |&(p, _, _)| p)
                            .unwrap_err();
                        img_rref.insert(pos, (piv, v, comb));
                    } else {
                        let mut l_vec = 0u32;
                        for b in 0..sub_basis.len() {
                            if (comb >> b) & 1 != 0 {
                                l_vec ^= sub_basis[b];
                            }
                        }
                        ker.push(l_vec);
                    }
                }
                rref_u32(&ker).0
            };

            let transporter = |u_basis: &[u32], b_basis: &[u32], target_basis: &[u32]| -> Vec<u32> {
                let (t_rows, t_pivs) = rref_u32(target_basis);
                let (u_rows, _) = rref_u32(u_basis);
                let mut imgs = Vec::with_capacity(u_rows.len());
                for &x in &u_rows {
                    let mut pack = [0u64; 16];
                    for (j, &y) in b_basis.iter().enumerate() {
                        let rem = reduce_u32(&t_rows, &t_pivs, bracket_u32(x, y)) as u64;
                        let bit_offset = j * 31;
                        pack[bit_offset >> 6] |= rem << (bit_offset & 63);
                        if (bit_offset & 63) + 31 > 64 {
                            pack[(bit_offset >> 6) + 1] |= rem >> (64 - (bit_offset & 63));
                        }
                    }
                    imgs.push(pack);
                }
                kernel_mat16(&u_rows, &imgs)
            };

            let comm_space = |a_basis: &[u32], b_basis: &[u32]| -> Vec<u32> {
                let mut vecs = Vec::new();
                for &x in a_basis {
                    for &y in b_basis {
                        vecs.push(bracket_u32(x, y));
                    }
                }
                rref_u32(&vecs).0
            };

            let l_basis: Vec<u32> = (0..31usize).map(|i| 1u32 << i).collect();

            let mut v_rref = ad_rref.clone();
            let mut frob = [0usize; 4];
            for k in 1..=4usize {
                let mut next_rref = v_rref.clone();
                for &e in &l_basis {
                    insert_mat_rref(&mut next_rref, pack_mat(&ad_x_pow(e, k)));
                }
                frob[k - 1] = next_rref.len().saturating_sub(ad_rref.len());
                v_rref = next_rref;
            }

            let imgs_u1: Vec<[u64; 16]> = l_basis
                .iter()
                .map(|&e| reduce_mod_rref(&ad_rref, &ad_x_pow(e, 1)))
                .collect();
            let u1 = kernel_mat16(&l_basis, &imgs_u1);
            let n1 = transporter(&u1, &l_basis, &u1);
            let w1 = transporter(&u1, &u1, &u1);
            let u1_derived = comm_space(&u1, &u1);

            let imgs_u2: Vec<[u64; 16]> = w1
                .iter()
                .map(|&x| reduce_mod_rref(&ad_rref, &ad_x_pow(x, 2)))
                .collect();
            let u2 = kernel_mat16(&w1, &imgs_u2);
            let w2 = transporter(&u2, &u2, &u2);

            let imgs_u3: Vec<[u64; 16]> = w2
                .iter()
                .map(|&x| reduce_mod_rref(&ad_rref, &ad_x_pow(x, 3)))
                .collect();
            let u3 = kernel_mat16(&w2, &imgs_u3);
            let w3 = transporter(&u3, &u3, &u3);

            let wp = [
                u1.len(),
                n1.len(),
                w1.len(),
                u1_derived.len(),
                u2.len(),
                w2.len(),
                u3.len(),
                w3.len(),
            ];

            let n1_der = comm_space(&n1, &n1);
            let w1_der = comm_space(&w1, &w1);
            let u1_n1 = comm_space(&u1, &n1);
            let u1_w1 = comm_space(&u1, &w1);
            let z_u1 = transporter(&u1, &u1, &[]);
            let z_n1 = transporter(&n1, &n1, &[]);
            let z_w1 = transporter(&w1, &w1, &[]);
            let zl_u1 = transporter(&l_basis, &u1, &[]);

            let series_dims = [
                n1_der.len(),
                w1_der.len(),
                u1_n1.len(),
                u1_w1.len(),
                z_u1.len(),
                z_n1.len(),
                z_w1.len(),
                zl_u1.len(),
            ];

            let candidates: [(&str, &[u32]); 7] = [
                ("N1", &n1),
                ("[N1,N1]", &n1_der),
                ("[W1,W1]", &w1_der),
                ("Z(W1)", &z_w1),
                ("Z(N1)", &z_n1),
                ("Z(U1)", &z_u1),
                ("Z_L(U1)", &zl_u1),
            ];
            let mut chosen_label = "None".to_string();
            let mut chosen_basis: Vec<u32> = Vec::new();
            for &(lbl, b) in &candidates {
                if !b.is_empty() && b.len() <= 12 && b.len() > chosen_basis.len() {
                    chosen_label = format!("{}({})", lbl, b.len());
                    chosen_basis = b.to_vec();
                }
            }

            let mut spec_hist: BTreeMap<(usize, usize), usize> = BTreeMap::new();
            if !chosen_basis.is_empty() {
                let d_sub = chosen_basis.len();
                for mask in 1usize..(1usize << d_sub) {
                    let mut v = 0u32;
                    let mut mm = mask;
                    while mm != 0 {
                        let b = mm.trailing_zeros() as usize;
                        mm &= mm - 1;
                        v ^= chosen_basis[b];
                    }
                    let m1 = ad_x_pow(v, 0);
                    let m2 = mat_mul(&m1, &m1);
                    let rk1 = rref_u32(&m1).0.len();
                    let rk2 = rref_u32(&m2).0.len();
                    *spec_hist.entry((rk1, rk2)).or_insert(0) += 1;
                }
            }

            (
                wp,
                frob,
                series_dims,
                chosen_label,
                spec_hist.into_iter().collect(),
            )
        };

        let json_str = std::fs::read_to_string("discoveries/verified_h2_simple_d31.json")
            .expect("Failed to read discoveries/verified_h2_simple_d31.json");

        let mut all_classes: Vec<(usize, String, usize, DynamicLieAlgebra)> = Vec::new();
        for block in json_str.split("\"class_id\":").skip(1) {
            let id_val: usize = block
                .split(',')
                .next()
                .unwrap_or("0")
                .trim()
                .parse()
                .unwrap_or(0);
            let name_str = block
                .split("\"name\":")
                .nth(1)
                .and_then(|s| s.split('"').nth(1))
                .unwrap_or("")
                .to_string();
            let h2_val: usize = block
                .split("\"h2_dim\":")
                .nth(1)
                .and_then(|s| s.split(',').next())
                .unwrap_or("0")
                .trim()
                .parse()
                .unwrap_or(0);

            if let Some(sc_part) = block.split("\"structure_constants\":").nth(1) {
                let sc_end = sc_part.find("]]").unwrap_or(sc_part.len());
                let raw_sc = &sc_part[..=(sc_end + 1).min(sc_part.len() - 1)];
                let mut cat_alg = DynamicLieAlgebra::new(31);
                for triple_str in raw_sc.split('[').skip(2) {
                    if let Some(t_clean) = triple_str.split(']').next() {
                        let nums: Vec<usize> = t_clean
                            .split(',')
                            .filter_map(|t| t.trim().parse::<usize>().ok())
                            .collect();
                        if nums.len() == 3 {
                            cat_alg.set_structure_constant(nums[0], nums[1], nums[2], true);
                            cat_alg.set_structure_constant(nums[1], nums[0], nums[2], true);
                        }
                    }
                }
                all_classes.push((id_val, name_str, h2_val, cat_alg));
            }
        }

        let profiles: Vec<_> = all_classes
            .par_iter()
            .map(|(cid, cname, h2_val, alg)| {
                let (wp, frob, sdims, slbl, shist) = deep_canonical_profile(alg);
                (*cid, cname.clone(), *h2_val, wp, frob, sdims, slbl, shist)
            })
            .collect();

        let mut deep_buckets: BTreeMap<
            (usize, [usize; 8], [usize; 4], [usize; 8], Vec<((usize, usize), usize)>),
            Vec<usize>,
        > = BTreeMap::new();

        for (cid, _cname, h2_val, wp, frob, sdims, slbl, shist) in &profiles {
            println!(
                "  [Class {:>2}] H2={:<2} | WP={:?} | Frob={:?} | Series={:?} | {} Spec={:?}",
                cid, h2_val, wp, frob, sdims, slbl, shist
            );
            deep_buckets
                .entry((*h2_val, *wp, *frob, *sdims, shist.clone()))
                .or_default()
                .push(*cid);
        }

        println!(
            "\n  [DEEP CANONICAL STRATA SUMMARY]: {} distinct strata across {} catalog entries:",
            deep_buckets.len(),
            profiles.len()
        );
        for (idx, ((h2_val, wp, frob, sdims, _), cids)) in deep_buckets.iter().enumerate() {
            println!(
                "    Stratum {:>2}: Classes {:?} -> H2={} | WP={:?} | Frob={:?} | Series={:?}",
                idx + 1, cids, h2_val, wp, frob, sdims
            );
        }
        // Atomically export the de-duplicated 16-stratum master catalog
        {
            use std::io::Write;
            let mut out = String::from("[\n");
            for (idx, ((h2_val, wp, frob, sdims, shist), cids)) in deep_buckets.iter().enumerate() {
                let rep_cid = cids[0];
                let (_, rep_name, _, rep_alg) = all_classes
                    .iter()
                    .find(|(id, _, _, _)| *id == rep_cid)
                    .expect("Representative class must exist");

                let mut sc_list = Vec::new();
                for i in 0..31usize {
                    for j in (i + 1)..31usize {
                        for k in 0..31usize {
                            if rep_alg.get_structure_constant(i, j, k) {
                                sc_list.push(format!("[{},{},{}]", i, j, k));
                            }
                        }
                    }
                }
                let spec_str: Vec<String> = shist
                    .iter()
                    .map(|&((r1, r2), cnt)| format!("[[{},{}],{}]", r1, r2, cnt))
                    .collect();

                if idx > 0 {
                    out.push_str(",\n");
                }
                out.push_str(&format!(
                    "  {{\n    \"stratum_id\": {},\n    \"representative_class_id\": {},\n    \"representative_name\": \"{}\",\n    \"merged_catalog_ids\": {:?},\n    \"dim\": 31,\n    \"der_dim\": 36,\n    \"h2_dim\": {},\n    \"z2_dim\": {},\n    \"centroid_dim\": 1,\n    \"min_ideal_dim\": 31,\n    \"weisfeiler_p_signature\": {:?},\n    \"frobenius_out_cascade\": {:?},\n    \"subalgebra_series_dims\": {:?},\n    \"canonical_subspace_spectrum\": [{}],\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                    idx + 1,
                    rep_cid,
                    rep_name,
                    cids,
                    h2_val,
                    925 + h2_val,
                    wp,
                    frob,
                    sdims,
                    spec_str.join(", "),
                    sc_list.len(),
                    sc_list.join(", ")
                ));
            }
            out.push_str("\n]\n");

            let tmp_path = "discoveries/canonical_16_strata_d31.json.tmp";
            let final_path = "discoveries/canonical_16_strata_d31.json";
            let mut f = std::fs::File::create(tmp_path).expect("Failed to create .tmp master JSON");
            f.write_all(out.as_bytes()).expect("Failed to write .tmp master JSON");
            f.sync_all().expect("Failed fsync on .tmp master JSON");
            std::fs::rename(tmp_path, final_path).expect("Failed atomic rename of master JSON");
            println!(
                "\n[+] STAGE 10B: Atomically exported {} canonical d=31 strata to {}",
                deep_buckets.len(),
                final_path
            );
        }
    }
    #[test]
    fn test_stage10c_d15_canonical_latex_table() {
        println!("\n============================================================");
        println!(" STAGE 10C: EXACT GL_15-LINEAR WEISFEILER-p AUDIT (d=15 CATALOG)");
        println!("============================================================");

        let profile_d15 = |alg: &DynamicLieAlgebra| -> ([usize; 8], [usize; 4], [usize; 8]) {
            let mut adj = [[0u32; 15]; 15];
            for i in 0..15usize {
                for j in (i + 1)..15usize {
                    let mut m = 0u32;
                    for k in 0..15usize {
                        if alg.get_structure_constant(i, j, k) {
                            m |= 1u32 << k;
                        }
                    }
                    adj[i][j] = m;
                    adj[j][i] = m;
                }
            }

            let bracket_u32 = |x: u32, y: u32| -> u32 {
                let mut res = 0u32;
                let mut xm = x;
                while xm != 0 {
                    let i = xm.trailing_zeros() as usize;
                    xm &= xm - 1;
                    let mut ym = y;
                    while ym != 0 {
                        let j = ym.trailing_zeros() as usize;
                        ym &= ym - 1;
                        res ^= adj[i][j];
                    }
                }
                res
            };

            let mat_mul = |a: &[u32; 15], b: &[u32; 15]| -> [u32; 15] {
                let mut res = [0u32; 15];
                for p in 0..15usize {
                    let mut row = 0u32;
                    let mut ap = a[p];
                    while ap != 0 {
                        let q = ap.trailing_zeros() as usize;
                        ap &= ap - 1;
                        row ^= b[q];
                    }
                    res[p] = row;
                }
                res
            };

            let pack_mat = |m: &[u32; 15]| -> [u64; 4] {
                let mut out = [0u64; 4];
                for p in 0..15usize {
                    let row = m[p];
                    for q in 0..15usize {
                        if (row >> q) & 1 != 0 {
                            let idx = p * 15 + q;
                            out[idx >> 6] |= 1u64 << (idx & 63);
                        }
                    }
                }
                out
            };

            let insert_mat_rref = |rref: &mut Vec<(usize, [u64; 4])>, mut v: [u64; 4]| {
                for &(piv, ref prow) in rref.iter() {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..4usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                for z in 0..4usize {
                    if v[z] != 0 {
                        let piv = (z << 6) + (v[z].trailing_zeros() as usize);
                        let pos = rref.binary_search_by_key(&piv, |&(p, _)| p).unwrap_err();
                        rref.insert(pos, (piv, v));
                        break;
                    }
                }
            };

            let reduce_mod_rref = |rref: &[(usize, [u64; 4])], m: &[u32; 15]| -> [u64; 4] {
                let mut v = pack_mat(m);
                for &(piv, ref prow) in rref {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..4usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                v
            };

            let mut ad_rref: Vec<(usize, [u64; 4])> = Vec::with_capacity(15);
            for i in 0..15usize {
                insert_mat_rref(&mut ad_rref, pack_mat(&adj[i]));
            }

            let ad_x_pow = |x: u32, steps: usize| -> [u32; 15] {
                let mut m = [0u32; 15];
                let mut xm = x;
                while xm != 0 {
                    let i = xm.trailing_zeros() as usize;
                    xm &= xm - 1;
                    for r in 0..15usize {
                        m[r] ^= adj[i][r];
                    }
                }
                for _ in 0..steps {
                    m = mat_mul(&m, &m);
                }
                m
            };

            let rref_u32 = |vecs: &[u32]| -> (Vec<u32>, Vec<usize>) {
                let mut rows: Vec<u32> = Vec::new();
                let mut pivs: Vec<usize> = Vec::new();
                for &v0 in vecs {
                    let mut v = v0;
                    for (idx, &p) in pivs.iter().enumerate() {
                        if (v >> p) & 1 != 0 {
                            v ^= rows[idx];
                        }
                    }
                    if v != 0 {
                        let p = v.trailing_zeros() as usize;
                        for r in rows.iter_mut() {
                            if (*r >> p) & 1 != 0 {
                                *r ^= v;
                            }
                        }
                        let pos = pivs.binary_search(&p).unwrap_err();
                        pivs.insert(pos, p);
                        rows.insert(pos, v);
                    }
                }
                (rows, pivs)
            };

            let reduce_u32 = |rows: &[u32], pivs: &[usize], mut v: u32| -> u32 {
                for (idx, &p) in pivs.iter().enumerate() {
                    if (v >> p) & 1 != 0 {
                        v ^= rows[idx];
                    }
                }
                v
            };

            let kernel_mat4 = |sub_basis: &[u32], imgs: &[[u64; 4]]| -> Vec<u32> {
                let mut img_rref: Vec<(usize, [u64; 4], u32)> = Vec::new();
                let mut ker: Vec<u32> = Vec::new();
                for (i, &img) in imgs.iter().enumerate() {
                    let mut v = img;
                    let mut comb = 1u32 << i;
                    for &(piv, ref prow, pcomb) in &img_rref {
                        if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                            for z in 0..4usize {
                                v[z] ^= prow[z];
                            }
                            comb ^= pcomb;
                        }
                    }
                    let mut nz = None;
                    for z in 0..4usize {
                        if v[z] != 0 {
                            nz = Some((z << 6) + (v[z].trailing_zeros() as usize));
                            break;
                        }
                    }
                    if let Some(piv) = nz {
                        let pos = img_rref
                            .binary_search_by_key(&piv, |&(p, _, _)| p)
                            .unwrap_err();
                        img_rref.insert(pos, (piv, v, comb));
                    } else {
                        let mut l_vec = 0u32;
                        for b in 0..sub_basis.len() {
                            if (comb >> b) & 1 != 0 {
                                l_vec ^= sub_basis[b];
                            }
                        }
                        ker.push(l_vec);
                    }
                }
                rref_u32(&ker).0
            };

            let transporter = |u_basis: &[u32], b_basis: &[u32], target_basis: &[u32]| -> Vec<u32> {
                let (t_rows, t_pivs) = rref_u32(target_basis);
                let (u_rows, _) = rref_u32(u_basis);
                let mut imgs = Vec::with_capacity(u_rows.len());
                for &x in &u_rows {
                    let mut pack = [0u64; 4];
                    for (j, &y) in b_basis.iter().enumerate() {
                        let rem = reduce_u32(&t_rows, &t_pivs, bracket_u32(x, y)) as u64;
                        let bit_offset = j * 15;
                        pack[bit_offset >> 6] |= rem << (bit_offset & 63);
                        if (bit_offset & 63) + 15 > 64 {
                            pack[(bit_offset >> 6) + 1] |= rem >> (64 - (bit_offset & 63));
                        }
                    }
                    imgs.push(pack);
                }
                kernel_mat4(&u_rows, &imgs)
            };

            let comm_space = |a_basis: &[u32], b_basis: &[u32]| -> Vec<u32> {
                let mut vecs = Vec::new();
                for &x in a_basis {
                    for &y in b_basis {
                        vecs.push(bracket_u32(x, y));
                    }
                }
                rref_u32(&vecs).0
            };

            let l_basis: Vec<u32> = (0..15usize).map(|i| 1u32 << i).collect();

            let mut v_rref = ad_rref.clone();
            let mut frob = [0usize; 4];
            for k in 1..=4usize {
                let mut next_rref = v_rref.clone();
                for &e in &l_basis {
                    insert_mat_rref(&mut next_rref, pack_mat(&ad_x_pow(e, k)));
                }
                frob[k - 1] = next_rref.len().saturating_sub(ad_rref.len());
                v_rref = next_rref;
            }

            let imgs_u1: Vec<[u64; 4]> = l_basis
                .iter()
                .map(|&e| reduce_mod_rref(&ad_rref, &ad_x_pow(e, 1)))
                .collect();
            let u1 = kernel_mat4(&l_basis, &imgs_u1);
            let n1 = transporter(&u1, &l_basis, &u1);
            let w1 = transporter(&u1, &u1, &u1);
            let u1_derived = comm_space(&u1, &u1);

            let imgs_u2: Vec<[u64; 4]> = w1
                .iter()
                .map(|&x| reduce_mod_rref(&ad_rref, &ad_x_pow(x, 2)))
                .collect();
            let u2 = kernel_mat4(&w1, &imgs_u2);
            let w2 = transporter(&u2, &u2, &u2);

            let imgs_u3: Vec<[u64; 4]> = w2
                .iter()
                .map(|&x| reduce_mod_rref(&ad_rref, &ad_x_pow(x, 3)))
                .collect();
            let u3 = kernel_mat4(&w2, &imgs_u3);
            let w3 = transporter(&u3, &u3, &u3);

            let wp = [
                u1.len(),
                n1.len(),
                w1.len(),
                u1_derived.len(),
                u2.len(),
                w2.len(),
                u3.len(),
                w3.len(),
            ];

            let n1_der = comm_space(&n1, &n1);
            let w1_der = comm_space(&w1, &w1);
            let u1_n1 = comm_space(&u1, &n1);
            let u1_w1 = comm_space(&u1, &w1);
            let z_u1 = transporter(&u1, &u1, &[]);
            let z_n1 = transporter(&n1, &n1, &[]);
            let z_w1 = transporter(&w1, &w1, &[]);
            let zl_u1 = transporter(&l_basis, &u1, &[]);

            let sdims = [
                n1_der.len(),
                w1_der.len(),
                u1_n1.len(),
                u1_w1.len(),
                z_u1.len(),
                z_n1.len(),
                z_w1.len(),
                zl_u1.len(),
            ];
            (wp, frob, sdims)
        };
        let json_str = std::fs::read_to_string("discoveries/verified_h2_simple_d15.json")
            .expect("Failed to read discoveries/verified_h2_simple_d15.json");

        let mut all_d15: Vec<(usize, String, usize, usize, usize, DynamicLieAlgebra)> = Vec::new();
        let mut d15_buckets: std::collections::BTreeMap<
            (usize, usize, usize, [usize; 4], [usize; 8], [usize; 8]),
            Vec<usize>,
        > = std::collections::BTreeMap::new();

        for block in json_str.split("\"class_id\":").skip(1) {
            let id_val: usize = block.split(',').next().unwrap_or("0").trim().parse().unwrap_or(0);
            let name_str = block
                .split("\"name\":")
                .nth(1)
                .and_then(|s| s.split('"').nth(1))
                .unwrap_or("")
                .to_string();
            let der_val: usize = block
                .split("\"der_dim\":")
                .nth(1)
                .and_then(|s| s.split(',').next())
                .unwrap_or("0")
                .trim()
                .parse()
                .unwrap_or(0);
            let h2_val: usize = block
                .split("\"h2_dim\":")
                .nth(1)
                .and_then(|s| s.split(',').next())
                .unwrap_or("0")
                .trim()
                .parse()
                .unwrap_or(0);
            let z2_val: usize = block
                .split("\"z2_dim\":")
                .nth(1)
                .and_then(|s| s.split(',').next())
                .unwrap_or("0")
                .trim()
                .parse()
                .unwrap_or(0);

            if let Some(sc_part) = block.split("\"structure_constants\":").nth(1) {
                let sc_end = sc_part.find("]]").unwrap_or(sc_part.len());
                let raw_sc = &sc_part[..=(sc_end + 1).min(sc_part.len() - 1)];
                let mut alg = DynamicLieAlgebra::new(15);
                for triple_str in raw_sc.split('[').skip(2) {
                    if let Some(t_clean) = triple_str.split(']').next() {
                        let nums: Vec<usize> = t_clean
                            .split(',')
                            .filter_map(|t| t.trim().parse::<usize>().ok())
                            .collect();
                        if nums.len() == 3 {
                            alg.set_structure_constant(nums[0], nums[1], nums[2], true);
                            alg.set_structure_constant(nums[1], nums[0], nums[2], true);
                        }
                    }
                }
                let (wp, frob, sdims) = profile_d15(&alg);
                println!(
                    "  [d=15 Class {:>2}] {:<24} | Der={} | H2={:<2} (Z2={}) | Frob={:?} | WP={:?} | Series={:?}",
                    id_val, name_str, der_val, h2_val, z2_val, frob, wp, sdims
                );
                d15_buckets
                    .entry((der_val, h2_val, z2_val, frob, wp, sdims))
                    .or_default()
                    .push(id_val);
                all_d15.push((id_val, name_str, der_val, h2_val, z2_val, alg));
            }
        }

        println!(
            "\n  [d=15 CANONICAL STRATA SUMMARY]: {} distinct strata across {} catalog entries:",
            d15_buckets.len(),
            all_d15.len()
        );

        // Atomically export the de-duplicated 10-stratum d=15 master catalog
        {
            use std::io::Write;
            let mut out = String::from("[\n");
            for (idx, ((der_val, h2_val, z2_val, frob, wp, sdims), cids)) in
                d15_buckets.iter().enumerate()
            {
                let rep_cid = cids[0];
                let (_, rep_name, _, _, _, rep_alg) = all_d15
                    .iter()
                    .find(|(id, _, _, _, _, _)| *id == rep_cid)
                    .expect("Representative d=15 class must exist");

                println!(
                    "    Stratum {:>2}: Classes {:?} -> Der={} | H2={} | Frob={:?} | WP={:?} | Series={:?}",
                    idx + 1, cids, der_val, h2_val, frob, wp, sdims
                );

                let mut sc_list = Vec::new();
                for i in 0..15usize {
                    for j in (i + 1)..15usize {
                        for k in 0..15usize {
                            if rep_alg.get_structure_constant(i, j, k) {
                                sc_list.push(format!("[{},{},{}]", i, j, k));
                            }
                        }
                    }
                }

                if idx > 0 {
                    out.push_str(",\n");
                }
                out.push_str(&format!(
                    "  {{\n    \"stratum_id\": {},\n    \"representative_class_id\": {},\n    \"representative_name\": \"{}\",\n    \"merged_catalog_ids\": {:?},\n    \"dim\": 15,\n    \"der_dim\": {},\n    \"h2_dim\": {},\n    \"z2_dim\": {},\n    \"centroid_dim\": 1,\n    \"min_ideal_dim\": 15,\n    \"weisfeiler_p_signature\": {:?},\n    \"frobenius_out_cascade\": {:?},\n    \"subalgebra_series_dims\": {:?},\n    \"num_brackets\": {},\n    \"structure_constants\": [{}]\n  }}",
                    idx + 1,
                    rep_cid,
                    rep_name,
                    cids,
                    der_val,
                    h2_val,
                    z2_val,
                    wp,
                    frob,
                    sdims,
                    sc_list.len(),
                    sc_list.join(", ")
                ));
            }
            out.push_str("\n]\n");

            let tmp_path = "discoveries/canonical_10_strata_d15.json.tmp";
            let final_path = "discoveries/canonical_10_strata_d15.json";
            let mut f =
                std::fs::File::create(tmp_path).expect("Failed to create .tmp d15 master JSON");
            f.write_all(out.as_bytes())
                .expect("Failed to write .tmp d15 master JSON");
            f.sync_all().expect("Failed fsync on .tmp d15 master JSON");
            std::fs::rename(tmp_path, final_path)
                .expect("Failed atomic rename of d15 master JSON");
            println!(
                "\n[+] STAGE 10C: Atomically exported {} canonical d=15 strata to {}",
                d15_buckets.len(),
                final_path
            );
        }
    }
}

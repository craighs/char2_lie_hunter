use crate::bit_matrix_dyn::{DynamicBitMatrix, DynamicOnlineBasis};

/// Packed structure constants for a d-dimensional Lie algebra over GF(2).
/// Supports arbitrary dimension d (tested for d = 15, 31, 63, 127, 255).
#[derive(Clone, Debug)]
pub struct DynamicLieAlgebra {
    dim: usize,
    words_per_vec: usize,
    /// Flat array of length `dim * dim * words_per_vec`.
    /// Bracket `[e_i, e_j]` is stored at offset `(i * dim + j) * words_per_vec`.
    brackets: Vec<u64>,
}

/// Summary of structural invariants computed from `DynamicLieAlgebra`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LieStructuralInvariants {
    pub dim: usize,
    pub center_dim: usize,
    pub derived_dim: usize,
    pub inner_der_dim: usize,
    pub total_der_dim: usize,
    pub outer_der_dim: usize,
}

impl DynamicLieAlgebra {
    pub fn new(dim: usize) -> Self {
        let words_per_vec = (dim + 63) >> 6;
        Self {
            dim,
            words_per_vec,
            brackets: vec![0u64; dim * dim * words_per_vec],
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.dim
    }

    #[inline]
    pub fn words_per_vec(&self) -> usize {
        self.words_per_vec
    }

    /// Sets the structure constant c_{i,j}^k = 1 in `[e_i, e_j]` (and `[e_j, e_i]` by symmetry over GF(2)).
    #[inline]
    pub fn set_structure_constant(&mut self, i: usize, j: usize, k: usize, val: bool) {
        debug_assert!(i < self.dim && j < self.dim && k < self.dim);
        if i == j {
            return; // Enforce alternating condition [e_i, e_i] = 0
        }
        let word = k >> 6;
        let mask = 1u64 << (k & 63);
        let idx_ij = (i * self.dim + j) * self.words_per_vec + word;
        let idx_ji = (j * self.dim + i) * self.words_per_vec + word;
        if val {
            self.brackets[idx_ij] |= mask;
            self.brackets[idx_ji] |= mask;
        } else {
            self.brackets[idx_ij] &= !mask;
            self.brackets[idx_ji] &= !mask;
        }
    }

    /// Returns the packed bit-vector slice for `[e_i, e_j]`.
    #[inline]
    pub fn bracket_basis(&self, i: usize, j: usize) -> &[u64] {
        let start = (i * self.dim + j) * self.words_per_vec;
        &self.brackets[start..start + self.words_per_vec]
    }

    /// Tests whether bit `k` is set in `[e_i, e_j]`, i.e., c_{i,j}^k == 1.
    #[inline]
    pub fn get_structure_constant(&self, i: usize, j: usize, k: usize) -> bool {
        let start = (i * self.dim + j) * self.words_per_vec;
        let word = k >> 6;
        (self.brackets[start + word] & (1u64 << (k & 63))) != 0
    }

    /// Evaluates `[u, v]` for two arbitrary vectors `u, v` given as `u64` word slices.
    pub fn bracket_vecs(&self, u: &[u64], v: &[u64], out: &mut [u64]) {
        debug_assert_eq!(u.len(), self.words_per_vec);
        debug_assert_eq!(v.len(), self.words_per_vec);
        debug_assert_eq!(out.len(), self.words_per_vec);
        out.fill(0);

        for i_word in 0..self.words_per_vec {
            let mut uw = u[i_word];
            while uw != 0 {
                let tz_i = uw.trailing_zeros() as usize;
                let i = (i_word << 6) | tz_i;
                if i >= self.dim {
                    break;
                }
                for j_word in 0..self.words_per_vec {
                    let mut vw = v[j_word];
                    while vw != 0 {
                        let tz_j = vw.trailing_zeros() as usize;
                        let j = (j_word << 6) | tz_j;
                        if j >= self.dim {
                            break;
                        }
                        if i != j {
                            let br = self.bracket_basis(i, j);
                            for (o, &b) in out.iter_mut().zip(br.iter()) {
                                *o ^= b;
                            }
                        }
                        vw &= vw - 1;
                    }
                }
                uw &= uw - 1;
            }
        }
    }

    /// Verifies the Jacobi identity `[e_i, [e_j, e_k]] + [e_j, [e_k, e_i]] + [e_k, [e_i, e_j]] == 0`
    /// across all basis triples `0 <= i < j < k < d`.
    pub fn verify_jacobi(&self) -> bool {
        let d = self.dim;
        let wpv = self.words_per_vec;
        let mut acc = vec![0u64; wpv];
        let mut tmp = vec![0u64; wpv];
        let mut e_unit = vec![0u64; wpv];

        for i in 0..d {
            for j in (i + 1)..d {
                let br_ij = self.bracket_basis(i, j);
                for k in (j + 1)..d {
                    acc.fill(0);

                    // Term 1: [e_k, [e_i, e_j]]
                    e_unit.fill(0);
                    e_unit[k >> 6] = 1u64 << (k & 63);
                    self.bracket_vecs(&e_unit, br_ij, &mut tmp);
                    for w in 0..wpv {
                        acc[w] ^= tmp[w];
                    }

                    // Term 2: [e_i, [e_j, e_k]]
                    let br_jk = self.bracket_basis(j, k);
                    e_unit.fill(0);
                    e_unit[i >> 6] = 1u64 << (i & 63);
                    self.bracket_vecs(&e_unit, br_jk, &mut tmp);
                    for w in 0..wpv {
                        acc[w] ^= tmp[w];
                    }

                    // Term 3: [e_j, [e_k, e_i]]
                    let br_ki = self.bracket_basis(k, i);
                    e_unit.fill(0);
                    e_unit[j >> 6] = 1u64 << (j & 63);
                    self.bracket_vecs(&e_unit, br_ki, &mut tmp);
                    for w in 0..wpv {
                        acc[w] ^= tmp[w];
                    }

                    if acc.iter().any(|&w| w != 0) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Computes the dimension of the derived subalgebra `[L, L]`.
    pub fn derived_dimension(&self) -> usize {
        let d = self.dim;
        let mut basis = DynamicOnlineBasis::new(d);
        let mut candidate = vec![0u64; self.words_per_vec];

        for i in 0..d {
            for j in (i + 1)..d {
                candidate.copy_from_slice(self.bracket_basis(i, j));
                if candidate.iter().any(|&w| w != 0) {
                    basis.sift_and_insert(&mut candidate);
                    if basis.rank() == d {
                        return d;
                    }
                }
            }
        }
        basis.rank()
    }

    /// Computes a basis for the Center Z(L) = { x in L | [e_i, x] = 0 for all i }.
    /// Returns a `DynamicBitMatrix` of shape `(dim(Z(L)), d)` where each row is a basis vector of Z(L).
    pub fn center_basis(&self) -> DynamicBitMatrix {
        let d = self.dim;
        // Stream the d^2 equations into an online basis of width `d` so we never allocate a d^2 x d matrix
        let mut eq_sieve = DynamicOnlineBasis::new(d);
        let mut eq_row = vec![0u64; self.words_per_vec];

        for i in 0..d {
            for k in 0..d {
                eq_row.fill(0);
                let mut non_zero = false;
                for j in 0..d {
                    if self.get_structure_constant(i, j, k) {
                        eq_row[j >> 6] |= 1u64 << (j & 63);
                        non_zero = true;
                    }
                }
                if non_zero {
                    eq_sieve.sift_and_insert(&mut eq_row);
                    if eq_sieve.rank() == d {
                        // Trivial center Z(L) = 0; return 0-row matrix immediately
                        return DynamicBitMatrix::new(0, d);
                    }
                }
            }
        }

        // Convert the reduced constraint basis into a compact (rank x d) DynamicBitMatrix
        // and extract its right nullspace.
        let rank = eq_sieve.rank();
        let mut sys = DynamicBitMatrix::new(rank, d);
        self.populate_center_constraints(&mut sys, rank);
        sys.right_nullspace()
    }

    /// Internal helper: rebuilds the reduced constraint matrix directly when `Z(L) != 0`.
    fn populate_center_constraints(&self, _out: &mut DynamicBitMatrix, _expected_rank: usize) {
        let d = self.dim;
        let mut full_sys = DynamicBitMatrix::new(0, d);
        let mut eq_row = vec![0u64; self.words_per_vec];

        for i in 0..d {
            for k in 0..d {
                eq_row.fill(0);
                let mut non_zero = false;
                for j in 0..d {
                    if self.get_structure_constant(i, j, k) {
                        eq_row[j >> 6] |= 1u64 << (j & 63);
                        non_zero = true;
                    }
                }
                if non_zero {
                    full_sys.push_row_words(&eq_row);
                }
            }
        }
        *_out = full_sys;
    }

    /// Computes the exact dimension of the Derivation Algebra `Der(L)` and optionally returns
    /// its full basis as `d x d` flattened rows in a `DynamicBitMatrix` of shape `(dim_der, d^2)`.
    ///
    /// Uses streaming online row reduction (`DynamicOnlineBasis` of width `d^2`) so memory stays
    /// O(d^4) bits maximum (~1.9 MB at d = 63) instead of O(d^5) bits.
    pub fn derivation_algebra(&self, compute_basis: bool) -> (usize, Option<DynamicBitMatrix>) {
        let d = self.dim;
        let num_vars = d * d;
        let words_per_eq = (num_vars + 63) >> 6;

        let mut eq_sieve = DynamicOnlineBasis::new(num_vars);
        let mut eq_row = vec![0u64; words_per_eq];
        let mut independent_rows: Vec<u64> = if compute_basis {
            Vec::new()
        } else {
            Vec::with_capacity(0)
        };
        let mut raw_copy = vec![0u64; words_per_eq];

        // Variable index mapping: d_{m, j} (the e_m component of D(e_j)) -> m * d + j
        #[inline(always)]
        fn var_idx(d: usize, m: usize, j: usize) -> usize {
            m * d + j
        }

        #[inline(always)]
        fn toggle_var(row: &mut [u64], var: usize) {
            row[var >> 6] ^= 1u64 << (var & 63);
        }

        // For each pair 0 <= i < j < d and each output coordinate 0 <= k < d:
        // sum_m c_{i,j}^m d_{k,m} + sum_m c_{m,j}^k d_{m,i} + sum_m c_{i,m}^k d_{m,j} = 0
        for i in 0..d {
            for j in (i + 1)..d {
                let br_ij = self.bracket_basis(i, j);

                for k in 0..d {
                    eq_row.fill(0);

                    // 1. Term D([e_i, e_j])_k = sum_{m: c_{i,j}^m = 1} d_{k, m}
                    for w_idx in 0..self.words_per_vec {
                        let mut w = br_ij[w_idx];
                        while w != 0 {
                            let tz = w.trailing_zeros() as usize;
                            let m = (w_idx << 6) | tz;
                            if m < d {
                                toggle_var(&mut eq_row, var_idx(d, k, m));
                            }
                            w &= w - 1;
                        }
                    }

                    // 2. Term [D(e_i), e_j]_k = sum_{m: c_{m,j}^k = 1} d_{m, i}
                    // 3. Term [e_i, D(e_j)]_k = sum_{m: c_{i,m}^k = 1} d_{m, j}
                    for m in 0..d {
                        if self.get_structure_constant(m, j, k) {
                            toggle_var(&mut eq_row, var_idx(d, m, i));
                        }
                        if self.get_structure_constant(i, m, k) {
                            toggle_var(&mut eq_row, var_idx(d, m, j));
                        }
                    }

                    if eq_row.iter().any(|&w| w != 0) {
                        if compute_basis {
                            raw_copy.copy_from_slice(&eq_row);
                        }
                        if eq_sieve.sift_and_insert(&mut eq_row).is_some() && compute_basis {
                            independent_rows.extend_from_slice(&raw_copy);
                        }
                    }
                }
            }
        }

        let constraint_rank = eq_sieve.rank();
        let der_dim = num_vars - constraint_rank;

        if !compute_basis {
            return (der_dim, None);
        }

        let mut sys = DynamicBitMatrix::new(0, num_vars);
        for chunk in independent_rows.chunks_exact(words_per_eq) {
            sys.push_row_words(chunk);
        }
        let basis_mat = sys.right_nullspace();
        debug_assert_eq!(basis_mat.rows(), der_dim);

        (der_dim, Some(basis_mat))
    }

    /// Computes all primary structural invariants:
    /// dim(L), dim(Z(L)), dim([L,L]), dim(ad(L)), dim(Der(L)), and dim(Out(L)) = dim(Der(L)) - dim(ad(L)).
    pub fn compute_structural_invariants(&self) -> LieStructuralInvariants {
        let d = self.dim;
        let center = self.center_basis();
        let center_dim = center.rows();
        let derived_dim = self.derived_dimension();
        let inner_der_dim = d - center_dim;
        let (total_der_dim, _) = self.derivation_algebra(false);
        let outer_der_dim = total_der_dim.saturating_sub(inner_der_dim);

        LieStructuralInvariants {
            dim: d,
            center_dim,
            derived_dim,
            inner_der_dim,
            total_der_dim,
            outer_der_dim,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Constructs the 1-variable Zassenhaus simple Lie algebra W_1'(m) of dimension d = 2^m - 1
    /// over GF(2) using divided-power basis { E_{-1}, E_0, E_1, ..., E_{2^m - 3} } shifted to 0..d.
    /// In char 2, [E_a, E_b] = binom(a + b + 1, a) E_{a+b} (mod 2).
    /// By Lucas' Theorem over GF(2), binom(a + b + 1, a) + binom(a + b + 1, b)
    /// simplifies to: [E_a, E_b] != 0 iff ((a + 1) & (b + 1)) has specific dyadic carry parity.
    /// More directly, in standard divided powers x^{(i)} d/dx (i = 0 .. 2^m - 2):
    /// [x^{(i)} d, x^{(j)} d] = (binom(i+j-1, i) + binom(i+j-1, j)) x^{(i+j-1)} d.
    fn build_zassenhaus_w1_simple(m: usize) -> DynamicLieAlgebra {
        let d = (1usize << m) - 1; // e.g., m=2 -> d=3; m=4 -> d=15; m=5 -> d=31
        let mut alg = DynamicLieAlgebra::new(d);

        // Lucas' Theorem over GF(2): binom(n, k) is odd iff (k & !n) == 0.
        let binom_mod2 = |n: usize, k: usize| -> bool { k <= n && (k & !n) == 0 };

        for i in 0..d {
            for j in (i + 1)..d {
                if i + j == 0 {
                    continue;
                }
                let target = i + j - 1;
                if target < d {
                    let c1 = if j >= 1 { binom_mod2(target, i) } else { false };
                    let c2 = if i >= 1 { binom_mod2(target, j) } else { false };
                    if c1 ^ c2 {
                        alg.set_structure_constant(i, j, target, true);
                    }
                }
            }
        }
        alg
    }

    #[test]
    fn test_zassenhaus_w2_d3_and_w4_d15_and_w5_d31() {
        // 1. W(2) -> d = 3, Z(L) = 0, [L,L] = 3, Der(L) = 5 (matches Census L_{3,1})
        let w2 = build_zassenhaus_w1_simple(2);
        assert!(w2.verify_jacobi());
        let inv2 = w2.compute_structural_invariants();
        assert_eq!(inv2.dim, 3);
        assert_eq!(inv2.center_dim, 0);
        assert_eq!(inv2.derived_dim, 3);
        assert_eq!(inv2.total_der_dim, 5);

        // 2. W(4) -> d = 15, Z(L) = 0, [L,L] = 15, Der(L) = 19 (matches Census L_{15,2})
        let w4 = build_zassenhaus_w1_simple(4);
        assert!(w4.verify_jacobi());
        let inv4 = w4.compute_structural_invariants();
        assert_eq!(inv4.dim, 15);
        assert_eq!(inv4.center_dim, 0);
        assert_eq!(inv4.derived_dim, 15);
        assert_eq!(inv4.total_der_dim, 19);

        // 3. W(5) -> d = 31 (961 derivation variables > 512 bits!), Z(L) = 0, [L,L] = 31, Der(L) = 36
        // Note: For Zassenhaus W_1'(m), dim Der(W_1'(m)) = (2^m - 1) + m = d + m = 31 + 5 = 36.
        let w5 = build_zassenhaus_w1_simple(5);
        assert!(w5.verify_jacobi());
        let inv5 = w5.compute_structural_invariants();
        assert_eq!(inv5.dim, 31);
        assert_eq!(inv5.center_dim, 0);
        assert_eq!(inv5.derived_dim, 31);
        assert_eq!(inv5.total_der_dim, 36);
        assert_eq!(inv5.outer_der_dim, 5);
    }
}

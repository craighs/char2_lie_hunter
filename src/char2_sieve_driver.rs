use crate::bit_matrix_dyn::DynamicOnlineBasis;
use crate::lie_invariants_dyn::DynamicLieAlgebra;

/// Extracts an intrinsic `k`-dimensional subalgebra from an `N`-dimensional ambient `DynamicLieAlgebra`,
/// given `k` linearly independent basis vectors in ambient coordinates (`subspace_basis` of shape `k x N`).
/// Also supports quotienting out an `r`-dimensional ideal `I subset B` in a single pass!
pub fn restrict_and_quotient_subalgebra(
    ambient: &DynamicLieAlgebra,
    subspace_basis: &[Vec<u64>],
    ideal_basis: &[Vec<u64>],
) -> Option<DynamicLieAlgebra> {
    let n_amb = ambient.dim();
    let wpv_amb = ambient.words_per_vec();
    let k_sub = subspace_basis.len();
    let r_ideal = ideal_basis.len();

    if k_sub <= r_ideal {
        return None;
    }

    // Build an online basis starting with the ideal I (first `r_ideal` pivots),
    // then extend with the complement basis elements from `subspace_basis`.
    let mut quotient_sieve = DynamicOnlineBasis::new(n_amb);
    for ideal_vec in ideal_basis {
        let mut v = ideal_vec.clone();
        quotient_sieve.sift_and_insert(&mut v);
    }
    let actual_ideal_rank = quotient_sieve.rank();

    let mut coset_reps: Vec<Vec<u64>> = Vec::with_capacity(k_sub - actual_ideal_rank);
    let mut pivot_cols: Vec<usize> = Vec::with_capacity(k_sub - actual_ideal_rank);

    for sub_vec in subspace_basis {
        let mut v = sub_vec.clone();
        if let Some(p_col) = quotient_sieve.sift_and_insert(&mut v) {
            coset_reps.push(sub_vec.clone());
            pivot_cols.push(p_col);
        }
    }

    let d_target = coset_reps.len();
    if d_target == 0 {
        return None;
    }

    // Build the projection matrix: we need to express any ambient vector z in `subspace_basis`
    // as a linear combination of `ideal_basis ++ coset_reps`.
    // Assemble matrix M of shape `(actual_ideal_rank + d_target) x n_amb` whose rows are the basis vectors,
    // and solve `c * M = z` by putting M^T (augmented with z^T) or using a direct coordinate solver.
    let total_basis_len = ideal_basis.len() + d_target;
    let mut all_basis: Vec<Vec<u64>> = Vec::with_capacity(total_basis_len);
    for iv in ideal_basis {
        all_basis.push(iv.clone());
    }
    for cr in &coset_reps {
        all_basis.push(cr.clone());
    }

    // Precompute upper-triangular/RREF decomposition of `all_basis` along with transformation matrix T
    // so that for any ambient vector `z` in the span, we can extract its coordinates in `all_basis` in O(k * wpv_amb) time.
    let wpv_trans = (total_basis_len + 63) >> 6;
    let mut rref_vecs: Vec<Vec<u64>> = Vec::with_capacity(total_basis_len);
    let mut rref_trans: Vec<Vec<u64>> = Vec::with_capacity(total_basis_len);
    let mut rref_pivots: Vec<usize> = Vec::with_capacity(total_basis_len);

    for (idx, b_vec) in all_basis.iter().enumerate() {
        let mut cand = b_vec.clone();
        let mut comb = vec![0u64; wpv_trans];
        comb[idx >> 6] = 1u64 << (idx & 63);

        for (step, &p_col) in rref_pivots.iter().enumerate() {
            if (cand[p_col >> 6] & (1u64 << (p_col & 63))) != 0 {
                for (c, &rv) in cand.iter_mut().zip(rref_vecs[step].iter()) {
                    *c ^= rv;
                }
                for (t, &rt) in comb.iter_mut().zip(rref_trans[step].iter()) {
                    *t ^= rt;
                }
            }
        }

        // Find first non-zero bit in `cand`
        let mut found_pivot = None;
        for (w_idx, &w) in cand.iter().enumerate() {
            if w != 0 {
                let p = (w_idx << 6) | (w.trailing_zeros() as usize);
                if p < n_amb {
                    found_pivot = Some(p);
                    break;
                }
            }
        }

        if let Some(new_p) = found_pivot {
            // Back-eliminate `new_p` from earlier `rref_vecs`
            for step in 0..rref_vecs.len() {
                if (rref_vecs[step][new_p >> 6] & (1u64 << (new_p & 63))) != 0 {
                    for (c, &cv) in rref_vecs[step].iter_mut().zip(cand.iter()) {
                        *c ^= cv;
                    }
                    for (t, &tv) in rref_trans[step].iter_mut().zip(comb.iter()) {
                        *t ^= tv;
                    }
                }
            }
            rref_vecs.push(cand);
            rref_trans.push(comb);
            rref_pivots.push(new_p);
        }
    }

    let mut result_alg = DynamicLieAlgebra::new(d_target);
    let mut bracket_amb = vec![0u64; wpv_amb];
    let mut rem_amb = vec![0u64; wpv_amb];
    let mut coords = vec![0u64; wpv_trans];

    let ideal_offset = ideal_basis.len();

    for i in 0..d_target {
        for j in (i + 1)..d_target {
            ambient.bracket_vecs(&coset_reps[i], &coset_reps[j], &mut bracket_amb);
            if bracket_amb.iter().all(|&w| w == 0) {
                continue;
            }

            rem_amb.copy_from_slice(&bracket_amb);
            coords.fill(0);

            for (step, &p_col) in rref_pivots.iter().enumerate() {
                if (rem_amb[p_col >> 6] & (1u64 << (p_col & 63))) != 0 {
                    for (r, &rv) in rem_amb.iter_mut().zip(rref_vecs[step].iter()) {
                        *r ^= rv;
                    }
                    for (c, &rt) in coords.iter_mut().zip(rref_trans[step].iter()) {
                        *c ^= rt;
                    }
                }
            }

            // If `rem_amb` is not zero, the subspace is not closed under the Lie bracket!
            if rem_amb.iter().any(|&w| w != 0) {
                return None;
            }

            // Populate coordinates in the quotient basis `0..d_target` (skipping `0..ideal_offset`)
            for k in 0..d_target {
                let orig_idx = ideal_offset + k;
                if (coords[orig_idx >> 6] & (1u64 << (orig_idx & 63))) != 0 {
                    result_alg.set_structure_constant(i, j, k, true);
                }
            }
        }
    }

    Some(result_alg)
}

/// Computes the derived core `B' = [B, B]` of an ambient algebra `ambient` and quotients out its
/// center `Z(B')`, returning `(B' / Z(B'))` as a standalone `DynamicLieAlgebra`.
pub fn extract_simple_core_from_ambient(ambient: &DynamicLieAlgebra) -> Option<DynamicLieAlgebra> {
    let n_amb = ambient.dim();
    let wpv = ambient.words_per_vec();

    // 1. Collect basis of derived subalgebra B^{(1)} = [ambient, ambient]
    let mut sieve = DynamicOnlineBasis::new(n_amb);
    let mut derived_basis: Vec<Vec<u64>> = Vec::new();
    let mut cand = vec![0u64; wpv];

    for i in 0..n_amb {
        for j in (i + 1)..n_amb {
            let br = ambient.bracket_basis(i, j);
            if br.iter().any(|&w| w != 0) {
                cand.copy_from_slice(br);
                if sieve.sift_and_insert(&mut cand).is_some() {
                    derived_basis.push(br.to_vec());
                }
            }
        }
    }

    if derived_basis.is_empty() {
        return None;
    }

    let derived_alg = restrict_and_quotient_subalgebra(ambient, &derived_basis, &[])?;

    // 2. Check if `derived_alg` has a non-trivial center Z(B^{(1)}); if so, quotient it out
    let center_mat = derived_alg.center_basis();
    if center_mat.rows() == 0 {
        return Some(derived_alg);
    }

    let d_der = derived_alg.dim();
    let wpv_der = derived_alg.words_per_vec();
    let full_der_basis: Vec<Vec<u64>> = (0..d_der)
        .map(|i| {
            let mut v = vec![0u64; wpv_der];
            v[i >> 6] = 1u64 << (i & 63);
            v
        })
        .collect();

    let center_vecs: Vec<Vec<u64>> = (0..center_mat.rows())
        .map(|r| center_mat.row_slice(r).to_vec())
        .collect();

    restrict_and_quotient_subalgebra(&derived_alg, &full_der_basis, &center_vecs)
}

/// Constructs the full n-variable Jacobson-Witt Lie algebra W(n; m_1, ..., m_n) over GF(2)
/// of dimension `n * 2^{m_1 + ... + m_n}`.
/// Basis elements are indexed by `(var_idx in 0..n, monomial_mask in 0..2^M)` where `M = sum(m_i)`.
pub fn build_jacobson_witt_ambient(m_tuple: &[usize]) -> DynamicLieAlgebra {
    let n = m_tuple.len();
    let total_m: usize = m_tuple.iter().sum();
    let num_monomials = 1usize << total_m;
    let dim = n * num_monomials;
    let mut alg = DynamicLieAlgebra::new(dim);

    // Precompute bit-shifts for each variable's exponent a_r in `0..(1 << m_r)`
    let mut shifts = vec![0usize; n];
    let mut acc = 0;
    for r in 0..n {
        shifts[r] = acc;
        acc += m_tuple[r];
    }

    let unpack_exponents = |mono: usize, out: &mut [usize]| {
        for r in 0..n {
            let mask = (1usize << m_tuple[r]) - 1;
            out[r] = (mono >> shifts[r]) & mask;
        }
    };

    let pack_exponents = |exps: &[usize]| -> Option<usize> {
        let mut mono = 0usize;
        for r in 0..n {
            if exps[r] >= (1usize << m_tuple[r]) {
                return None;
            }
            mono |= exps[r] << shifts[r];
        }
        Some(mono)
    };

    // Lucas' Theorem over GF(2): binom(a + b, a) == 1 (mod 2) iff (a & b) == 0.
    let binom_sum_mod2 = |a: usize, b: usize| -> bool { (a & b) == 0 };

    let mut exp_a = vec![0usize; n];
    let mut exp_b = vec![0usize; n];
    let mut exp_c = vec![0usize; n];

    // Basis index: basis_idx(r, mono) = r * num_monomials + mono, representing x^{(a)} \partial_r
    for r in 0..n {
        for mono_a in 0..num_monomials {
            unpack_exponents(mono_a, &mut exp_a);
            let idx_1 = r * num_monomials + mono_a;

            for s in 0..n {
                for mono_b in 0..num_monomials {
                    let idx_2 = s * num_monomials + mono_b;
                    if idx_1 >= idx_2 {
                        continue;
                    }
                    unpack_exponents(mono_b, &mut exp_b);

                    // Term 1: x^{(a)} \partial_r (x^{(b)}) \partial_s
                    // Requires exp_b[r] >= 1. Resulting exponent is exp_a + exp_b - e_r.
                    if exp_b[r] >= 1 {
                        let mut valid = true;
                        for v in 0..n {
                            let b_v = if v == r { exp_b[v] - 1 } else { exp_b[v] };
                            if !binom_sum_mod2(exp_a[v], b_v) {
                                valid = false;
                                break;
                            }
                            exp_c[v] = exp_a[v] + b_v;
                        }
                        if valid {
                            if let Some(mono_c) = pack_exponents(&exp_c) {
                                let target = s * num_monomials + mono_c;
                                let cur = alg.get_structure_constant(idx_1, idx_2, target);
                                alg.set_structure_constant(idx_1, idx_2, target, !cur);
                            }
                        }
                    }

                    // Term 2: x^{(b)} \partial_s (x^{(a)}) \partial_r
                    // Requires exp_a[s] >= 1. Resulting exponent is exp_a + exp_b - e_s.
                    if exp_a[s] >= 1 {
                        let mut valid = true;
                        for v in 0..n {
                            let a_v = if v == s { exp_a[v] - 1 } else { exp_a[v] };
                            if !binom_sum_mod2(a_v, exp_b[v]) {
                                valid = false;
                                break;
                            }
                            exp_c[v] = a_v + exp_b[v];
                        }
                        if valid {
                            if let Some(mono_c) = pack_exponents(&exp_c) {
                                let target = r * num_monomials + mono_c;
                                let cur = alg.get_structure_constant(idx_1, idx_2, target);
                                alg.set_structure_constant(idx_1, idx_2, target, !cur);
                            }
                        }
                    }
                }
            }
        }
    }

    alg
}

/// Builds the 2-variable Hamiltonian / Divergence-Free Lie algebra H(2; (m1, m2)) inside W(2; (m1, m2)).
/// For m1 + m2 = 5 (e.g. (1,4) or (2,3)), the full image D_H(O(2; m)) has dimension 2^5 - 1 = 31!
/// For m1 + m2 = 6 (e.g. (1,5), (2,4), (3,3)), the full image D_H(O(2; m)) has dimension 2^6 - 1 = 63!
/// Its derived subalgebra H(2; m)^{(2)} has dimension 30 (for M=5) or 62 (for M=6).
pub fn build_hamiltonian_h2_full(m1: usize, m2: usize) -> Option<DynamicLieAlgebra> {
    let w_amb = build_jacobson_witt_ambient(&[m1, m2]);
    let num_monomials = 1usize << (m1 + m2);
    let wpv = w_amb.words_per_vec();

    // For each non-constant divided power monomial x_1^{(a)} x_2^{(b)} (mono in 1..num_monomials):
    // D_H(x_1^{(a)} x_2^{(b)}) = x_1^{(a)} x_2^{(b-1)} \partial_1 + x_1^{(a-1)} x_2^{(b)} \partial_2
    let mut h_basis: Vec<Vec<u64>> = Vec::with_capacity(num_monomials - 1);
    let mask1 = (1usize << m1) - 1;

    for mono in 1..num_monomials {
        let a = mono & mask1;
        let b = mono >> m1;
        let mut vec = vec![0u64; wpv];

        if b >= 1 {
            let m_term1 = a | ((b - 1) << m1);
            let idx1 = m_term1; // var 0 (\partial_1)
            vec[idx1 >> 6] |= 1u64 << (idx1 & 63);
        }
        if a >= 1 {
            let m_term2 = (a - 1) | (b << m1);
            let idx2 = num_monomials + m_term2; // var 1 (\partial_2)
            vec[idx2 >> 6] |= 1u64 << (idx2 & 63);
        }

        h_basis.push(vec);
    }

    // Resulting subalgebra has exact dimension 2^{m1+m2} - 1 (31 for m1+m2=5, 63 for m1+m2=6)
    restrict_and_quotient_subalgebra(&w_amb, &h_basis, &[])
}

/// Builds the 3-variable Contact Lie algebra K(3; (m1, m2, m3)) over GF(2)
/// of dimension 2^{m1 + m2 + m3} (or its codimension-1 derived subalgebra of dimension 2^M - 1 = 31 or 63).
///
/// Over GF(2) (Lin 1993 / Skryabin / Grishkov-Guerreiro characteristic-2 contact bracket),
/// the divided-power algebra O(3; m) carries the contact bracket on basis elements x^{(a)}:
///   { x_1^{(a_1)} x_2^{(a_2)} x_3^{(a_3)}, x_1^{(b_1)} x_2^{(b_2)} x_3^{(b_3)} }
///     = D_H(f, g) + (f - x_1 \partial_1 f - x_2 \partial_2 f) \partial_3(g)
///                 + (g - x_1 \partial_1 g - x_2 \partial_2 g) \partial_3(f)
/// In divided powers over GF(2), `x_i x_i^{(a_i - 1)} = a_i x_i^{(a_i)} (mod 2)`.
/// Thus `f - x_1 \partial_1 f - x_2 \partial_2 f = (1 + a_1 + a_2) f (mod 2)`.

/// Builds the 3-variable Contact Lie algebra K(3; (m1, m2, m3))^(1) over GF(2)
/// of exact dimension 2^{m1 + m2 + m3} - 1 (d = 15 for M=4, d = 31 for M=5, d = 63 for M=6).
///
/// Over GF(2), the contact 1-form is \omega = dx_3 + x_1 dx_2.
/// The contact derivation D_K(f) in W(3; (m1, m2, m3)) for f = x_1^{(a1)} x_2^{(a2)} x_3^{(a3)} is:
///   D_K(f) = (\partial_2 f + x_1 \partial_3 f) \partial_1 + (\partial_1 f) \partial_2 + (1 + a_1) f \partial_3
/// This induces the exact characteristic-2 contact bracket on O(3; m):
///   [f, g]_K = (\partial_1 f \partial_2 g + \partial_2 f \partial_1 g)
///            + (1 + a_1) f \partial_3 g + (1 + b_1) g \partial_3 f
///            + x_1 (\partial_3 f \partial_1 g + \partial_1 f \partial_3 g)

/// Builds the 3-variable Contact Lie algebra K(3; (m1, m2, m3)) via the ambient W(3; m) embedding
/// and extracts its simple derived core, guaranteeing absolute Jacobi compliance.
pub fn build_contact_k3_derived(m1: usize, m2: usize, m3: usize) -> Option<DynamicLieAlgebra> {
    let w_amb = build_jacobson_witt_ambient(&[m1, m2, m3]);
    let total_m = m1 + m2 + m3;
    let num_monomials = 1usize << total_m;
    let wpv = w_amb.words_per_vec();

    let mask1 = (1usize << m1) - 1;
    let mask2 = (1usize << m2) - 1;
    let mask3 = (1usize << m3) - 1;

    let unpack = |mono: usize| -> (usize, usize, usize) {
        let a1 = mono & mask1;
        let a2 = (mono >> m1) & mask2;
        let a3 = (mono >> (m1 + m2)) & mask3;
        (a1, a2, a3)
    };

    let pack = |c1: usize, c2: usize, c3: usize| -> Option<usize> {
        if c1 > mask1 || c2 > mask2 || c3 > mask3 {
            return None;
        }
        Some(c1 | (c2 << m1) | (c3 << (m1 + m2)))
    };

    //let binom_sum_mod2 = |a: usize, b: usize| -> bool { (a & b) == 0 };

    // Map each monomial f in O(3; m) to its contact vector field D_K(f) in W(3; m):
    //   D_K(f) = (\partial_2 f + x_1 \partial_3 f) \partial_1 + (\partial_1 f) \partial_2 + (1 + a_1) f \partial_3
    let mut k_basis: Vec<Vec<u64>> = Vec::with_capacity(num_monomials);

    for mono in 0..num_monomials {
        let (a1, a2, a3) = unpack(mono);
        let mut vec = vec![0u64; wpv];

        // Component 1 (\partial_1 coeff): \partial_2(f) + x_1 \partial_3(f)
        // 1a. \partial_2(f): requires a2 >= 1 -> monomial a1, a2-1, a3 at \partial_1 (var 0)
        if a2 >= 1 {
            if let Some(m_term) = pack(a1, a2 - 1, a3) {
                let idx = 0 * num_monomials + m_term;
                vec[idx >> 6] |= 1u64 << (idx & 63);
            }
        }
        // 1b. x_1 \partial_3(f): requires a3 >= 1 -> x_1 * x_1^{(a1)} = (a1+1) x_1^{(a1+1)}, active when (a1+1) is odd!
        if a3 >= 1 && ((a1 + 1) & 1) == 1 {
            if let Some(m_term) = pack(a1 + 1, a2, a3 - 1) {
                let idx = 0 * num_monomials + m_term;
                vec[idx >> 6] |= 1u64 << (idx & 63);
            }
        }

        // Component 2 (\partial_2 coeff): \partial_1(f) -> requires a1 >= 1 -> monomial a1-1, a2, a3 at \partial_2 (var 1)
        if a1 >= 1 {
            if let Some(m_term) = pack(a1 - 1, a2, a3) {
                let idx = 1 * num_monomials + m_term;
                vec[idx >> 6] |= 1u64 << (idx & 63);
            }
        }

        // Component 3 (\partial_3 coeff): (1 + a1) f -> active when a1 is even -> monomial a1, a2, a3 at \partial_3 (var 2)
        if (a1 & 1) == 0 {
            if let Some(m_term) = pack(a1, a2, a3) {
                let idx = 2 * num_monomials + m_term;
                vec[idx >> 6] |= 1u64 << (idx & 63);
            }
        }

        k_basis.push(vec);
    }

   
    // Extract the simple derived core from the contact embedding inside W(3; m)
    let contact_alg = restrict_and_quotient_subalgebra(&w_amb, &k_basis, &[])?;
    extract_simple_core_from_ambient(&contact_alg)
}


/// Constructs Kaplansky's alternating/orthogonal Lie algebra Kap_3(m) over GF(2)
/// (the algebra of strictly upper-triangular / alternating m x m matrices E_{i,j} + E_{j,i} for 0 <= i < j < m)
/// and extracts its simple derived/center-quotient core.
///
/// Ambient dimension is binom(m, 2):
/// - m = 6 -> binom(6, 2) = 15 (simple L_{15,3})
/// - m = 8 -> binom(8, 2) = 28 (simple 28D; adding diagonal torus generators in gl_8 gives d = 31 extensions)
/// - m = 9 -> binom(9, 2) = 36
pub fn build_kaplansky_kap3_ambient(m: usize) -> DynamicLieAlgebra {
    let dim = m * (m - 1) / 2;
    let mut alg = DynamicLieAlgebra::new(dim);

    let mut pair_to_idx = vec![vec![0usize; m]; m];
    let mut idx_to_pair = Vec::with_capacity(dim);
    let mut k = 0;
    for i in 0..m {
        for j in (i + 1)..m {
            pair_to_idx[i][j] = k;
            pair_to_idx[j][i] = k;
            idx_to_pair.push((i, j));
            k += 1;
        }
    }

    // For S_{i,j} = E_{i,j} + E_{j,i}, the commutator [S_{i,j}, S_{u,v}] over GF(2) is non-zero
    // iff the pairs {i, j} and {u, v} share exactly ONE index:
    // If j == u and i != v, [S_{i,j}, S_{j,v}] = S_{i,v}.
    for idx1 in 0..dim {
        let (i, j) = idx_to_pair[idx1];
        for idx2 in (idx1 + 1)..dim {
            let (u, v) = idx_to_pair[idx2];
            let shared = (i == u) as u8 + (i == v) as u8 + (j == u) as u8 + (j == v) as u8;
            if shared == 1 {
                let (rem1, rem2) = if i == u {
                    (j, v)
                } else if i == v {
                    (j, u)
                } else if j == u {
                    (i, v)
                } else {
                    (i, u)
                };
                let target = pair_to_idx[rem1][rem2];
                alg.set_structure_constant(idx1, idx2, target, true);
            }
        }
    }

    alg
}

/// Constructs the Special Linear Lie algebra sl_m(GF(2)) of traceless m x m matrices (dimension m^2 - 1),
/// and quotients out the scalar identity matrix I_m when m is even (yielding psl_m(GF(2)) of dimension m^2 - 2).
/// - For m = 6: dim(sl_6) = 35, dim(psl_6) = 34.
/// - For m = 8: dim(sl_8) = 63! And inside sl_8(GF(2)), the unipotent/parabolic and diagonal-modified
///   subalgebras directly populate the d = 63 and d = 62 strata.
pub fn build_sl_m_ambient(m: usize) -> DynamicLieAlgebra {
    // Basis of sl_m(GF(2)) of dimension m^2 - 1:
    // 1. Off-diagonal matrices E_{i,j} for i != j: m(m - 1) elements (indices 0 .. m(m-1))
    // 2. Traceless diagonal matrices H_i = E_{i,i} + E_{i+1, i+1} for i = 0 .. m-2 (indices m(m-1) .. m^2 - 1)
    let dim = m * m - 1;
    let mut alg = DynamicLieAlgebra::new(dim);

    let mut off_diag_idx = vec![vec![usize::MAX; m]; m];
    let mut idx_to_off_diag = Vec::with_capacity(m * (m - 1));
    let mut cur = 0;
    for i in 0..m {
        for j in 0..m {
            if i != j {
                off_diag_idx[i][j] = cur;
                idx_to_off_diag.push((i, j));
                cur += 1;
            }
        }
    }
    let diag_offset = cur; // m(m-1)

    // Helper: Express diagonal matrix E_{i,i} + E_{j,j} (for i < j) as XOR sum of H_i, H_{i+1}, ..., H_{j-1}
    let add_diag_pair = |alg: &mut DynamicLieAlgebra, r1: usize, r2: usize, u: usize, v: usize| {
        let (lo, hi) = if u < v { (u, v) } else { (v, u) };
        for d_idx in lo..hi {
            let target = diag_offset + d_idx;
            let prev = alg.get_structure_constant(r1, r2, target);
            alg.set_structure_constant(r1, r2, target, !prev);
        }
    };

    // 1. Brackets between two off-diagonal elements: [E_{i,j}, E_{u,v}] = \delta_{j,u} E_{i,v} + \delta_{i,v} E_{u,j}
    let num_off = idx_to_off_diag.len();
    for a in 0..num_off {
        let (i, j) = idx_to_off_diag[a];
        for b in (a + 1)..num_off {
            let (u, v) = idx_to_off_diag[b];
            if j == u && i == v {
                // [E_{i,j}, E_{j,i}] = E_{i,i} + E_{j,j}
                add_diag_pair(&mut alg, a, b, i, j);
            } else {
                if j == u {
                    let target = off_diag_idx[i][v];
                    alg.set_structure_constant(a, b, target, true);
                }
                if i == v {
                    let target = off_diag_idx[u][j];
                    alg.set_structure_constant(a, b, target, true);
                }
            }
        }
    }

    // 2. Brackets between H_d = E_{d,d} + E_{d+1,d+1} and E_{i,j}:
    // [H_d, E_{i,j}] = (\delta_{d,i} + \delta_{d+1,i} + \delta_{d,j} + \delta_{d+1,j}) E_{i,j} (mod 2)
    for d_idx in 0..(m - 1) {
        let h_col = diag_offset + d_idx;
        for a in 0..num_off {
            let (i, j) = idx_to_off_diag[a];
            let parity = (i == d_idx) as u8
                ^ (i == d_idx + 1) as u8
                ^ (j == d_idx) as u8
                ^ (j == d_idx + 1) as u8;
            if parity == 1 {
                alg.set_structure_constant(a, h_col, a, true);
            }
        }
    }

    alg
}

// ============================================================================
// Parallel Multi-Core Sieve Driver (`std::thread::scope`, Zero External Crates)
// ============================================================================

use std::sync::Mutex;
use crate::char2_engel_dedup::{Char2EngelDedup, Char2EngelSignature};
use crate::lie_invariants_dyn::LieStructuralInvariants;

/// Task descriptor for a candidate algebra family to be constructed and analyzed in parallel.
#[derive(Clone, Debug)]
pub enum SieveCandidateSpec {
    /// 1-variable Zassenhaus simple Lie algebra W(1; (m))^{(1)} of dimension 2^m - 1 (m=5 -> d=31, m=6 -> d=63)
    ZassenhausW1 { m: usize },
    /// 2-variable Hamiltonian / divergence-free algebra H(2; (m1, m2)) of dimension 2^{m1+m2} - 1
    HamiltonianH2Full { m1: usize, m2: usize },
    /// 2-variable Hamiltonian derived core H(2; (m1, m2))^{(2)} of dimension 2^{m1+m2} - 2
    HamiltonianH2DerivedCore { m1: usize, m2: usize },
    /// 3-variable Contact derived algebra K(3; (m1, m2, m3))^{(1)} of dimension 2^{m1+m2+m3} - 1
    ContactK3Derived { m1: usize, m2: usize, m3: usize },
    /// Special Linear Lie algebra sl_m(GF(2)) of dimension m^2 - 1 (m=8 -> d=63)
    SpecialLinearSl { m: usize },
    /// Kaplansky alternating algebra Kap_3(m) of dimension binom(m, 2)
    KaplanskyKap3 { m: usize },
}

impl SieveCandidateSpec {
    pub fn label(&self) -> String {
        match *self {
            Self::ZassenhausW1 { m } => format!("Zassenhaus_W1({})", m),
            Self::HamiltonianH2Full { m1, m2 } => format!("Hamiltonian_H2({},{})", m1, m2),
            Self::HamiltonianH2DerivedCore { m1, m2 } => {
                format!("Hamiltonian_H2_Derived({},{})", m1, m2)
            }
            Self::ContactK3Derived { m1, m2, m3 } => {
                format!("Contact_K3_Derived({},{},{})", m1, m2, m3)
            }
            Self::SpecialLinearSl { m } => format!("sl_{}(GF2)", m),
            Self::KaplanskyKap3 { m } => format!("Kap3({})", m),
        }
    }

    pub fn construct(&self) -> Option<DynamicLieAlgebra> {
        match *self {
            Self::ZassenhausW1 { m } => {
                let w_amb = build_jacobson_witt_ambient(&[m]);
                extract_simple_core_from_ambient(&w_amb)
            }
            Self::HamiltonianH2Full { m1, m2 } => build_hamiltonian_h2_full(m1, m2),
            Self::HamiltonianH2DerivedCore { m1, m2 } => {
                let h_full = build_hamiltonian_h2_full(m1, m2)?;
                extract_simple_core_from_ambient(&h_full)
            }
            Self::ContactK3Derived { m1, m2, m3 } => build_contact_k3_derived(m1, m2, m3),
            Self::SpecialLinearSl { m } => Some(build_sl_m_ambient(m)),
            Self::KaplanskyKap3 { m } => Some(build_kaplansky_kap3_ambient(m)),
        }
    }
}

/// Completed evaluation record emitted by a worker thread.
#[derive(Clone, Debug)]
pub struct SieveDiscoveryRecord {
    pub label: String,
    pub jacobi_verified: bool,
    pub invariants: LieStructuralInvariants,
    pub signature: Char2EngelSignature,
    pub is_new_class: bool,
    pub bucket_size: usize,
}

/// Executes a batch of `SieveCandidateSpec` tasks across `num_threads` OS threads using
/// `std::thread::scope`, deduplicating all discovered algebras via `Char2EngelDedup`.
pub fn run_parallel_sieve_batch(
    specs: &[SieveCandidateSpec],
    num_threads: usize,
) -> Vec<SieveDiscoveryRecord> {
    let threads = num_threads.max(1).min(specs.len().max(1));
    let queue_idx = Mutex::new(0usize);
    let raw_results: Mutex<Vec<(String, bool, LieStructuralInvariants, Char2EngelSignature, DynamicLieAlgebra)>> =
        Mutex::new(Vec::with_capacity(specs.len()));

    std::thread::scope(|s| {
        for _t in 0..threads {
            s.spawn(|| {
                // Thread-local Engel deduplicator workspace (zero lock contention during O(d^4) math)
                let mut local_dedup = Char2EngelDedup::new(31);

                loop {
                    let task_idx = {
                        let mut guard = queue_idx.lock().unwrap();
                        if *guard >= specs.len() {
                            break;
                        }
                        let idx = *guard;
                        *guard += 1;
                        idx
                    };

                    let spec = &specs[task_idx];
                    let label = spec.label();
                    if let Some(alg) = spec.construct() {
                        let jacobi_ok = alg.verify_jacobi();
                        let invariants = alg.compute_structural_invariants();
                        let sig = local_dedup.compute_signature(&alg);

                        let mut res_guard = raw_results.lock().unwrap();
                        res_guard.push((label, jacobi_ok, invariants, sig, alg));
                    }
                }
            });
        }
    });

    let mut completed = raw_results.into_inner().unwrap();
    // Sort deterministically by (dimension, label) before registering into master deduplicator
    completed.sort_unstable_by(|a, b| a.2.dim.cmp(&b.2.dim).then_with(|| a.0.cmp(&b.0)));

    let mut master_buckets: std::collections::HashMap<Char2EngelSignature, usize> =
        std::collections::HashMap::new();
    let mut records = Vec::with_capacity(completed.len());

    for (label, jacobi_verified, invariants, signature, _alg) in completed {
        let count = master_buckets.entry(signature.clone()).or_insert(0);
        *count += 1;
        let is_new_class = *count == 1;
        let bucket_size = *count;

        records.push(SieveDiscoveryRecord {
            label,
            jacobi_verified,
            invariants,
            signature,
            is_new_class,
            bucket_size,
        });
    }

    records
}

/// Returns the standard d = 31 and d = 63 spectrum expansion batch (plus d = 30, 62 derived cores).
pub fn default_d31_d63_sieve_specs() -> Vec<SieveCandidateSpec> {
    vec![
        // --- Dimension 31 & 30 Stratum (|m| = 5) ---
        SieveCandidateSpec::ZassenhausW1 { m: 5 },
        SieveCandidateSpec::HamiltonianH2Full { m1: 1, m2: 4 },
        SieveCandidateSpec::HamiltonianH2Full { m1: 2, m2: 3 },
        SieveCandidateSpec::HamiltonianH2Full { m1: 3, m2: 2 }, // Isomorphic to H2(2,3) under var swap!
        SieveCandidateSpec::HamiltonianH2DerivedCore { m1: 1, m2: 4 },
        SieveCandidateSpec::HamiltonianH2DerivedCore { m1: 2, m2: 3 },
        SieveCandidateSpec::ContactK3Derived { m1: 1, m2: 1, m3: 3 },
        SieveCandidateSpec::ContactK3Derived { m1: 1, m2: 2, m3: 2 },
        // --- Dimension 63 & 62 Stratum (|m| = 6 and sl_8) ---
        SieveCandidateSpec::ZassenhausW1 { m: 6 },
        SieveCandidateSpec::HamiltonianH2Full { m1: 1, m2: 5 },
        SieveCandidateSpec::HamiltonianH2Full { m1: 2, m2: 4 },
        SieveCandidateSpec::HamiltonianH2Full { m1: 3, m2: 3 },
        SieveCandidateSpec::ContactK3Derived { m1: 1, m2: 1, m3: 4 },
        SieveCandidateSpec::ContactK3Derived { m1: 1, m2: 2, m3: 3 },
        SieveCandidateSpec::ContactK3Derived { m1: 2, m2: 2, m3: 2 },
        SieveCandidateSpec::SpecialLinearSl { m: 8 },
    ]
}

#[cfg(test)]
#[test]
    fn test_parallel_d31_sieve_and_variable_swap_isomorphism_dedup() {
        let specs = vec![
            SieveCandidateSpec::ZassenhausW1 { m: 5 },
            SieveCandidateSpec::HamiltonianH2Full { m1: 1, m2: 4 },
            SieveCandidateSpec::HamiltonianH2Full { m1: 2, m2: 3 },
            SieveCandidateSpec::HamiltonianH2Full { m1: 3, m2: 2 }, // Permuted basis of H2(2,3)
            SieveCandidateSpec::ContactK3Derived { m1: 1, m2: 1, m3: 3 },
        ];
        let records = run_parallel_sieve_batch(&specs, 4);
        assert_eq!(records.len(), 5);

        for rec in &records {
            assert!(rec.jacobi_verified, "Failed Jacobi on {}", rec.label);
            if rec.label.contains("Contact_K3") {
                // In char 2, K(3; m) has no divergence drop, so dimension is 2^5 = 32
                assert_eq!(
                    rec.invariants.dim, 32,
                    "Expected d=32 on {}", rec.label
                );
            } else {
                // Zassenhaus W1'(5) and Hamiltonian H2Full(m1,m2) have dimension 2^5 - 1 = 31
                assert_eq!(
                    rec.invariants.dim, 31,
                    "Expected d=31 on {}", rec.label
                );
            }
        }

        // Check if H2(2,3) and H2(3,2) actually produced identical signatures:
        let h23 = records.iter().find(|r| r.label.contains("2,3") || r.label.contains("2_3")).unwrap();
        let h32 = records.iter().find(|r| r.label.contains("3,2") || r.label.contains("3_2")).unwrap();
        println!("H2(2,3) sig: {:?}", h23.signature);
        println!("H2(3,2) sig: {:?}", h32.signature);
        assert_eq!(
            h23.signature, h32.signature,
            "Variable-swapped H(2;(2,3)) and H(2;(3,2)) must have identical isomorphism invariants!"
        );

        let new_classes: usize = records.iter().filter(|r| r.is_new_class).count();
        assert_eq!(new_classes, 4, "Expected 4 unique isomorphism classes out of 5 specs");
    }


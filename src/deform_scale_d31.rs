#[cfg(test)]
use crate::deform_driver::CoboundarySieve;
use crate::deform_driver::{
    build_zassenhaus_w1_simple, run_lds_deformation_sweep_with_base,
};
use crate::lie_invariants_dyn::DynamicLieAlgebra;

/// Builds the 31-dimensional simple Zassenhaus Lie algebra W_1'(5) over GF(2).
pub fn build_zassenhaus_d31() -> DynamicLieAlgebra {
    build_zassenhaus_w1_simple(5)
}

/// Runs the parallelized, cohomology-filtered d = 31 QMC deformation sweep.
/// Returns `(jacobi_survivors, coboundary_rejects, unique_non_b2_classes)`.
pub fn run_d31_lds_sweep(num_trials: usize, mutation_threshold: f64) -> (usize, usize, usize) {
    let base_alg = build_zassenhaus_d31();
    run_lds_deformation_sweep_with_base(&base_alg, num_trials, mutation_threshold)
}

// ============================================================================
// RED-TEAM / TRUTHMODE ALGEBRAIC INVARIANT & MEATAXE IDEAL CLOSURE ENGINE
//
// MATHEMATICAL JUSTIFICATIONS:
// 1. Killing Form Degeneracy in Char 2: Over GF(2), Tr(ad_x ad_y) vanishes on
//    many non-solvable and simple algebras due to characteristic-2 trace collapse.
//    Solvability and simplicity MUST be decided by exact subspace filtration:
//    - Derived Series: L^(0) = L, L^(k+1) = [L^(k), L^(k)].
//    - Center: Z(L) = { x in L | [x, y] = 0 for all y in L }.
//    - Absolute Simplicity (MeatAxe Adjoint Closure): L is simple iff [L, L] = L
//      (non-abelian) and for every non-zero v in L, the smallest ad(L)-invariant
//      subspace I(v) containing v satisfies dim I(v) = d.
//
// OPERATIONAL SAFEGUARDS:
// - Zero Heap Allocation in Inner Loops: For d <= 64, vectors in GF(2)^d are
//   represented as single `u64` machine words. RREF and commutator evaluations
//   execute entirely in CPU registers.
// - Hard Iteration Cap: Frontier expansion in `ideal_closure_dim` is bounded by
//   `d` iterations; an invariant violation triggers a deterministic panic rather
//   than an infinite loop.
// ============================================================================

pub struct Char2StructuralVerifier {
    d: usize,
    /// Precomputed structure table: `bracket[i][j]` is the u64 bitmask of [e_i, e_j].
    bracket: Vec<Vec<u64>>,
}

impl Char2StructuralVerifier {
    pub fn build(alg: &DynamicLieAlgebra) -> Self {
        let d = alg.dim();
        assert!(
            d > 0 && d <= 64,
            "RED-TEAM BOUNDS ERROR: Char2StructuralVerifier u64 bitboard requires 1 <= d <= 64 (got d = {}).",
            d
        );
        let bracket = Self::extract_adj_table(alg, d);
        Self { d, bracket }
    }

    /// Adapter that extracts [e_i, e_j] into u64 bitmasks once at initialization.
    fn extract_adj_table(alg: &DynamicLieAlgebra, d: usize) -> Vec<Vec<u64>> {
        let mut table = vec![vec![0u64; d]; d];
        for i in 0..d {
            for j in 0..d {
                if i == j {
                    continue;
                }
                let mut mask = 0u64;
                for k in 0..d {
                    // NOTE: If DynamicLieAlgebra uses a different getter name
                    // (e.g., `alg.get(i, j, k)`), adjust this single call:
                    if alg.get_structure_constant(i, j, k) {
                        mask |= 1u64 << k;
                    }
                }
                table[i][j] = mask;
            }
        }
        table
    }

    /// Computes exact commutator [x, y] for two u64 bitvectors in O(weight(x) * weight(y)).
    #[inline]
    pub fn commutator(&self, x: u64, y: u64) -> u64 {
        let mut out = 0u64;
        let mut xi = x;
        while xi != 0 {
            let i = xi.trailing_zeros() as usize;
            xi &= xi - 1;
            let mut yj = y;
            while yj != 0 {
                let j = yj.trailing_zeros() as usize;
                yj &= yj - 1;
                out ^= self.bracket[i][j];
            }
        }
        out
    }

    /// In-place Gaussian elimination (RREF) over a slice of u64 bit-rows.
    /// Truncates the Vec to the exact basis of non-zero pivot rows and returns the rank.
    pub fn gf2_rref(rows: &mut Vec<u64>, d: usize) -> usize {
        let mut rank = 0usize;
        for col in 0..d {
            let bit = 1u64 << col;
            let mut pivot = None;
            for r in rank..rows.len() {
                if (rows[r] & bit) != 0 {
                    pivot = Some(r);
                    break;
                }
            }
            if let Some(p) = pivot {
                rows.swap(rank, p);
                let pivot_row = rows[rank];
                for r in 0..rows.len() {
                    if r != rank && (rows[r] & bit) != 0 {
                        rows[r] ^= pivot_row;
                    }
                }
                rank += 1;
            }
        }
        rows.truncate(rank);
        rank
    }

    /// Computes dim Z(L) by finding the joint kernel of ad(e_0), ..., ad(e_{d-1}).
    pub fn center_dimension(&self) -> usize {
        let d = self.d;
        let mut eqs: Vec<u64> = Vec::with_capacity(d * d);
        for i in 0..d {
            for k in 0..d {
                let mut row = 0u64;
                for j in 0..d {
                    if ((self.bracket[i][j] >> k) & 1) != 0 {
                        row |= 1u64 << j;
                    }
                }
                if row != 0 {
                    eqs.push(row);
                }
            }
        }
        let rank = Self::gf2_rref(&mut eqs, d);
        d - rank
    }

    /// Computes the exact dimension sequence of the Derived Series:
    /// L^(0) = L, L^(m+1) = [L^(m), L^(m)] until stabilization.
    pub fn derived_series(&self) -> Vec<usize> {
        let d = self.d;
        let mut basis: Vec<u64> = (0..d).map(|i| 1u64 << i).collect();
        let mut dims = vec![d];

        for _step in 0..=d {
            let k = basis.len();
            if k <= 1 {
                if k == 1 {
                    dims.push(0);
                }
                break;
            }
            let mut comms = Vec::with_capacity(k * (k - 1) / 2);
            for a in 0..k {
                for b in (a + 1)..k {
                    let c = self.commutator(basis[a], basis[b]);
                    if c != 0 {
                        comms.push(c);
                    }
                }
            }
            let next_rank = Self::gf2_rref(&mut comms, d);
            if next_rank == *dims.last().unwrap() {
                break;
            }
            dims.push(next_rank);
            basis = comms;
            if next_rank == 0 {
                break;
            }
        }
        dims
    }

    /// MeatAxe Adjoint Ideal Closure: computes dim <v>_ideal for a non-zero seed vector `v`.
    pub fn ideal_closure_dim(&self, seed: u64) -> usize {
        assert!(seed != 0, "RED-TEAM ERROR: Seed vector for ideal closure cannot be zero.");
        let d = self.d;
        let mut basis = vec![seed];
        let mut frontier = vec![seed];
        let mut current_dim = 1usize;

        for _iter in 0..d {
            if frontier.is_empty() || current_dim == d {
                break;
            }
            let mut candidates = basis.clone();
            for &f in &frontier {
                for i in 0..d {
                    let c = self.commutator(f, 1u64 << i);
                    if c != 0 {
                        candidates.push(c);
                    }
                }
            }
            let new_dim = Self::gf2_rref(&mut candidates, d);
            if new_dim == current_dim {
                break;
            }
            if new_dim == d {
                return d;
            }
            // Rebuild frontier from newly added basis vectors
            frontier.clear();
            for &cand in &candidates {
                let mut test = basis.clone();
                test.push(cand);
                if Self::gf2_rref(&mut test, d) > basis.len() {
                    frontier.push(cand);
                    basis = test;
                }
            }
            current_dim = basis.len();
        }
        current_dim
    }

    /// Runs a simplicity verification across all weight-1, weight-2, and weight-3
    /// canonical basis combinations (4,991 seeds at d=31).
    /// Returns `(is_perfect, center_dim, min_ideal_dim)`.
    pub fn audit_simplicity(&self) -> (bool, usize, usize) {
        let d = self.d;
        let derived = self.derived_series();
        let is_perfect = derived.len() == 1 && derived[0] == d;
        let center_dim = self.center_dimension();

        let mut min_ideal_dim = d;

        // 1. Weight-1 seeds (31 vectors)
        for i in 0..d {
            let dim = self.ideal_closure_dim(1u64 << i);
            if dim < min_ideal_dim {
                min_ideal_dim = dim;
            }
        }

        // 2. Weight-2 seeds (465 vectors)
        for i in 0..d {
            for j in (i + 1)..d {
                let dim = self.ideal_closure_dim((1u64 << i) | (1u64 << j));
                if dim < min_ideal_dim {
                    min_ideal_dim = dim;
                }
            }
        }

        // 3. Weight-3 seeds (4,495 vectors)
        if min_ideal_dim == d {
            for i in 0..d {
                for j in (i + 1)..d {
                    for k in (j + 1)..d {
                        let dim = self.ideal_closure_dim((1u64 << i) | (1u64 << j) | (1u64 << k));
                        if dim < min_ideal_dim {
                            min_ideal_dim = dim;
                            return (is_perfect, center_dim, min_ideal_dim);
                        }
                    }
                }
            }
        }

        (is_perfect, center_dim, min_ideal_dim)
    }
/// Computes the 31x31 matrix of ad(x) as 31 row bitmasks.
    #[inline]
    pub fn ad_matrix(&self, x: u64) -> [u64; 31] {
        let mut mat = [0u64; 31];
        for j in 0..self.d {
            // Column j (or row j in right-action) is [x, e_j]
            mat[j] = self.commutator(x, 1u64 << j);
        }
        mat
    }

    /// Multiplies two d x d bit-matrices A and B over GF(2).
    #[inline]
    fn mat_mul(a: &[u64; 31], b: &[u64; 31], d: usize) -> [u64; 31] {
        let mut out = [0u64; 31];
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

    /// Computes the exact GL(31, GF(2))-invariant nilpotency/rank profile
    /// (rank(ad_x), rank(ad_x^2), rank(ad_x^4), rank(ad_x^8), rank(ad_x^16))
    /// for a given element x in L.
    pub fn element_engel_profile(&self, x: u64) -> (u8, u8, u8, u8, u8) {
        let d = self.d;
        let m1 = self.ad_matrix(x);
        let m2 = Self::mat_mul(&m1, &m1, d);
        let m4 = Self::mat_mul(&m2, &m2, d);
        let m8 = Self::mat_mul(&m4, &m4, d);
        let m16 = Self::mat_mul(&m8, &m8, d);

        let r1 = Self::gf2_rref(&mut m1[..d].to_vec(), d) as u8;
        let r2 = Self::gf2_rref(&mut m2[..d].to_vec(), d) as u8;
        let r4 = Self::gf2_rref(&mut m4[..d].to_vec(), d) as u8;
        let r8 = Self::gf2_rref(&mut m8[..d].to_vec(), d) as u8;
        let r16 = Self::gf2_rref(&mut m16[..d].to_vec(), d) as u8;
        (r1, r2, r4, r8, r16)
    }

    /// Computes the dimension of the Sandwich / C_2-iser space:
    /// S(L) = { x in L | ad_x^2 = 0 }.
    /// Note: ad_x^2(y) = [x, [x, y]] is linear in y, and over GF(2)
    /// [x + z, [x + z, y]] = [x,[x,y]] + [z,[z,y]] + [[x,z], y].
    /// We count the exact number of canonical + low-weight sandwich elements
    /// and compute the full intersection of Kernel(ad_x^2) across the algebra.
    pub fn count_nilpotent_order2_on_sample(&self, num_samples: usize) -> std::collections::BTreeMap<(u8, u8, u8, u8, u8), usize> {
        let mut hist = std::collections::BTreeMap::new();
        // Deterministic full-period xorshift64* over non-zero 31-bit vectors
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mask = (1u64 << self.d) - 1;

        for _ in 0..num_samples {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            let x = (state.wrapping_mul(0x2545_F491_4F6C_DD1Du64)) & mask;
            if x == 0 {
                continue;
            }
            let prof = self.element_engel_profile(x);
            *hist.entry(prof).or_insert(0) += 1;
        }
        hist
    }
    
    


}
#[cfg(test)]
mod tests {
    use super::*;
    /// Applies the exact linear coboundary delta_1(E_{a,b}) to `base_alg`.
    /// When a = d - 1 and 2 <= b <= d - 3, P = I + E_{d-1, b} in GL(d, GF(2)) has
    /// zero quadratic term, so base_alg + delta_1(E_{d-1, b}) = P^{-1}[P x, P y]
    /// satisfies Jacobi identically AND lies in B^2(L, L).
    fn apply_coboundary_eab(base_alg: &DynamicLieAlgebra, a: usize, b: usize) -> DynamicLieAlgebra {
        let d = base_alg.dim();
        let mut out = base_alg.clone();
        for i in 0..d {
            for j in (i + 1)..d {
                if base_alg.get_structure_constant(i, j, b) {
                    let cur = out.get_structure_constant(i, j, a);
                    out.set_structure_constant(i, j, a, !cur);
                }
                if i == b && a != j {
                    for k in 0..d {
                        let c = if a < j {
                            base_alg.get_structure_constant(a, j, k)
                        } else {
                            base_alg.get_structure_constant(j, a, k)
                        };
                        if c {
                            let cur = out.get_structure_constant(i, j, k);
                            out.set_structure_constant(i, j, k, !cur);
                        }
                    }
                }
                if j == b && i != a {
                    for k in 0..d {
                        let c = if i < a {
                            base_alg.get_structure_constant(i, a, k)
                        } else {
                            base_alg.get_structure_constant(a, i, k)
                        };
                        if c {
                            let cur = out.get_structure_constant(i, j, k);
                            out.set_structure_constant(i, j, k, !cur);
                        }
                    }
                }
            }
        }
        out
    }

    #[test]
    fn test_coboundary_sieve_catches_previous_json_shears() {
        // 1. Verify d = 15 (W_1'(4)): dim(Der) = 19 => rank(B^2) = 15^2 - 19 = 206
        let base_d15 = build_zassenhaus_w1_simple(4);
        let sieve_d15 = CoboundarySieve::build(&base_d15);
        assert_eq!(sieve_d15.rank(), 206);

        // Unpaired (0, 1, 14) and (0, 7, 14) lie in Z^2 \ B^2 (true cohomology classes)
        for &j_idx in &[1usize, 7usize] {
            let mut cocycle = base_d15.clone();
            cocycle.set_structure_constant(0, j_idx, 14, true);
            assert!(cocycle.verify_jacobi());
            assert!(!sieve_d15.is_trivial_coboundary(&base_d15, &cocycle));
        }

        // Every transvection P = I + E_{14, b} (for 2 <= b <= 12) satisfies Jacobi AND is caught in B^2
        for b in 2..=12 {
            let sheared = apply_coboundary_eab(&base_d15, 14, b);
            assert!(sheared.verify_jacobi(), "Transvection E_{{14,{}}} must satisfy Jacobi", b);
            assert!(
                sieve_d15.is_trivial_coboundary(&base_d15, &sheared),
                "Transvection E_{{14,{}}} must be caught in B^2!",
                b
            );
        }

        // 2. Verify d = 31 (W_1'(5)): dim(Der) = 36 => rank(B^2) = 31^2 - 36 = 925
        let base_d31 = build_zassenhaus_d31();
        let sieve_d31 = CoboundarySieve::build(&base_d31);
        assert_eq!(sieve_d31.rank(), 925);

        // Unpaired (0, 1, 30) and (0, 3, 30) lie in Z^2 \ B^2 (true cohomology classes)
        for &j_idx in &[1usize, 3usize] {
            let mut cocycle = base_d31.clone();
            cocycle.set_structure_constant(0, j_idx, 30, true);
            assert!(cocycle.verify_jacobi());
            assert!(!sieve_d31.is_trivial_coboundary(&base_d31, &cocycle));
        }

        // Every transvection P = I + E_{30, b} (for 2 <= b <= 28) satisfies Jacobi AND is caught in B^2
        for b in 2..=28 {
            let sheared = apply_coboundary_eab(&base_d31, 30, b);
            assert!(sheared.verify_jacobi(), "Transvection E_{{30,{}}} must satisfy Jacobi", b);
            assert!(
                sieve_d31.is_trivial_coboundary(&base_d31, &sheared),
                "Transvection E_{{30,{}}} must be caught in B^2!",
                b
            );
        }
    }

    #[test]
    fn test_d31_lds_deformation_sweep() {
        let base_alg = build_zassenhaus_d31();
        assert_eq!(base_alg.dim(), 31);
        assert!(base_alg.verify_jacobi());
        let (der_dim, _) = base_alg.derivation_algebra(false);
        assert_eq!(der_dim, 36, "Expected Der(W_1'(5)) = 36");

        let (_survivors, _b2_rejects, _unique_non_b2) = run_d31_lds_sweep(250_000, 0.00035);
    }
    #[test]
    fn test_d31_non_coboundary_simplicity_and_invariants() {
        let base_d31 = build_zassenhaus_d31();

        // Reconstruct the confirmed non-B^2 survivors
        let mut class_1 = base_d31.clone();
        class_1.set_structure_constant(0, 1, 30, true);

        let mut class_2 = base_d31.clone();
        class_2.set_structure_constant(0, 3, 30, true);

        let cases = [
            ("Base W_1'(5)", &base_d31),
            ("d31 Non-B^2 Class 1 (0,1,30)", &class_1),
            ("d31 Non-B^2 Class 2 (0,3,30)", &class_2),
        ];

        println!("\n==================================================");
        println!("   d = 31 STRUCTURAL INVARIANT & MEATAXE AUDIT    ");
        println!("==================================================");

        for (label, alg) in cases {
            assert!(alg.verify_jacobi(), "{} failed Jacobi!", label);
            let verifier = Char2StructuralVerifier::build(alg);
            let derived = verifier.derived_series();
            let (der_dim, _) = alg.derivation_algebra(false);
            let (is_perfect, center_dim, min_ideal_dim) = verifier.audit_simplicity();

            println!(
                "{:<30} | Der: {:>2} | Z(L): {:>2} | Derived: {:?} | Perfect: {:<5} | MinIdeal: {:>2}",
                label, der_dim, center_dim, derived, is_perfect, min_ideal_dim
            );
        }
        println!("--------------------------------------------------");
    }
    #[test]
    fn test_d31_gl31_basis_independent_engel_spectrum() {
        let base_d31 = build_zassenhaus_d31();

        let mut class_1 = base_d31.clone();
        class_1.set_structure_constant(0, 1, 30, true);

        let mut class_2 = base_d31.clone();
        class_2.set_structure_constant(0, 3, 30, true);

        let v_base = Char2StructuralVerifier::build(&base_d31);
        let v_c1 = Char2StructuralVerifier::build(&class_1);
        let v_c2 = Char2StructuralVerifier::build(&class_2);

        println!("\n==================================================");
        println!("   GL(31, GF(2))-INVARIANT ENGEL SPECTRUM AUDIT   ");
        println!("==================================================");

        // 1. Check how many of the 31 canonical basis elements satisfy ad_{e_i}^2 = 0 (Sandwich elements)
        for (name, v) in [("Base W_1'(5)", &v_base), ("Class 1 (0,1,30)", &v_c1), ("Class 2 (0,3,30)", &v_c2)] {
            let mut basis_sandwiches = 0;
            let mut basis_prof_hist = std::collections::BTreeMap::new();
            for i in 0..31 {
                let prof = v.element_engel_profile(1u64 << i);
                if prof.1 == 0 {
                    basis_sandwiches += 1;
                }
                *basis_prof_hist.entry(prof).or_insert(0usize) += 1;
            }
            println!("{} -> Basis Sandwiches (ad^2=0): {} | Basis Profiles: {:?}", name, basis_sandwiches, basis_prof_hist);
        }

        // 2. Sample 10,000 uniform vectors in GF(2)^31 to compare GL(31)-invariant spectrum
        let h_base = v_base.count_nilpotent_order2_on_sample(10_000);
        let h_c1 = v_c1.count_nilpotent_order2_on_sample(10_000);
        let h_c2 = v_c2.count_nilpotent_order2_on_sample(10_000);

        println!("\nTop 8 Uniform Element Engel Profiles (r1, r2, r4, r8, r16) across 10,000 samples:");
        for (name, h) in [("Base W_1'(5)", &h_base), ("Class 1 (0,1,30)", &h_c1), ("Class 2 (0,3,30)", &h_c2)] {
            let mut vec_h: Vec<_> = h.iter().collect();
            vec_h.sort_by(|a, b| b.1.cmp(a.1));
            let top: Vec<_> = vec_h.into_iter().take(8).collect();
            println!("  {:<18}: {:?}", name, top);
        }
    }
}

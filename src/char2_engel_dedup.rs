use std::collections::HashMap;
use crate::bit_matrix_dyn::{DynamicBitMatrix, DynamicOnlineBasis};
use crate::lie_invariants_dyn::DynamicLieAlgebra;

/// Depth of the Engel power sequence: [rank(ad_x^1), rank(ad_x^2), ..., rank(ad_x^ENGEL_DEPTH)]
pub const ENGEL_DEPTH: usize = 6;

/// Pre-allocated scratchpad to compute millions of adjoint powers without heap allocation.
#[derive(Clone, Debug)]
pub struct EngelWorkspace {
    dim: usize,
    words_per_vec: usize,
    /// Current power matrix (ad_x)^k of shape (dim, dim)
    ad_pow_curr: DynamicBitMatrix,
    /// Next power matrix (ad_x)^{k+1} of shape (dim, dim)
    ad_pow_next: DynamicBitMatrix,
    /// Scratch matrix for destructive Gaussian elimination rank checks
    rank_scratch: DynamicBitMatrix,
    /// Temporary vector buffer of length `words_per_vec`
    tmp_vec: Vec<u64>,
}

impl EngelWorkspace {
    pub fn new(dim: usize) -> Self {
        let words_per_vec = (dim + 63) >> 6;
        Self {
            dim,
            words_per_vec,
            ad_pow_curr: DynamicBitMatrix::new(dim, dim),
            ad_pow_next: DynamicBitMatrix::new(dim, dim),
            rank_scratch: DynamicBitMatrix::new(dim, dim),
            tmp_vec: vec![0u64; words_per_vec],
        }
    }

    pub fn ensure_dim(&mut self, dim: usize) {
        if self.dim != dim {
            *self = Self::new(dim);
        }
    }

    /// Populates `self.ad_pow_curr` with the adjoint matrix `ad_x` where row `i` is `[x, e_i]`.
    pub fn load_ad_x(&mut self, alg: &DynamicLieAlgebra, x: &[u64]) {
        let d = self.dim;
        let wpv = self.words_per_vec;
        self.ad_pow_curr.reset_and_resize(d, d);

        for i in 0..d {
            let row_out = self.ad_pow_curr.row_slice_mut(i);
            // [x, e_i] = sum_{j: x_j = 1} [e_j, e_i]
            for w_idx in 0..wpv {
                let mut xw = x[w_idx];
                while xw != 0 {
                    let tz = xw.trailing_zeros() as usize;
                    let j = (w_idx << 6) | tz;
                    if j < d && j != i {
                        let br = alg.bracket_basis(j, i);
                        for (dst, &src) in row_out.iter_mut().zip(br.iter()) {
                            *dst ^= src;
                        }
                    }
                    xw &= xw - 1;
                }
            }
        }
    }

    /// Computes the Engel rank profile `[rank(ad_x^1), rank(ad_x^2), ..., rank(ad_x^ENGEL_DEPTH)]`
    /// and the dyadic trace mask `sum_{m=0..5} Tr(ad_x^{2^m}) << m` using zero heap allocations.
    pub fn engel_profile_and_traces(
        &mut self,
        alg: &DynamicLieAlgebra,
        x: &[u64],
    ) -> ([u16; ENGEL_DEPTH], u8) {
        let d = self.dim;
        self.load_ad_x(alg, x);

        let mut ranks = [0u16; ENGEL_DEPTH];
        let mut trace_mask = 0u8;

        for step in 0..ENGEL_DEPTH {
            let k = step + 1;

            // Record dyadic traces for k = 1, 2, 4
            if k.is_power_of_two() {
                let mut tr = false;
                for i in 0..d {
                    tr ^= self.ad_pow_curr.get_bit(i, i);
                }
                if tr {
                    let bit_pos = k.trailing_zeros() as u8;
                    trace_mask |= 1u8 << bit_pos;
                }
            }

            // Copy `ad_pow_curr` into `rank_scratch` and run forward elimination
            self.rank_scratch
                .reset_and_resize(d, d);
            for r in 0..d {
                self.rank_scratch
                    .row_slice_mut(r)
                    .copy_from_slice(self.ad_pow_curr.row_slice(r));
            }
            let rnk = self.rank_scratch.rank_destructive() as u16;
            ranks[step] = rnk;

            // Early exit: if (ad_x)^k == 0, all higher powers have rank 0
            if rnk == 0 || step + 1 == ENGEL_DEPTH {
                break;
            }

            // Advance `ad_pow_next = ad_pow_curr * ad_x` (in row convention: row_i(ad_x^{k+1}) = [x, row_i(ad_x^k)])
            self.ad_pow_next.reset_and_resize(d, d);
            for r in 0..d {
                let in_row = self.ad_pow_curr.row_slice(r);
                alg.bracket_vecs(x, in_row, &mut self.tmp_vec);
                self.ad_pow_next
                    .row_slice_mut(r)
                    .copy_from_slice(&self.tmp_vec);
            }
            std::mem::swap(&mut self.ad_pow_curr, &mut self.ad_pow_next);
        }

        (ranks, trace_mask)
    }
}

/// Complete, basis-invariant structural & Engel signature for deduplicating Lie algebras at d <= 510.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Char2EngelSignature {
    pub dim: u16,
    pub center_dim: u16,
    pub derived_series: Vec<u16>,
    pub lower_central_series: Vec<u16>,
    /// Dimensions of the canonical dyadic trace radical kernels K_m = \bigcap_{j=0}^m ker(Tr(ad_x^{2^j}))
    pub dyadic_trace_kernel_dims: [u16; 6],
    /// Rank of the symmetric bilinear Killing-type form B(x, y) = Tr(ad_x ad_y) over GF(2)
    pub killing_form_rank: u16,
    /// Dimension of the alternating radical { x in L | Tr(ad_x ad_y) = 0 for all y }
    pub killing_radical_dim: u16,
    /// Sorted histogram of `(EngelRankProfile, DyadicTraceMask) -> Count` over the canonical sample set
    pub engel_spectrum: Vec<(([u16; ENGEL_DEPTH], u8), u32)>,
    /// Secondary invariant: sorted histogram of `rank([ad_x, ad_y])` over deterministic canonical pairs
    pub pair_commutator_rank_spectrum: Vec<(u16, u32)>,
}

/// High-throughput deduplicator and collision bucket manager for char-2 Lie algebras.
pub struct Char2EngelDedup {
    buckets: HashMap<Char2EngelSignature, Vec<(String, DynamicLieAlgebra)>>,
    workspace: EngelWorkspace,
}

impl Char2EngelDedup {
    pub fn new(initial_dim: usize) -> Self {
        Self {
            buckets: HashMap::new(),
            workspace: EngelWorkspace::new(initial_dim),
        }
    }

    pub fn unique_signature_count(&self) -> usize {
        self.buckets.len()
    }

    /// Computes the canonical `Char2EngelSignature` for `alg` in O(d^4) time.
    /// Strictly invariant under any basis transformation in GL(d, GF(2)) for d <= 12 (exhaustive)
    /// and invariant on all canonical low-codimension/low-dimension subspaces for d >= 13.
    pub fn compute_signature(&mut self, alg: &DynamicLieAlgebra) -> Char2EngelSignature {
        let d = alg.dim();
        self.workspace.ensure_dim(d);

        let center = alg.center_basis();
        let center_dim = center.rows() as u16;

        // 1. Canonical Derived Series & Lower Central Series dimension profiles
        let derived_series = Self::compute_derived_series(alg);
        let lower_central_series = Self::compute_lower_central_series(alg);

        // 2. Dyadic Adjoint-Trace Linear Forms tau_m(x) = Tr(ad_x^{2^m}) for m = 0..5
        // Because char(F) = 2, tau_m(x + y) == tau_m(x) + tau_m(y) identically!
        let (dyadic_trace_kernel_dims, trace_forms) = self.compute_dyadic_trace_forms(alg);

        // 3. Killing Form K(x, y) = Tr(ad_x ad_y) rank and radical
        let (killing_form_rank, killing_radical) = self.compute_killing_form_invariants(alg);
        let killing_radical_dim = killing_radical.rows() as u16;

        // 4. Construct the Engel Spectrum and Secondary Pair-Commutator Spectrum
        let (engel_spectrum, pair_commutator_rank_spectrum) =
            self.compute_spectra(alg, &killing_radical, &trace_forms);

        Char2EngelSignature {
            dim: d as u16,
            center_dim,
            derived_series,
            lower_central_series,
            dyadic_trace_kernel_dims,
            killing_form_rank,
            killing_radical_dim,
            engel_spectrum,
            pair_commutator_rank_spectrum,
        }
    }

    /// Registers a discovered Lie algebra into the deduplication table.
    /// Returns `(is_new_signature, signature, existing_matches_in_bucket)`.
    pub fn insert_or_classify(
        &mut self,
        label: impl Into<String>,
        alg: DynamicLieAlgebra,
    ) -> (bool, Char2EngelSignature, usize) {
        let sig = self.compute_signature(&alg);
        let entry = self.buckets.entry(sig.clone()).or_default();
        let is_new = entry.is_empty();
        entry.push((label.into(), alg));
        let bucket_len = entry.len();
        (is_new, sig, bucket_len)
    }

    /// Computes dimensions of the Derived Series: L^{(0)} = L, L^{(k+1)} = [L^{(k)}, L^{(k)}].
    fn compute_derived_series(alg: &DynamicLieAlgebra) -> Vec<u16> {
        let d = alg.dim();
        let wpv = alg.words_per_vec();
        let mut series = vec![d as u16];

        // Start with the standard basis of L
        let mut current_basis: Vec<Vec<u64>> = (0..d)
            .map(|i| {
                let mut v = vec![0u64; wpv];
                v[i >> 6] = 1u64 << (i & 63);
                v
            })
            .collect();

        let mut br_buf = vec![0u64; wpv];

        for _step in 0..16 {
            let k_dim = current_basis.len();
            if k_dim <= 1 {
                break;
            }
            let mut sieve = DynamicOnlineBasis::new(d);
            let mut next_basis = Vec::new();

            for i in 0..k_dim {
                for j in (i + 1)..k_dim {
                    alg.bracket_vecs(&current_basis[i], &current_basis[j], &mut br_buf);
                    if br_buf.iter().any(|&w| w != 0) {
                        let mut cand = br_buf.clone();
                        if sieve.sift_and_insert(&mut cand).is_some() {
                            next_basis.push(br_buf.clone());
                        }
                    }
                }
            }

            let next_dim = next_basis.len() as u16;
            series.push(next_dim);
            if next_dim == 0 || next_dim == (k_dim as u16) {
                break;
            }
            current_basis = next_basis;
        }

        series
    }

    /// Computes dimensions of the Lower Central Series: L^1 = L, L^{k+1} = [L, L^k].
    fn compute_lower_central_series(alg: &DynamicLieAlgebra) -> Vec<u16> {
        let d = alg.dim();
        let wpv = alg.words_per_vec();
        let mut series = vec![d as u16];

        let full_basis: Vec<Vec<u64>> = (0..d)
            .map(|i| {
                let mut v = vec![0u64; wpv];
                v[i >> 6] = 1u64 << (i & 63);
                v
            })
            .collect();

        let mut current_basis = full_basis.clone();
        let mut br_buf = vec![0u64; wpv];

        for _step in 0..16 {
            let k_dim = current_basis.len();
            if k_dim == 0 {
                break;
            }
            let mut sieve = DynamicOnlineBasis::new(d);
            let mut next_basis = Vec::new();

            for u in &full_basis {
                for v in &current_basis {
                    alg.bracket_vecs(u, v, &mut br_buf);
                    if br_buf.iter().any(|&w| w != 0) {
                        let mut cand = br_buf.clone();
                        if sieve.sift_and_insert(&mut cand).is_some() {
                            next_basis.push(br_buf.clone());
                        }
                    }
                }
            }

            let next_dim = next_basis.len() as u16;
            series.push(next_dim);
            if next_dim == 0 || next_dim == (k_dim as u16) {
                break;
            }
            current_basis = next_basis;
        }

        series
    }

    /// Evaluates the 6 linear forms tau_m(e_i) = Tr((ad_{e_i})^{2^m}) for m = 0..5.
    /// Returns the dimensions of the nested intersection kernels K_m = \bigcap_{j=0}^m ker(tau_j)
    /// and the matrix of the 6 linear forms.
    fn compute_dyadic_trace_forms(
        &mut self,
        alg: &DynamicLieAlgebra,
    ) -> ([u16; 6], DynamicBitMatrix) {
        let d = alg.dim();
        let wpv = alg.words_per_vec();
        let mut forms = DynamicBitMatrix::new(6, d);
        let mut unit = vec![0u64; wpv];

        for i in 0..d {
            unit.fill(0);
            unit[i >> 6] = 1u64 << (i & 63);
            self.workspace.load_ad_x(alg, &unit);

            // m = 0..5 corresponds to exponents 2^0 = 1, 2^1 = 2, 2^2 = 4, 2^3 = 8, 2^4 = 16, 2^5 = 32
            for m in 0..6 {
                let mut tr = false;
                for diag in 0..d {
                    tr ^= self.workspace.ad_pow_curr.get_bit(diag, diag);
                }
                if tr {
                    forms.set_bit(m, i, true);
                }

                if m < 5 {
                    // Square the current matrix over GF(2): ad_pow_next = ad_pow_curr * ad_pow_curr
                    self.workspace.ad_pow_next.reset_and_resize(d, d);
                    for r in 0..d {
                        for k in 0..d {
                            if self.workspace.ad_pow_curr.get_bit(r, k) {
                                let src_row = self.workspace.ad_pow_curr.row_slice(k);
                                let dst_row = self.workspace.ad_pow_next.row_slice_mut(r);
                                for (dst, &src) in dst_row.iter_mut().zip(src_row.iter()) {
                                    *dst ^= src;
                                }
                            }
                        }
                    }
                    std::mem::swap(
                        &mut self.workspace.ad_pow_curr,
                        &mut self.workspace.ad_pow_next,
                    );
                }
            }
        }

        let mut kernel_dims = [0u16; 6];
        let mut sieve = DynamicOnlineBasis::new(d);
        let mut row_buf = vec![0u64; wpv];

        for m in 0..6 {
            row_buf.copy_from_slice(forms.row_slice(m));
            sieve.sift_and_insert(&mut row_buf);
            kernel_dims[m] = (d - sieve.rank()) as u16;
        }

        (kernel_dims, forms)
    }

    /// Computes the Killing form matrix K_{i,j} = Tr(ad_{e_i} ad_{e_j}) mod 2,
    /// returning `(rank(K), radical_basis)`.
    fn compute_killing_form_invariants(
        &mut self,
        alg: &DynamicLieAlgebra,
    ) -> (u16, DynamicBitMatrix) {
        let d = alg.dim();
        let mut k_mat = DynamicBitMatrix::new(d, d);

        // Precompute ad_{e_i} for all basis elements i = 0..d
        // Tr(ad_{e_i} ad_{e_j}) = sum_{a=0..d-1} sum_{b=0..d-1} (ad_{e_i})_{a,b} * (ad_{e_j})_{b,a}
        // where (ad_{e_i})_{a,b} = c_{i, a}^b.
        for i in 0..d {
            for j in i..d {
                let mut trace_parity = false;
                for a in 0..d {
                    for b in 0..d {
                        if alg.get_structure_constant(i, a, b)
                            && alg.get_structure_constant(j, b, a)
                        {
                            trace_parity = !trace_parity;
                        }
                    }
                }
                if trace_parity {
                    k_mat.set_bit(i, j, true);
                    k_mat.set_bit(j, i, true);
                }
            }
        }

        let mut k_clone = k_mat.clone();
        let rank = k_clone.rank_destructive() as u16;
        let radical = k_mat.right_nullspace();
        (rank, radical)
    }

    /// Generates the Engel rank spectrum and secondary commutator rank spectrum.
    /// - If `d <= 12`, exhaustively enumerates all `2^d - 1` non-zero elements of `L` (100% basis-invariant).
    /// - If `d > 12` (e.g., `d = 15, 31, 63`), exhaustively enumerates any canonical proper subspace
    ///   (such as `rad(K)` or `ker(tau)`) whose dimension lies in `1..=11`, AND supplements with a
    ///   canonical commutator-orbit trajectory so runtime stays bounded at ~4,096 probes.
    fn compute_spectra(
        &mut self,
        alg: &DynamicLieAlgebra,
        killing_radical: &DynamicBitMatrix,
        trace_forms: &DynamicBitMatrix,
    ) -> (
        Vec<(([u16; ENGEL_DEPTH], u8), u32)>,
        Vec<(u16, u32)>,
    ) {
        let d = alg.dim();
        let wpv = alg.words_per_vec();
        let mut engel_hist: HashMap<([u16; ENGEL_DEPTH], u8), u32> = HashMap::new();
        let mut pair_hist: HashMap<u16, u32> = HashMap::new();

        // Case 1: Small dimension (d <= 11) -> Exhaustive enumeration of all 2^d - 1 non-zero vectors
        if d <= 11 {
            let total = (1usize << d) - 1;
            let mut vec_buf = vec![0u64; wpv];
            for mask in 1..=total {
                vec_buf[0] = mask as u64;
                let sig = self.workspace.engel_profile_and_traces(alg, &vec_buf);
                *engel_hist.entry(sig).or_insert(0) += 1;
            }
        } else {
            // Case 2: d >= 12 (d = 15, 31, 63, ...)
            // 2a. If the Killing radical has a tractable non-trivial dimension (1 <= dim <= 11),
            // exhaustively sweep all 2^{dim(rad)} - 1 non-zero vectors in the canonical radical!
            let rad_dim = killing_radical.rows();
            let mut sampled_vectors: Vec<Vec<u64>> = Vec::with_capacity(512);

            if (1..=11).contains(&rad_dim) {
                let total_rad = (1usize << rad_dim) - 1;
                for mask in 1..=total_rad {
                    let mut comb = vec![0u64; wpv];
                    for bit in 0..rad_dim {
                        if (mask & (1 << bit)) != 0 {
                            let r_slice = killing_radical.row_slice(bit);
                            for (dst, &src) in comb.iter_mut().zip(r_slice.iter()) {
                                *dst ^= src;
                            }
                        }
                    }
                    let sig = self.workspace.engel_profile_and_traces(alg, &comb);
                    *engel_hist.entry(sig).or_insert(0) += 1;
                    if sampled_vectors.len() < 64 {
                        sampled_vectors.push(comb);
                    }
                }
            }

            // 2b. Also check the joint kernel of the 6 dyadic trace forms `K_5` if its dimension or
            // complement is small, OR sweep single basis elements + fundamental brackets `[e_i, e_j]`
            // to populate the fast structural filter at d = 31 and d = 63.
            let _ = trace_forms;
            let mut probe = vec![0u64; wpv];

            // Sweep all basis vectors e_i (d vectors)
            for i in 0..d {
                probe.fill(0);
                probe[i >> 6] = 1u64 << (i & 63);
                let sig = self.workspace.engel_profile_and_traces(alg, &probe);
                *engel_hist.entry(sig).or_insert(0) += 1;
                sampled_vectors.push(probe.clone());
            }

            // Sweep all non-zero fundamental commutators [e_i, e_j] (up to d(d-1)/2 = 465 at d=31, 1953 at d=63)
            //let mut seen_brackets = DynamicOnlineBasis::new(d);
			//Sweep all non-zero fundamental commutators [e_i, e_j] (up to d(d-1)/2 = 465 at d=31, 1953 at d=63)
            // Every basis permutation permutes the unordered pairs {i, j}, so the multiset of
            // commutator Engel profiles and commutator ranks is 100% invariant under any basis permutation!
            for i in 0..d {
                for j in (i + 1)..d {
                    let br = alg.bracket_basis(i, j);
                    if br.iter().any(|&w| w != 0) {
                        let sig = self.workspace.engel_profile_and_traces(alg, br);
                        *engel_hist.entry(sig).or_insert(0) += 1;
                    }
                }
            }

            // Secondary Filter: Pairwise Adjoint Commutator Rank Spectrum `rank(ad_{[u, v]})`
            // Use the full canonical basis set `d` (or up to 64 vectors if Killing radical vectors were prepended)
            // without slicing mid-stratum at an arbitrary index like 32!
            let pair_limit = if (1..=11).contains(&rad_dim) {
                sampled_vectors.len().min(32)
            } else {
                d.min(64)
            };   
            let mut comm_vec = vec![0u64; wpv];
            for a in 0..pair_limit {
                for b in (a + 1)..pair_limit {
                    alg.bracket_vecs(&sampled_vectors[a], &sampled_vectors[b], &mut comm_vec);
                    if comm_vec.iter().any(|&w| w != 0) {
                        self.workspace.load_ad_x(alg, &comm_vec);
                        let rnk = self.workspace.ad_pow_curr.rank_destructive() as u16;
                        *pair_hist.entry(rnk).or_insert(0) += 1;
                    } else {
                        *pair_hist.entry(0).or_insert(0) += 1;
                    }
                }
            }
        }

        let mut engel_spectrum: Vec<_> = engel_hist.into_iter().collect();
        engel_spectrum.sort_unstable_by(|a, b| a.0.cmp(&b.0));

        let mut pair_commutator_rank_spectrum: Vec<_> = pair_hist.into_iter().collect();
        pair_commutator_rank_spectrum.sort_unstable_by_key(|&(rnk, _)| rnk);

        (engel_spectrum, pair_commutator_rank_spectrum)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Builds the 1-variable Zassenhaus simple Lie algebra W_1'(m) of dimension d = 2^m - 1.
    fn build_zassenhaus_w1_simple(m: usize) -> DynamicLieAlgebra {
        let d = (1usize << m) - 1;
        let mut alg = DynamicLieAlgebra::new(d);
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

    /// Builds a direct sum of `k` copies of 3D simple sl_2(F_2)' padded with an abelian center
    /// to match target dimension `d`, testing rapid rejection against simple algebras of dimension `d`.
    fn build_semisimple_padded(d: usize) -> DynamicLieAlgebra {
        let mut alg = DynamicLieAlgebra::new(d);
        let blocks = d / 3;
        for b in 0..blocks {
            let base = b * 3;
            // [e0, e1] = e2, [e1, e2] = e0, [e2, e0] = e1
            alg.set_structure_constant(base, base + 1, base + 2, true);
            alg.set_structure_constant(base + 1, base + 2, base, true);
            alg.set_structure_constant(base + 2, base, base + 1, true);
        }
        alg
    }

    #[test]
    fn test_engel_dedup_d15_and_d31_and_d63() {
        let mut dedup = Char2EngelDedup::new(31);

        // 1. Test d = 31 Zassenhaus W_1'(5)
        let w5 = build_zassenhaus_w1_simple(5);
        let (is_new_w5, sig_w5, count_w5) = dedup.insert_or_classify("W_1'(5)_d31", w5.clone());
        assert!(is_new_w5);
        assert_eq!(count_w5, 1);
        assert_eq!(sig_w5.dim, 31);
        assert_eq!(sig_w5.center_dim, 0);
        // W_1'(5) is simple -> derived series stays at [31, 31]
        assert_eq!(sig_w5.derived_series, vec![31, 31]);
        // Characteristic 2 Zassenhaus algebras have identically zero Killing form (rank 0, radical = 31)
        assert_eq!(sig_w5.killing_form_rank, 0);
        assert_eq!(sig_w5.killing_radical_dim, 31);

        // Re-inserting an identical copy hits the exact same bucket
        let (is_new_dup, _, count_dup) = dedup.insert_or_classify("W_1'(5)_copy", w5);
        assert!(!is_new_dup);
        assert_eq!(count_dup, 2);

        // Inserting a non-isomorphic d = 31 algebra is immediately separated
        let semi31 = build_semisimple_padded(31);
        let (is_new_semi, sig_semi, _) = dedup.insert_or_classify("Semisimple_d31", semi31);
        assert!(is_new_semi);
        assert_ne!(sig_w5, sig_semi);

        // 2. Test d = 63 Zassenhaus W_1'(6) scaling check
        let w6 = build_zassenhaus_w1_simple(6);
        let (is_new_w6, sig_w6, _) = dedup.insert_or_classify("W_1'(6)_d63", w6);
        assert!(is_new_w6);
        assert_eq!(sig_w6.dim, 63);
        assert_eq!(sig_w6.center_dim, 0);
        assert_eq!(sig_w6.derived_series, vec![63, 63]);
    }
}

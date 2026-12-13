use rayon::prelude::*;
use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use crate::char2_engel_dedup::{Char2EngelDedup, Char2EngelSignature};
use crate::lie_invariants_dyn::DynamicLieAlgebra;

/// Deterministic prime generator for Halton low-discrepancy sequences.
/// Generates and caches the first 16,384 primes on first access.
#[inline]
pub fn get_prime(idx: usize) -> usize {
    use std::sync::OnceLock;
    static PRIMES: OnceLock<Vec<usize>> = OnceLock::new();
    let primes = PRIMES.get_or_init(|| {
        let mut p = Vec::with_capacity(16384);
        let mut cand = 2usize;
        while p.len() < 16384 {
            let mut is_p = true;
            let mut d = 2usize;
            while d * d <= cand {
                if cand % d == 0 {
                    is_p = false;
                    break;
                }
                d += 1;
            }
            if is_p {
                p.push(cand);
            }
            cand += 1;
        }
        p
    });
    primes[idx % primes.len()]
}

/// Computes the van der Corput / Halton radical-inverse value in (0, 1) for `index` in `base`.
#[inline]
pub fn halton_seq(mut index: usize, base: usize) -> f64 {
    let mut f = 1.0;
    let mut r = 0.0;
    let b_f64 = base as f64;
    while index > 0 {
        f /= b_f64;
        r += f * ((index % base) as f64);
        index /= base;
    }
    r
}

/// Builds the 1-variable Zassenhaus simple Lie algebra W_1'(m) of dimension d = 2^m - 1 over GF(2).
pub fn build_zassenhaus_w1_simple(m: usize) -> DynamicLieAlgebra {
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

/// Exact RREF bit-matrix sieve for the 2-coboundary subspace B^2(L, L) = Im(\delta_1).
/// Flattens the \binom{d}{2} * d alternating structure constant tensor into a contiguous
/// bit-vector and projects out all GL(d, GF(2)) basis shears in O(rank(B^2) * words) time.
pub struct CoboundarySieve {
    dim: usize,
    num_slots: usize,
    words_per_cocycle: usize,
    /// Pivot bit index -> RREF row vector of length `words_per_cocycle`
    pivots: Vec<(usize, Vec<u64>)>,
}

impl CoboundarySieve {
    /// Builds the exact RREF basis of B^2(L, L) spanned by all d^2 elementary matrices E_{a,b} in gl(d, GF(2)).
    pub fn build(base_alg: &DynamicLieAlgebra) -> Self {
        let d = base_alg.dim();
        let num_pairs = d * (d - 1) / 2;
        let num_slots = num_pairs * d;
        let words_per_cocycle = (num_slots + 63) / 64;

        let mut sieve = Self {
            dim: d,
            num_slots,
            words_per_cocycle,
            pivots: Vec::with_capacity(d * d),
        };

        let mut row = vec![0u64; words_per_cocycle];

        for a in 0..d {
            for b in 0..d {
                row.fill(0);
                let mut pair_idx = 0usize;

                for i in 0..d {
                    for j in (i + 1)..d {
                        let slot_base = pair_idx * d;

                        // Term 1: E_{a,b}([e_i, e_j])
                        if base_alg.get_structure_constant(i, j, b) {
                            let bit = slot_base + a;
                            row[bit >> 6] ^= 1u64 << (bit & 63);
                        }

                        // Term 2: [E_{a,b}(e_i), e_j]
                        if i == b && a != j {
                            for k in 0..d {
                                let c = if a < j {
                                    base_alg.get_structure_constant(a, j, k)
                                } else {
                                    base_alg.get_structure_constant(j, a, k)
                                };
                                if c {
                                    let bit = slot_base + k;
                                    row[bit >> 6] ^= 1u64 << (bit & 63);
                                }
                            }
                        }

                        // Term 3: [e_i, E_{a,b}(e_j)]
                        if j == b && i != a {
                            for k in 0..d {
                                let c = if i < a {
                                    base_alg.get_structure_constant(i, a, k)
                                } else {
                                    base_alg.get_structure_constant(a, i, k)
                                };
                                if c {
                                    let bit = slot_base + k;
                                    row[bit >> 6] ^= 1u64 << (bit & 63);
                                }
                            }
                        }

                        pair_idx += 1;
                    }
                }

                sieve.insert_row(&mut row);
            }
        }

        sieve
    }

    #[inline]
    pub fn rank(&self) -> usize {
        self.pivots.len()
    }

    #[inline]
    pub fn num_slots(&self) -> usize {
        self.num_slots
    }

    fn insert_row(&mut self, row: &mut [u64]) {
        for (piv_bit, piv_row) in &self.pivots {
            if (row[piv_bit >> 6] >> (piv_bit & 63)) & 1 != 0 {
                for (dst, &src) in row.iter_mut().zip(piv_row.iter()) {
                    *dst ^= src;
                }
            }
        }

        if let Some(lead_bit) = Self::first_set_bit(row) {
            let pos = self
                .pivots
                .binary_search_by_key(&lead_bit, |&(b, _)| b)
                .unwrap_err();
            self.pivots.insert(pos, (lead_bit, row.to_vec()));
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

    /// Returns `true` if `candidate \oplus base_alg` lies inside B^2(L, L).
    pub fn is_trivial_coboundary(
        &self,
        base_alg: &DynamicLieAlgebra,
        candidate: &DynamicLieAlgebra,
    ) -> bool {
        let d = self.dim;
        let mut diff = vec![0u64; self.words_per_cocycle];
        let mut pair_idx = 0usize;

        for i in 0..d {
            for j in (i + 1)..d {
                let slot_base = pair_idx * d;
                for k in 0..d {
                    if base_alg.get_structure_constant(i, j, k)
                        ^ candidate.get_structure_constant(i, j, k)
                    {
                        let bit = slot_base + k;
                        diff[bit >> 6] ^= 1u64 << (bit & 63);
                    }
                }
                pair_idx += 1;
            }
        }

        for (piv_bit, piv_row) in &self.pivots {
            if (diff[piv_bit >> 6] >> (piv_bit & 63)) & 1 != 0 {
                for (dst, &src) in diff.iter_mut().zip(piv_row.iter()) {
                    *dst ^= src;
                }
            }
        }

        diff.iter().all(|&w| w == 0)
    }
}

/// Checks whether two signatures share identical strict GL(d, GF(2)) subspace invariants.
#[inline]
pub fn same_strict_gl_invariants(
    sig_a: &Char2EngelSignature,
    der_a: usize,
    sig_b: &Char2EngelSignature,
    der_b: usize,
) -> bool {
    der_a == der_b
        && sig_a.dim == sig_b.dim
        && sig_a.center_dim == sig_b.center_dim
        && sig_a.derived_series == sig_b.derived_series
        && sig_a.lower_central_series == sig_b.lower_central_series
        && sig_a.dyadic_trace_kernel_dims == sig_b.dyadic_trace_kernel_dims
        && sig_a.killing_form_rank == sig_b.killing_form_rank
        && sig_a.killing_radical_dim == sig_b.killing_radical_dim
}

/// Parallel QMC deformation sweep with exact B^2(L, L) coboundary filtering.
pub fn run_lds_deformation_sweep_with_base(
    base_alg: &DynamicLieAlgebra,
    num_trials: usize,
    mutation_threshold: f64,
) -> (usize, usize, usize) {
    let d = base_alg.dim();
    let mut init_dedup = Char2EngelDedup::new(d);
    let base_sig = init_dedup.compute_signature(base_alg);
    let (base_der_dim, _) = base_alg.derivation_algebra(false);

    let coboundary_sieve = CoboundarySieve::build(base_alg);
    let expected_b2_rank = (d * d).saturating_sub(base_der_dim);
    println!(
        "[CoboundarySieve d={}] RREF rank(B^2) = {} (expected d^2 - der_dim = {} - {} = {}) across {} slots",
        d,
        coboundary_sieve.rank(),
        d * d,
        base_der_dim,
        expected_b2_rank,
        coboundary_sieve.num_slots()
    );
    debug_assert_eq!(
        coboundary_sieve.rank(),
        expected_b2_rank,
        "Rank-Nullity violation on delta_1: rank(B^2) + dim(Der(L)) != d^2"
    );

    let dedup = Mutex::new(init_dedup);
    let signature_histogram: Mutex<HashMap<Char2EngelSignature, (usize, usize, usize)>> =
        Mutex::new(HashMap::new());
    let jacobi_survivors = AtomicUsize::new(0);
    let coboundary_rejects = AtomicUsize::new(0);
    let completed_trials = AtomicUsize::new(0);
    let print_interval = (num_trials / 20).max(1);

    (0..num_trials).into_par_iter().for_each(|trial| {
        let mut candidate = base_alg.clone();
        let mut mutated = false;

        if trial % 2 == 1 {
            let shift = (trial / 2) % d;
            let stride = ((trial / (2 * d)) % 4) + 1;
            let phase = (trial / (8 * d)) % d;
            for i in 0..d {
                for j in (i + 1)..d {
                    if ((i ^ j).wrapping_add(phase)) % stride == 0 {
                        let prime_base = get_prime((i * d + j) % 1024);
                        let lds_val = halton_seq(trial + 1, prime_base);
                        if lds_val < mutation_threshold * 8.0 {
                            let target_k = (i + j + shift) % d;
                            let cur = candidate.get_structure_constant(i, j, target_k);
                            candidate.set_structure_constant(i, j, target_k, !cur);
                            mutated = true;
                        }
                    }
                }
            }
        } else {
            let mut coord_idx = 0;
            for i in 0..d {
                for j in (i + 1)..d {
                    for k in 0..d {
                        let prime_base = get_prime(coord_idx);
                        let lds_val = halton_seq(trial + 1, prime_base);
                        if lds_val < mutation_threshold {
                            let cur = base_alg.get_structure_constant(i, j, k);
                            candidate.set_structure_constant(i, j, k, !cur);
                            mutated = true;
                        }
                        coord_idx += 1;
                    }
                }
            }
        }

        if mutated && candidate.verify_jacobi() {
            jacobi_survivors.fetch_add(1, Ordering::Relaxed);

            if coboundary_sieve.is_trivial_coboundary(base_alg, &candidate) {
                coboundary_rejects.fetch_add(1, Ordering::Relaxed);
            } else {
                let (der_dim, _) = candidate.derivation_algebra(false);
                let sig = {
                    let mut d_lock = dedup.lock().unwrap();
                    d_lock.compute_signature(&candidate)
                };

                let mut hist = signature_histogram.lock().unwrap();
                let is_brand_new = !hist.contains_key(&sig);
                let changes_gl_invariants =
                    !same_strict_gl_invariants(&sig, der_dim, &base_sig, base_der_dim);

                if is_brand_new && (sig != base_sig || changes_gl_invariants) {
                    let class_id = hist.len() + 1;
                    let tag = if changes_gl_invariants {
                        "TrueCohomology"
                    } else {
                        "NonLinShear"
                    };
                    let label = format!("LDS_d{}_{}_Class_{}", d, tag, class_id);
                    let _ = export_algebra_to_json(&label, &candidate, &sig, der_dim, trial);
                    println!(
                        "[d={} DISCOVERY] {} at trial {} | DerDim: {} (base {}) | Derived: {:?} | KillRad: {}",
                        d,
                        label,
                        trial,
                        der_dim,
                        base_der_dim,
                        sig.derived_series,
                        sig.killing_radical_dim
                    );
                }

                let entry = hist.entry(sig).or_insert((0, trial, der_dim));
                entry.0 += 1;
            }
        }

        let finished = completed_trials.fetch_add(1, Ordering::Relaxed) + 1;
        if finished % print_interval == 0 || finished == num_trials {
            println!(
                "[Heartbeat d={}] {}/{} ({:.0}%) | Jacobi: {} | B^2 Coboundary Rejects: {}",
                d,
                finished,
                num_trials,
                (finished as f64 / num_trials as f64) * 100.0,
                jacobi_survivors.load(Ordering::Relaxed),
                coboundary_rejects.load(Ordering::Relaxed)
            );
        }
    });

    let total_survivors = jacobi_survivors.load(Ordering::SeqCst);
    let total_b2_rejects = coboundary_rejects.load(Ordering::SeqCst);
    let final_hist = signature_histogram.into_inner().unwrap();

    println!("\n==================================================");
    println!("     d = {} COHOMOLOGY-FILTERED QMC SWEEP COMPLETE ", d);
    println!("==================================================");
    println!("Total Trials Swept         : {}", num_trials);
    println!("Jacobi Survivors           : {}", total_survivors);
    println!("Trivial B^2 Shears Filtered: {}", total_b2_rejects);
    println!(
        "Non-Coboundary Survivors   : {}",
        total_survivors.saturating_sub(total_b2_rejects)
    );
    println!("Unique Non-B^2 Classes     : {}", final_hist.len());
    println!("--------------------------------------------------");

    (total_survivors, total_b2_rejects, final_hist.len())
}

/// 1-argument entry point for the d = 15 (W_1'(4)) QMC deformation sweep called by existing tests.
pub fn run_lds_deformation_sweep(num_trials: usize) {
    let base_alg = build_zassenhaus_w1_simple(4);
    let _ = run_lds_deformation_sweep_with_base(&base_alg, num_trials, 0.0012);
}


/// Loads the serialized Deform Class #1 (DerDim = 22) JSON file as a new base,
/// and runs 50,000 second-order stochastic perturbation trials outward from it.
/// Loads the serialized Deform Class #1 (DerDim = 22) JSON file as a new base,
/// and runs 50,000 second-order stochastic perturbation trials outward from it.
pub fn run_second_order_perturbation_sweep(json_filename: &str) {
    let path = format!("discoveries/{}", json_filename);
    let content = match fs::read_to_string(&path) {
        Ok(c) => c,
        Err(_) => {
            println!("Could not load attractor file at `{}`. Ensure filename is correct.", path);
            return;
        }
    };

    let dim = 15;
    let mut attractor_alg = DynamicLieAlgebra::new(dim);

    // Parse structure constants from the saved JSON
    if let Some(start_idx) = content.find("\"structure_constants\": [") {
        let sc_section = &content[start_idx..];
        for line in sc_section.lines() {
            if line.contains("\"i\":") && line.contains("\"j\":") && line.contains("\"k\":") {
                let i_val = extract_json_field_usize_local(line, "\"i\":");
                let j_val = extract_json_field_usize_local(line, "\"j\":");
                let k_val = extract_json_field_usize_local(line, "\"k\":");

                if let (Some(i), Some(j), Some(k)) = (i_val, j_val, k_val) {
                    attractor_alg.set_structure_constant(i, j, k, true);
                }
            }
        }
    }

    let (base_der_dim, _) = attractor_alg.derivation_algebra(false);
    println!("Loaded Attractor Base from `{}` | DerDim: {}", json_filename, base_der_dim);
    println!("Launching 50,000 Second-Order Perturbation Trials...");

    let mut dedup = Char2EngelDedup::new(dim);
    let (_is_new, base_sig, _) = dedup.insert_or_classify("Attractor_Base", attractor_alg.clone());

    let mut rng_state = 0x999111333777555bu64;
    let mut next_u64 = || {
        rng_state ^= rng_state << 13;
        rng_state ^= rng_state >> 7;
        rng_state ^= rng_state << 17;
        rng_state
    };

    let threshold = (0.0005 * u64::MAX as f64) as u64;
    let num_trials = 50_000;
    let mut jacobi_survivors = 0;
    
    let mut signature_histogram: HashMap<Char2EngelSignature, (usize, usize, usize)> = HashMap::new();

    for trial in 0..num_trials {
        let mut candidate = attractor_alg.clone();
        let mut mutated = false;

        for i in 0..dim {
            for j in (i + 1)..dim {
                for k in 0..dim {
                    if next_u64() < threshold {
                        let current_val = attractor_alg.get_structure_constant(i, j, k);
                        candidate.set_structure_constant(i, j, k, !current_val);
                        mutated = true;
                    }
                }
            }
        }

        if !mutated {
            continue;
        }

        if candidate.verify_jacobi() {
            jacobi_survivors += 1;
            let (der_dim, _) = candidate.derivation_algebra(false);
            let sig = dedup.compute_signature(&candidate);

            let is_brand_new = !signature_histogram.contains_key(&sig);
            if is_brand_new && sig != base_sig {
                let class_id = signature_histogram.len() + 1;
                let label = format!("SecondOrder_Class_{}", class_id);
                let _ = crate::deform_driver::export_algebra_to_json(&label, &candidate, &sig, der_dim, trial);
                println!("[Second-Order Discovery] New class found at trial {} (DerDim: {})", trial, der_dim);
            }

            let entry = signature_histogram.entry(sig).or_insert((0, trial, der_dim));
            entry.0 += 1;
        }

        if (trial + 1) % 12_500 == 0 {
            println!("Progress: {} / {} trials completed...", trial + 1, num_trials);
        }
    }

    println!("\n==================================================");
    println!("     SECOND-ORDER PERTURBATION SWEEP COMPLETE     ");
    println!("==================================================");
    println!("Total Trials Swept      : {}", num_trials);
    println!("Jacobi Survivors        : {}", jacobi_survivors);
    println!("Unique Signature Classes: {}", signature_histogram.len());
    println!("--------------------------------------------------");
    println!("{:<6} | {:<8} | {:<12} | {:<10}", "Class", "DerDim", "Frequency", "First Trial");
    println!("{}", "-".repeat(45));

    let mut sorted_classes: Vec<_> = signature_histogram.into_iter().collect();
    sorted_classes.sort_unstable_by(|a, b| b.1.0.cmp(&a.1.0));

    for (idx, (sig, (count, first_trial, der_dim))) in sorted_classes.iter().enumerate() {
        let is_base = sig == &base_sig;
        let tag = if is_base { " (ATTRACTOR BASE)" } else { "" };
        println!(
            "{:<6} | {:<8} | {:<12} | {:<10}{}",
            format!("#{}", idx + 1),
            der_dim,
            count,
            first_trial,
            tag
        );
    }
    println!("==================================================\n");
}

fn extract_json_field_usize_local(text: &str, field_key: &str) -> Option<usize> {
    let idx = text.find(field_key)?;
    let remainder = &text[idx + field_key.len()..]; // Fixed range syntax here
    let end_idx = remainder.find(|c: char| !c.is_ascii_digit() && c != ' ')?;
    let num_str = remainder[..end_idx].trim();
    num_str.parse().ok()
}

/// Loads all JSON discovery files, computes their Engel rank signatures,
/// and groups them into cross-file isomorphism/equivalence classes.
pub fn cluster_discoveries_by_signature() {
    let dir_path = "discoveries";
    let paths = match fs::read_dir(dir_path) {
        Ok(p) => p,
        Err(_) => {
            println!("No `discoveries/` directory found. Run a deformation sweep first.");
            return;
        }
    };

    let mut dedup = Char2EngelDedup::new(15);
    // Map Signature -> Vec<Filename>
    let mut signature_clusters: HashMap<Char2EngelSignature, Vec<String>> = HashMap::new();
    let mut total_clustered = 0;

    for path_res in paths {
        let path = match path_res {
            Ok(p) => p.path(),
            Err(_) => continue,
        };

        if path.extension().and_then(|s| s.to_str()) == Some("json") {
            let filename = path.file_name().unwrap().to_string_lossy().to_string();
            let content = match fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };

            // Skip multi-record registries, manifests, and audit JSONs that are not single-algebra exports
            if !content.contains("\"derivation_dimension\":") || !content.contains("\"structure_constants\":") {
                continue;
            }

            let dim = extract_json_field_usize(&content, "\"dimension\":").unwrap_or(15);
            if dim > 64 {
                continue;
            }
            let mut alg = DynamicLieAlgebra::new(dim);

            if let Some(start_idx) = content.find("\"structure_constants\": [") {
                let sc_section = &content[start_idx..];
                for line in sc_section.lines() {
                    if line.contains("\"i\":") && line.contains("\"j\":") && line.contains("\"k\":") {
                        let i_val = extract_json_field_usize(line, "\"i\":");
                        let j_val = extract_json_field_usize(line, "\"j\":");
                        let k_val = extract_json_field_usize(line, "\"k\":");

                        if let (Some(i), Some(j), Some(k)) = (i_val, j_val, k_val) {
                            alg.set_structure_constant(i, j, k, true);
                        }
                    }
                }
            }

            let sig = dedup.compute_signature(&alg);
            signature_clusters.entry(sig).or_default().push(filename);
            total_clustered += 1;
        }
    }

    println!("\n==================================================");
    println!("      ENGEL SIGNATURE ISOMORPHISM CLUSTERS        ");
    println!("==================================================");
    println!("Total Files Processed   : {}", total_clustered);
    println!("Unique Isomorphism Classes: {}", signature_clusters.len());
    println!("--------------------------------------------------");

    for (idx, (sig, files)) in signature_clusters.iter().enumerate() {
        // Compute derivation dimension for sample algebra in cluster
        //let mut sample_alg = DynamicLieAlgebra::new(15);
        // (For reporting, we parse or inspect der_dim from files or re-verify)
        println!("Cluster #{:<2} | File Count: {:<4} | Derived Series: {:?}", idx + 1, files.len(), sig.derived_series);
        println!("  -> Representative files (up to 3):");
        for f in files.iter().take(3) {
             println!("     * {}", f);
        }
        if files.len() > 3 {
             println!("     * ... and {} more files", files.len() - 3);
        }
        println!("{}", "-".repeat(50));
    }
    println!("==================================================\n");
}

/// Loads all JSON discovery files from the discoveries/ directory,
/// reconstructs the Lie algebras, and cross-verifies their signatures.
pub fn verify_discovery_json_files() {
    let dir_path = "discoveries";
    let paths = match fs::read_dir(dir_path) {
        Ok(p) => p,
        Err(_) => {
            println!("No `discoveries/` directory found. Run a deformation sweep first.");
            return;
        }
    };

    let mut total_loaded = 0;
    //let mut dedup_verifier = Char2EngelDedup::new(15);

    println!("\n==================================================");
    println!("       DISCOVERY JSON INVARIANT VERIFICATION      ");
    println!("==================================================");
    println!("{:<35} | {:<8} | {:<10}", "Discovery File", "DerDim", "Verification");
    println!("{}", "-".repeat(60));

    for path_res in paths {
        let path = match path_res {
            Ok(p) => p.path(),
            Err(_) => continue,
        };

        if path.extension().and_then(|s| s.to_str()) == Some("json") {
            let filename = path.file_name().unwrap().to_string_lossy().to_string();
            let content = match fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };

            // Skip multi-record registries, manifests, and audit JSONs that are not single-algebra exports
            if !content.contains("\"derivation_dimension\":") || !content.contains("\"structure_constants\":") {
                continue;
            }

            // Lightweight manual JSON extraction for dimension and derivation dimension
            let dim = extract_json_field_usize(&content, "\"dimension\":").unwrap_or(15);
            let der_dim = extract_json_field_usize(&content, "\"derivation_dimension\":").unwrap_or(0);

            let mut alg = DynamicLieAlgebra::new(dim);

            // Parse structure constants array
            if let Some(start_idx) = content.find("\"structure_constants\": [") {
                let sc_section = &content[start_idx..];
                for line in sc_section.lines() {
                    if line.contains("\"i\":") && line.contains("\"j\":") && line.contains("\"k\":") {
                        let i_val = extract_json_field_usize(line, "\"i\":");
                        let j_val = extract_json_field_usize(line, "\"j\":");
                        let k_val = extract_json_field_usize(line, "\"k\":");

                        if let (Some(i), Some(j), Some(k)) = (i_val, j_val, k_val) {
                            alg.set_structure_constant(i, j, k, true);
                        }
                    }
                }
            }

            // Cross-verify invariants and Jacobi identity
            let is_valid_jacobi = alg.verify_jacobi();
            //let sig = dedup_verifier.compute_signature(&alg);
            // SKIP dense derivation_algebra(false) for dim > 64 (avoids 136.9 GB OOM)
            let status = if alg.dim() > 64 {
                if is_valid_jacobi {
                    "PASS (Valid, der skipped d>64)"
                } else {
                    "FAIL (Jacobi)"
                }
            } else {
                let (recomputed_der_dim, _) = alg.derivation_algebra(false);
                if is_valid_jacobi && recomputed_der_dim == der_dim {
                    "PASS (Valid)"
                } else {
                    "FAIL (Mismatch)"
                }
            };

            println!("{:<35} | {:<8} | {:<10}", filename, der_dim, status);
            total_loaded += 1;
        }
    }

    println!("--------------------------------------------------");
    println!("Total Discovery Files Verified: {}", total_loaded);
    println!("==================================================\n");
}

fn extract_json_field_usize(text: &str, field_key: &str) -> Option<usize> {
    let idx = text.find(field_key)?;
    let remainder = &text[idx + field_key.len()..];
    let end_idx = remainder.find(|c: char| !c.is_ascii_digit() && c != ' ')? ;
    let num_str = remainder[..end_idx].trim();
    num_str.parse().ok()
}


/// Zero-dependency JSON serializer for discovered Lie algebras
pub fn export_algebra_to_json(
    label: &str,
    alg: &DynamicLieAlgebra,
    sig: &Char2EngelSignature,
    der_dim: usize,
    trial_id: usize,
) -> std::io::Result<()> {
    fs::create_dir_all("discoveries")?;
    let safe_label = label.replace(|c: char| !c.is_alphanumeric() && c != '_', "_");
    let filename = format!("discoveries/{}_trial_{}_dim_{}.json", safe_label, trial_id, alg.dim());

    let d = alg.dim();
    let mut structure_constants_json = Vec::new();

    for i in 0..d {
        for j in (i + 1)..d {
            for k in 0..d {
                if alg.get_structure_constant(i, j, k) {
                    structure_constants_json.push(format!(
                        "    {{\"i\": {}, \"j\": {}, \"k\": {}}}",
                        i, j, k
                    ));
                }
            }
        }
    }

    let json_content = format!(
        r#"{{
  "label": "{}",
  "trial_id": {},
  "dimension": {},
  "center_dimension": {},
  "derived_dimension": {},
  "derivation_dimension": {},
  "killing_form_rank": {},
  "killing_radical_dim": {},
  "derived_series": {:?},
  "lower_central_series": {:?},
  "structure_constants_count": {},
  "structure_constants": [
{}
  ]
}}"#,
        label,
        trial_id,
        d,
        sig.center_dim,
        sig.derived_series.first().unwrap_or(&0),
        der_dim,
        sig.killing_form_rank,
        sig.killing_radical_dim,
        sig.derived_series,
        sig.lower_central_series,
        structure_constants_json.len(),
        structure_constants_json.join(",\n")
    );

    fs::write(Path::new(&filename), json_content)?;
    println!("[Persisted] Exported algebra signature to `{}`", filename);
    Ok(())
}
pub fn run_cataloging_sweep_10k(custom_seed: Option<u64>) {
    let m = 4;
    let d = (1usize << m) - 1; // 15
    let mut base_alg = DynamicLieAlgebra::new(d);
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
                    base_alg.set_structure_constant(i, j, target, true);
                }
            }
        }
    }

    let mut dedup = Char2EngelDedup::new(d);
    let (_is_new, base_sig, _) = dedup.insert_or_classify("Base_W1_4", base_alg.clone());

    // Use seed_opt if provided, otherwise derive one from system time (nanoseconds)
    let mut rng_state = custom_seed.unwrap_or_else(|| {
        std::time::Instant::now().elapsed().as_nanos() as u64
    });

    println!("Launching 500,000-trial deformation sweep with seed: {:#x}", rng_state);
    // ... rest of the function ...

    let mut next_u64 = || {
        rng_state ^= rng_state << 13;
        rng_state ^= rng_state >> 7;
        rng_state ^= rng_state << 17;
        rng_state
    };

    let threshold = (0.0005 * u64::MAX as f64) as u64;
    let num_trials = 500_000;
    let mut jacobi_survivors = 0;
    
    let mut signature_histogram: HashMap<Char2EngelSignature, (usize, usize, usize)> = HashMap::new();

    for trial in 0..num_trials {
        let mut candidate = base_alg.clone();
        let mut mutated = false;

        for i in 0..d {
            for j in (i + 1)..d {
                for k in 0..d {
                    if next_u64() < threshold {
                        let current_val = base_alg.get_structure_constant(i, j, k);
                        candidate.set_structure_constant(i, j, k, !current_val);
                        mutated = true;
                    }
                }
            }
        }

        if !mutated {
            continue;
        }

        if candidate.verify_jacobi() {
            jacobi_survivors += 1;
            let (der_dim, _) = candidate.derivation_algebra(false);
            let sig = dedup.compute_signature(&candidate);

            let is_brand_new = !signature_histogram.contains_key(&sig);
            if is_brand_new {
                let class_id = signature_histogram.len() + 1;
                let label = if sig == base_sig {
                    "Base_W1_4".to_string()
                } else {
                    format!("Deform_Class_{}", class_id)
                };
                let _ = export_algebra_to_json(&label, &candidate, &sig, der_dim, trial);
                if sig != base_sig {
                    println!("[Discovered & Saved] New signature class found at trial {} (DerDim: {})", trial, der_dim);
                }
            }

            let entry = signature_histogram.entry(sig).or_insert((0, trial, der_dim));
            entry.0 += 1;
        }

        if (trial + 1) % 25_000 == 0 {
            println!("Progress: {} / {} trials completed...", trial + 1, num_trials);
        }
    }

    println!("\n==================================================");
    println!("      100,000-TRIAL CATALOG & AUTO-EXPORT COMPLETE ");
    println!("==================================================");
    println!("Total Trials Swept      : {}", num_trials);
    println!("Jacobi Survivors        : {}", jacobi_survivors);
    println!("Unique Signature Classes: {}", signature_histogram.len());
    println!("--------------------------------------------------");
    println!("{:<6} | {:<8} | {:<12} | {:<10}", "Class", "DerDim", "Frequency", "First Trial");
    println!("{}", "-".repeat(45));

    let mut sorted_classes: Vec<_> = signature_histogram.into_iter().collect();
    sorted_classes.sort_unstable_by(|a, b| b.1.0.cmp(&a.1.0));

    for (idx, (sig, (count, first_trial, der_dim))) in sorted_classes.iter().enumerate() {
        let is_base = sig == &base_sig;
        let tag = if is_base { " (BASE W_1'(4))" } else { "" };
        println!(
            "{:<6} | {:<8} | {:<12} | {:<10}{}",
            format!("#{}", idx + 1),
            der_dim,
            count,
            first_trial,
            tag
        );
    }
    println!("==================================================\n");
}
/// Re-runs Trial 13 deterministically, extracts the candidate algebra,
/// and prints its complete structural invariants and derivation dimension.
pub fn inspect_trial_13(custom_seed: Option<u64>) {
    let m = 4;
    let d = (1usize << m) - 1; // 15
    let mut base_alg = DynamicLieAlgebra::new(d);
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
                    base_alg.set_structure_constant(i, j, target, true);
                }
            }
        }
    }

    // Replay PRNG state to reach Trial 13 exactly
    let mut rng_state = custom_seed.unwrap_or_else(|| {
        std::time::Instant::now().elapsed().as_nanos() as u64
    });
    
    
    let mut next_u64 = || {
        rng_state ^= rng_state << 13;
        rng_state ^= rng_state >> 7;
        rng_state ^= rng_state << 17;
        rng_state
    };

    let threshold = (0.0005 * u64::MAX as f64) as u64;
    let mut trial_13_alg = None;

    for trial in 0..14 {
        let mut candidate = base_alg.clone();
        let mut mutated = false;

        for i in 0..d {
            for j in (i + 1)..d {
                for k in 0..d {
                    if next_u64() < threshold {
                        let current_val = base_alg.get_structure_constant(i, j, k);
                        candidate.set_structure_constant(i, j, k, !current_val);
                        mutated = true;
                    }
                }
            }
        }

        if mutated && candidate.verify_jacobi() {
            if trial == 13 {
                trial_13_alg = Some(candidate);
                break;
            }
        }
    }

    let alg_13 = match trial_13_alg {
        Some(a) => a,
        None => {
            println!("Trial 13 did not survive Jacobi verification with this PRNG seed sequence.");
            return;
        }
    };

    // Compute invariants for Base vs. Trial 13
    let base_inv = base_alg.compute_structural_invariants();
    let (base_der_dim, _) = base_alg.derivation_algebra(false);

    let t13_inv = alg_13.compute_structural_invariants();
    let (t13_der_dim, _) = alg_13.derivation_algebra(false);

    println!("\n==================================================");
    println!("          TRIAL 13 DEFORMATION INSPECTION         ");
    println!("==================================================");
    println!("{:<25} | {:<12} | {:<12}", "Invariant Property", "Base W_1'(4)", "Trial 13 Deform");
    println!("{}", "-".repeat(55));
    println!("{:<25} | {:<12} | {:<12}", "Dimension (d)", base_inv.dim, t13_inv.dim);
    println!("{:<25} | {:<12} | {:<12}", "Center dim Z(L)", base_inv.center_dim, t13_inv.center_dim);
    println!("{:<25} | {:<12} | {:<12}", "Derived dim [L,L]", base_inv.derived_dim, t13_inv.derived_dim);
    println!("{:<25} | {:<12} | {:<12}", "Inner Derivation dim", base_inv.inner_der_dim, t13_inv.inner_der_dim);
    println!("{:<25} | {:<12} | {:<12}", "Total Derivation dim", base_der_dim, t13_der_dim);
    println!("{:<25} | {:<12} | {:<12}", "Outer Derivation dim", base_inv.outer_der_dim, t13_inv.outer_der_dim);

    let mut dedup = Char2EngelDedup::new(d);
    let sig_base = dedup.compute_signature(&base_alg);
    let sig_13 = dedup.compute_signature(&alg_13);

    println!("{:<25} | {:<12} | {:<12}", "Killing Rank", sig_base.killing_form_rank, sig_13.killing_form_rank);
    println!("{:<25} | {:<12} | {:<12}", "Killing Radical dim", sig_base.killing_radical_dim, sig_13.killing_radical_dim);
    println!("--------------------------------------------------");
    if sig_base == sig_13 {
        println!("Status: Trial 13 is an ISOMORPHIC RELABELING of base W_1'(4).");
    } else {
        println!("Status: Trial 13 is a NON-TRIVIAL DEFORMATION / NEW SIGNATURE CLASS!");
    }
    println!("==================================================\n");
}


/// Takes a base algebra `alg` and generates `num_trials` random bracket deformations
/// by flipping structure constants c_{i,j}^k with probability `mutation_rate`.
/// Filters survivors for Jacobi identity compliance and checks if any yield a NEW_CLASS.
pub fn run_randomized_deformations(
    base_alg: &DynamicLieAlgebra,
    num_trials: usize,
    mutation_rate_per_triple: f64,
) -> usize {
    let d = base_alg.dim();
    let mut dedup = Char2EngelDedup::new(d);
    
    // Register the base algebra first so we recognize if a perturbation just reproduces it or an isomorphism
    let (is_new, base_sig, _) = dedup.insert_or_classify("Base_Algebra", base_alg.clone());
    println!("Base algebra registered. New: {}, Signature derived.", is_new);

    let mut new_discoveries = 0;
    let mut jacobi_survivors = 0;

    // Simple xorshift64 PRNG for zero-dependency random bit generation in Rust
    let mut rng_state = 0x853c49e6748fea9bu64;
    let mut next_u64 = || {
        rng_state ^= rng_state << 13;
        rng_state ^= rng_state >> 7;
        rng_state ^= rng_state << 17;
        rng_state
    };

    let threshold = (mutation_rate_per_triple * u64::MAX as f64) as u64;

    for trial in 0..num_trials {
        let mut candidate = base_alg.clone();
        let mut mutated = false;

        // Perturb structure constants c_{i,j}^k for 0 <= i < j < d, 0 <= k < d
        for i in 0..d {
            for j in (i + 1)..d {
                for k in 0..d {
                    if next_u64() < threshold {
                        let current_val = base_alg.get_structure_constant(i, j, k);
                        candidate.set_structure_constant(i, j, k, !current_val);
                        mutated = true;
                    }
                }
            }
        }

        if !mutated {
            continue;
        }

        // Test Jacobi identity. If it fails, discard immediately.
        if candidate.verify_jacobi() {
            jacobi_survivors += 1;
            let label = format!("Deform_trial_{}", trial);
            let (is_new_class, sig, bucket_size) = dedup.insert_or_classify(label, candidate);

            if is_new_class && sig != base_sig {
                new_discoveries += 1;
                println!(
                    "[DISCOVERY!] Trial {} yielded a UNIQE NEW ALGEBRA CLASS! Dim: {}, DerDim: {}",
                    trial, d, sig.derived_series.first().unwrap_or(&0)
                );
            } else if bucket_size > 1 {
                // Isomorphic or duplicate of an existing class
            }
        }
    }

    println!(
        "Deformation sweep complete. Trials: {}, Jacobi Survivors: {}, Unique New Classes Found: {}",
        num_trials, jacobi_survivors, new_discoveries
    );
    new_discoveries
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper to build W_1'(m) for d = 15 (m=4) or d = 31 (m=5)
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

    #[test]
    fn test_deformation_search_d15() {
        let base = build_zassenhaus_w1_simple(4); // d = 15 Zassenhaus W_1'(4)
        // Run 500 trials with a very low mutation rate (e.g., 0.05% of structure constants per trial)
        let discoveries = run_randomized_deformations(&base, 500, 0.0005);
        println!("d=15 Deformation search finished with {} discoveries.", discoveries);
    }
    #[test]
    fn test_inspect_trial_13() {
        inspect_trial_13(None);
	}
	
	#[test]
    fn test_deformation_sweep_10k() {
        run_cataloging_sweep_10k(None);
    }
    #[test]
    fn test_verify_discoveries() {
        verify_discovery_json_files();
	}
	#[test]
    fn test_cluster_discoveries() {
        cluster_discoveries_by_signature();
    }
    #[test]
    fn test_second_order_sweep() {
        // Pass the filename of the verified DerDim=22 attractor
        //run_second_order_perturbation_sweep("Deform_Class_1_trial_13_dim_15.json");
        //run_second_order_perturbation_sweep("Deform_Class_7_trial_75454_dim_15.json");
        run_second_order_perturbation_sweep("SecondOrder_Class_5_trial_5315_dim_15.json");
    }
    #[test]
    fn test_lds_deformation_sweep() {
        run_lds_deformation_sweep(750_000);
    }
}

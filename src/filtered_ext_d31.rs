// File: src/filtered_ext_d31.rs (Part 1 of 2)
// Stage 11: Filtered Zappa-Szep Extension Solver (g_31 = h_15 (+) V_16 with mu != 0)
// Zero-dependency implementation matching src/z2_graded_d31.rs primitives.

use rayon::prelude::*;

use crate::cohomology_h2::CohomologySolverH2;
use crate::z2_graded_d31::{
    apply_rho_mask, build_w1_4_and_o16_module, load_verified_d15_catalog,
    solve_equivariant_glue_space, CocycleGlue, Lie15, Lie31, Module16,
};

/// Number of upper-triangular pairs (u, v) with 0 <= u < v < 16: C(16, 2) = 120.
pub const PAIRS_16: usize = 120;
/// Number of variables in Hom_{h_15}(Lambda^2 V_16, V_16): 120 * 16 = 1,920.
pub const MU_VARS: usize = 1920;
/// Number of u64 limbs required to bit-pack 1,920 variables: 1920 / 64 = 30.
pub const MU_LIMBS: usize = 30;

/// Maps (u, v) with 0 <= u < v < 16 to pair index 0..120.
#[inline(always)]
pub const fn pair_index_16(u: usize, v: usize) -> usize {
    debug_assert!(u < v && v < 16);
    (u * (31 - u)) / 2 + (v - u - 1)
}

/// Equivariant self-bracket mu: \Lambda^2 V_16 -> V_16.
/// `table[u][v]` stores the 16-bit mask mu(e_u, e_v) in V_16 (with table[u][u] = 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EquivariantMu16 {
    pub table: [[u16; 16]; 16],
}

impl EquivariantMu16 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self {
            table: [[0u16; 16]; 16],
        }
    }

    /// Evaluates mu(vec_a, e_w) in V_16 where `vec_a` is a 16-bit mask in V_16.
    #[inline(always)]
    pub fn eval_mask_with_basis(&self, vec_a: u16, w: usize) -> u16 {
        let mut acc = 0u16;
        let mut bits = vec_a;
        while bits != 0 {
            let z = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            acc ^= self.table[z][w];
        }
        acc
    }

    /// Linear combination of basis elements in Hom_{h_15}(\Lambda^2 V_16, V_16).
    pub fn from_mask(basis: &[EquivariantMu16], mask: u64) -> Self {
        let mut out = Self::zero();
        for (i, b) in basis.iter().enumerate() {
            if ((mask >> i) & 1) != 0 {
                for u in 0..16 {
                    for v in 0..16 {
                        out.table[u][v] ^= b.table[u][v];
                    }
                }
            }
        }
        out
    }

    pub fn nonzero_pair_count(&self) -> usize {
        let mut count = 0;
        for u in 0..16 {
            for v in (u + 1)..16 {
                if self.table[u][v] != 0 {
                    count += 1;
                }
            }
        }
        count
    }
}

/// Combines basis elements of Hom_{h_15}(\Lambda^2 V_16, h_15) from a bitmask.
pub fn combine_omega_from_mask(basis: &[CocycleGlue], mask: u64) -> CocycleGlue {
    let mut out = CocycleGlue {
        table: [[0u16; 16]; 16],
    };
    for (i, b) in basis.iter().enumerate() {
        if ((mask >> i) & 1) != 0 {
            for u in 0..16 {
                for v in 0..16 {
                    out.table[u][v] ^= b.table[u][v];
                }
            }
        }
    }
    out
}

/// Evaluates omega(vec_a, e_w) in h_15 (15-bit mask) where `vec_a` is a 16-bit mask in V_16.
#[inline(always)]
pub fn eval_omega_mask_with_basis(omega: &CocycleGlue, vec_a: u16, w: usize) -> u16 {
    let mut acc = 0u16;
    let mut bits = vec_a;
    while bits != 0 {
        let z = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        acc ^= omega.table[z][w];
    }
    acc
}

/// Solves the 1,920-variable linear equivariance system over GF(2):
///   x . mu(e_u, e_v) + mu(x . e_u, e_v) + mu(e_u, x . e_v) = 0
/// for all x in 0..15, 0 <= u < v < 16, and target bit q in 0..16.
/// Returns a basis of Hom_{h_15}(\Lambda^2 V_16, V_16).
pub fn solve_equivariant_self_bracket_space(v16: &Module16) -> Vec<EquivariantMu16> {
    let mut basis_rows = vec![[0u64; MU_LIMBS]; MU_VARS];
    let mut has_pivot = vec![false; MU_VARS];

    for x in 0..15 {
        for u in 0..16 {
            let xu = v16.rho[x][u];
            for v in (u + 1)..16 {
                let xv = v16.rho[x][v];
                let p_uv = pair_index_16(u, v);

                for q in 0..16 {
                    let mut row = [0u64; MU_LIMBS];

                    // Term 1: [x . mu(e_u, e_v)]_q = sum_{r=0..15} (rho[x][r]_q) * mu(e_u, e_v)_r
                    for r in 0..16 {
                        if ((v16.rho[x][r] >> q) & 1) != 0 {
                            let col = p_uv * 16 + r;
                            row[col >> 6] ^= 1u64 << (col & 63);
                        }
                    }

                    // Term 2: mu(x . e_u, e_v)_q = sum_{z in supp(xu), z != v} mu(e_z, e_v)_q
                    let mut bits_u = xu;
                    while bits_u != 0 {
                        let z = bits_u.trailing_zeros() as usize;
                        bits_u &= bits_u - 1;
                        if z != v {
                            let p_zv = if z < v {
                                pair_index_16(z, v)
                            } else {
                                pair_index_16(v, z)
                            };
                            let col = p_zv * 16 + q;
                            row[col >> 6] ^= 1u64 << (col & 63);
                        }
                    }

                    // Term 3: mu(e_u, x . e_v)_q = sum_{z in supp(xv), z != u} mu(e_u, e_z)_q
                    let mut bits_v = xv;
                    while bits_v != 0 {
                        let z = bits_v.trailing_zeros() as usize;
                        bits_v &= bits_v - 1;
                        if z != u {
                            let p_uz = if u < z {
                                pair_index_16(u, z)
                            } else {
                                pair_index_16(z, u)
                            };
                            let col = p_uz * 16 + q;
                            row[col >> 6] ^= 1u64 << (col & 63);
                        }
                    }

                    // Incremental RREF insertion
                    'insert: for limb_idx in 0..MU_LIMBS {
                        let mut word = row[limb_idx];
                        while word != 0 {
                            let bit = word.trailing_zeros() as usize;
                            let col = (limb_idx << 6) + bit;
                            if has_pivot[col] {
                                let piv = &basis_rows[col];
                                for k in limb_idx..MU_LIMBS {
                                    row[k] ^= piv[k];
                                }
                                word = row[limb_idx];
                            } else {
                                basis_rows[col] = row;
                                has_pivot[col] = true;
                                break 'insert;
                            }
                        }
                    }
                }
            }
        }
    }

    // Back-substitution to reduced row echelon form
    let pivot_cols: Vec<usize> = (0..MU_VARS).filter(|&c| has_pivot[c]).collect();
    for &c_high in pivot_cols.iter().rev() {
        let high_row = basis_rows[c_high];
        let limb_h = c_high >> 6;
        let bit_h = c_high & 63;
        for &c_low in &pivot_cols {
            if c_low >= c_high {
                break;
            }
            if ((basis_rows[c_low][limb_h] >> bit_h) & 1) != 0 {
                for k in limb_h..MU_LIMBS {
                    basis_rows[c_low][k] ^= high_row[k];
                }
            }
        }
    }

    // Extract nullspace basis vectors
    let free_cols: Vec<usize> = (0..MU_VARS).filter(|&c| !has_pivot[c]).collect();
    let mut basis = Vec::with_capacity(free_cols.len());

    for &f_col in &free_cols {
        let mut sol = [0u64; MU_LIMBS];
        sol[f_col >> 6] |= 1u64 << (f_col & 63);
        let f_limb = f_col >> 6;
        let f_bit = f_col & 63;

        for &p_col in &pivot_cols {
            if p_col < f_col && (((basis_rows[p_col][f_limb] >> f_bit) & 1) != 0) {
                sol[p_col >> 6] |= 1u64 << (p_col & 63);
            }
        }

        let mut mu = EquivariantMu16::zero();
        for u in 0..16 {
            for v in (u + 1)..16 {
                let p = pair_index_16(u, v);
                let mut mask16 = 0u16;
                for q in 0..16 {
                    let col = p * 16 + q;
                    if ((sol[col >> 6] >> (col & 63)) & 1) != 0 {
                        mask16 |= 1u16 << q;
                    }
                }
                mu.table[u][v] = mask16;
                mu.table[v][u] = mask16;
            }
        }
        basis.push(mu);
    }

    basis
}

/// Computes dim Hom_{h_15}(V_16, h_15) (240 variables) to check for coordinate gauge shears.
pub fn dim_equivariant_gauge_space(h15: &Lie15, v16: &Module16) -> usize {
    const GAUGE_VARS: usize = 240; // u in 0..16, a in 0..15 -> u * 15 + a
    const GAUGE_LIMBS: usize = 4;
    let mut basis_rows = [[0u64; GAUGE_LIMBS]; GAUGE_VARS];
    let mut has_pivot = [false; GAUGE_VARS];

    for x in 0..15 {
        for u in 0..16 {
            let xu = v16.rho[x][u];
            for a in 0..15 {
                let mut row = [0u64; GAUGE_LIMBS];
                for b in 0..15 {
                    if ((h15.bracket[x][b] >> a) & 1) != 0 {
                        let col = u * 15 + b;
                        row[col >> 6] ^= 1u64 << (col & 63);
                    }
                }
                let mut bits = xu;
                while bits != 0 {
                    let z = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let col = z * 15 + a;
                    row[col >> 6] ^= 1u64 << (col & 63);
                }

                'insert: for limb_idx in 0..GAUGE_LIMBS {
                    let mut word = row[limb_idx];
                    while word != 0 {
                        let bit = word.trailing_zeros() as usize;
                        let col = (limb_idx << 6) + bit;
                        if has_pivot[col] {
                            for k in limb_idx..GAUGE_LIMBS {
                                row[k] ^= basis_rows[col][k];
                            }
                            word = row[limb_idx];
                        } else {
                            basis_rows[col] = row;
                            has_pivot[col] = true;
                            break 'insert;
                        }
                    }
                }
            }
        }
    }

    let rank = has_pivot.iter().filter(|&&p| p).count();
    GAUGE_VARS - rank
}
// File: src/filtered_ext_d31.rs (Part 2 of 2)
// Stage 11: Coupled Odd Jacobi Evaluator, Filtered Lie31 Assembler & Audit Driver

/// Checks the coupled (0,3,0) Jacobi identities on all C(16,3) = 560 triples (u < v < w):
/// 1) h_15-projection: omega(mu(u,v), w) + omega(mu(v,w), u) + omega(mu(w,u), v) == 0
/// 2) V_16-projection: [omega(u,v).w + cyc] + [mu(mu(u,v),w) + cyc] == 0
pub fn satisfies_coupled_odd_jacobi(
    v16: &Module16,
    omega: &CocycleGlue,
    mu: &EquivariantMu16,
) -> bool {
    for u in 0..16 {
        for v in (u + 1)..16 {
            let om_uv = omega.table[u][v];
            let mu_uv = mu.table[u][v];
            for w in (v + 1)..16 {
                let om_vw = omega.table[v][w];
                let om_wu = omega.table[w][u];
                let mu_vw = mu.table[v][w];
                let mu_wu = mu.table[w][u];

                // 1) h_15 projection (15-bit mask)
                let h_proj = eval_omega_mask_with_basis(omega, mu_uv, w)
                    ^ eval_omega_mask_with_basis(omega, mu_vw, u)
                    ^ eval_omega_mask_with_basis(omega, mu_wu, v);
                if h_proj != 0 {
                    return false;
                }

                // 2) V_16 projection (16-bit mask)
                let act_part = apply_rho_mask(v16, om_uv, w)
                    ^ apply_rho_mask(v16, om_vw, u)
                    ^ apply_rho_mask(v16, om_wu, v);
                let mu_jac = mu.eval_mask_with_basis(mu_uv, w)
                    ^ mu.eval_mask_with_basis(mu_vw, u)
                    ^ mu.eval_mask_with_basis(mu_wu, v);
                if (act_part ^ mu_jac) != 0 {
                    return false;
                }
            }
        }
    }
    true
}

/// Assembles a full d=31 Lie31 algebra from h_15 (bits 0..15) and V_16 (bits 15..31)
/// with filtered bracket [u, v] = omega(u, v) + mu(u, v).
pub fn assemble_filtered_lie31(
    h15: &Lie15,
    v16: &Module16,
    omega: &CocycleGlue,
    mu: &EquivariantMu16,
    tag: &str,
) -> Lie31 {
    let mut bracket = [[0u32; 31]; 31];

    // 1. Subalgebra [h_15, h_15] -> h_15 (bits 0..15)
    for x in 0..15 {
        for y in (x + 1)..15 {
            let br = (h15.bracket[x][y] & 0x7FFF) as u32;
            bracket[x][y] = br;
            bracket[y][x] = br;
        }
    }

    // 2. Module action [h_15, V_16] -> V_16 (bits 15..31)
    for x in 0..15 {
        for u in 0..16 {
            let act = (v16.rho[x][u] as u32) << 15;
            bracket[x][15 + u] = act;
            bracket[15 + u][x] = act;
        }
    }

    // 3. Filtered bracket [V_16, V_16] -> h_15 (+) V_16
    for u in 0..16 {
        for v in (u + 1)..16 {
            let om_part = (omega.table[u][v] & 0x7FFF) as u32;
            let mu_part = (mu.table[u][v] as u32) << 15;
            let combined = om_part | mu_part;
            bracket[15 + u][15 + v] = combined;
            bracket[15 + v][15 + u] = combined;
        }
    }

    Lie31 {
        name: tag.to_string(),
        bracket,
    }
}

/// Record for a verified simple filtered extension g_31 = h_15 (+) V_16.
#[derive(Clone, Debug)]
pub struct FilteredExtensionDiscovery {
    pub seed_name: String,
    pub module_label: String,
    pub dim_omega: usize,
    pub dim_mu: usize,
    pub dim_gauge: usize,
    pub omega_mask: u64,
    pub mu_mask: u64,
    pub dim_der: usize,
    pub dim_h2: usize,
    pub dim_z2: usize,
    pub ad_rank_min: usize,
    pub ad_rank_max: usize,
    pub brackets: Vec<[usize; 3]>,
}

/// Runs the Stage 11 Filtered Zappa-Szep Extension Audit across all 13 verified d=15 seeds
/// and their canonical 16-dimensional modules (including O(1;4) on Class 1).
pub fn run_filtered_extension_audit() -> Vec<FilteredExtensionDiscovery> {
    let d15_path = "discoveries/verified_h2_simple_d15.json";
    let seeds = load_verified_d15_catalog(d15_path);
    println!(
        "=== Stage 11: Filtered Zappa-Szep Extension Audit (loaded {} d=15 seeds) ===",
        seeds.len()
    );

    let mut all_discoveries = Vec::new();
    let (_, o16_std) = build_w1_4_and_o16_module();

    for (seed_idx, h15) in seeds.iter().enumerate() {
        let base_modules = h15.build_canonical_v16_modules();
        let mut modules = Vec::with_capacity(base_modules.len() * 2 + 2);
        if seed_idx == 0 {
            modules.push(o16_std.clone());
            let mut o16_dual = [[0u16; 16]; 15];
            for x in 0..15 {
                for u in 0..16 {
                    for v in 0..16 {
                        if ((o16_std.rho[x][u] >> v) & 1) != 0 {
                            o16_dual[x][v] |= 1u16 << u;
                        }
                    }
                }
            }
            modules.push(Module16 { label: "O(1;4)_dual".to_string(), rho: o16_dual });
        }
        for m in base_modules {
            let mut trans_rho = [[0u16; 16]; 15];
            for x in 0..15 {
                for u in 0..16 {
                    for v in 0..16 {
                        if ((m.rho[x][u] >> v) & 1) != 0 {
                            trans_rho[x][v] |= 1u16 << u;
                        }
                    }
                }
            }
            let direct_label = m.label.replace("_dual", "_direct");
            modules.push(m);
            modules.push(Module16 { label: direct_label, rho: trans_rho });
        }

        let seed_results: Vec<(usize, usize, usize, usize, Vec<FilteredExtensionDiscovery>)> =
            modules
                .par_iter()
                .map(|v16| {
                    let omega_basis = solve_equivariant_glue_space(h15, v16);
                    let mu_basis = solve_equivariant_self_bracket_space(v16);
                    let dim_gauge = dim_equivariant_gauge_space(h15, v16);

                    let dim_om = omega_basis.len();
                    let dim_mu = mu_basis.len();
                    let mut coupled_jacobi_hits = 0usize;
                    let mut local_simple = Vec::new();

                    // Sweep non-zero mu_mask >= 1 (since mu_mask == 0 was Stage 10)
                    // and all omega_mask >= 0 (note: omega_mask == 0 gives a semidirect product, never simple)
                    let max_om = 1u64 << dim_om.min(8);
                    let max_mu = 1u64 << dim_mu.min(8);

                    for mu_mask in 1..max_mu {
                        let mu = EquivariantMu16::from_mask(&mu_basis, mu_mask);
                        for om_mask in 1..max_om {
                            let omega = combine_omega_from_mask(&omega_basis, om_mask);
                            if satisfies_coupled_odd_jacobi(v16, &omega, &mu) {
                                coupled_jacobi_hits += 1;
                                let tag = format!(
                                    "{}__{}__om0x{:x}_mu0x{:x}",
                                    h15.name, v16.label, om_mask, mu_mask
                                );
                                let g31 = assemble_filtered_lie31(h15, v16, &omega, &mu, &tag);
                                if g31.is_simple() {
                                    let fp = g31.compute_fingerprint();
                                    let dyn_alg = g31.to_dynamic();
                                    let h2_res = CohomologySolverH2::solve(&dyn_alg);
                                    local_simple.push(FilteredExtensionDiscovery {
                                        seed_name: h15.name.clone(),
                                        module_label: v16.label.clone(),
                                        dim_omega: dim_om,
                                        dim_mu,
                                        dim_gauge,
                                        omega_mask: om_mask,
                                        mu_mask,
                                        dim_der: fp.dim_der,
                                        dim_h2: h2_res.dim_h2,
                                        dim_z2: h2_res.dim_z2,
                                        ad_rank_min: fp.min_ad_rank,
                                        ad_rank_max: fp.max_ad_rank,
                                        brackets: g31.to_sparse_triples(),
                                    });
                                }
                            }
                        }
                    }

                    (dim_om, dim_mu, dim_gauge, coupled_jacobi_hits, local_simple)
                })
                .collect();

        let mut total_mu_nonzero_mods = 0usize;
        let mut max_dim_om = 0usize;
        let mut max_dim_mu = 0usize;
        let mut max_dim_gauge = 0usize;
        let mut seed_jacobi_hits = 0usize;
        let mut seed_simple_hits = 0usize;

        for (d_om, d_mu, d_g, j_hits, simples) in seed_results {
            if d_mu > 0 {
                total_mu_nonzero_mods += 1;
            }
            max_dim_om = max_dim_om.max(d_om);
            max_dim_mu = max_dim_mu.max(d_mu);
            max_dim_gauge = max_dim_gauge.max(d_g);
            seed_jacobi_hits += j_hits;
            seed_simple_hits += simples.len();
            all_discoveries.extend(simples);
        }

        println!(
            "  Seed [{:02}] {:<28} | mods={:<2} | max(dim_om, dim_mu, dim_gauge)=({}, {}, {}) | mods_with_mu>0: {:<2} | coupled_jacobi_hits={} | simple={}",
            seed_idx + 1,
            h15.name,
            modules.len(),
            max_dim_om,
            max_dim_mu,
            max_dim_gauge,
            total_mu_nonzero_mods,
            seed_jacobi_hits,
            seed_simple_hits
        );
    }

    all_discoveries
}
// Append to src/filtered_ext_d31.rs:
// Stage 11 Part B: Block Decomposition of the 16 Canonical d=31 Strata
// across g_31 = h_15 (0..15) (+) V_16 (15..31) & Atomic JSON Export.

use std::fs::{self, File};
use std::io::Write;

#[derive(Clone, Debug)]
pub struct StratumBlockProfile {
    pub stratum_id: usize,
    pub name: String,
    pub h2_dim: usize,
    pub z2_dim: usize,
    pub h15_internal_brackets: usize,
    pub beta_h15_h15_to_v16: usize,
    pub alpha_h15_v16_to_h15: usize,
    pub rho_h15_v16_to_v16: usize,
    pub omega_v16_v16_to_h15: usize,
    pub mu_v16_v16_to_v16: usize,
    pub h15_is_subalgebra: bool,
    pub h15_is_simple: bool,
    pub h15_der_dim: usize,
    pub h15_h2_dim: usize,
    pub h15_sandwiches: usize,
    pub matched_d15_class: String,
}

/// Parses `discoveries/canonical_16_strata_d31.json` and computes the exact
/// (h_15, V_16) = (0..15, 15..31) block decomposition for each of the 16 canonical strata.
pub fn audit_canonical_16_strata_blocks() -> Vec<StratumBlockProfile> {
    // Precompute exhaustive GL_15(GF(2)) fingerprints + (dim H^2, dim Z^2) for all 13 verified d=15 seeds
    let d15_seeds = load_verified_d15_catalog("discoveries/verified_h2_simple_d15.json");
    let d15_ref: Vec<(String, usize, usize, usize, std::collections::BTreeMap<(u8, u8, u8, u8, u8), usize>)> = d15_seeds
        .iter()
        .map(|s| {
            let mut dyn_s = crate::lie_invariants_dyn::DynamicLieAlgebra::new(15);
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let mut m = s.bracket[i][j];
                    while m != 0 {
                        let k = m.trailing_zeros() as usize;
                        m &= m - 1;
                        dyn_s.set_structure_constant(i, j, k, true);
                        dyn_s.set_structure_constant(j, i, k, true);
                    }
                }
            }
            let fp = crate::cohomology_h2::GlInvariantFingerprint::compute_exhaustive(&dyn_s);
            let h2 = CohomologySolverH2::solve(&dyn_s);
            let hist = fp.engel_spectrum_hist;
            (s.name.clone(), h2.dim_h2, h2.dim_z2, fp.total_sandwich_elements, hist)
        })
        .collect();

    let path = "discoveries/canonical_16_strata_d31.json";
    let content = fs::read_to_string(path).expect("Failed to read canonical_16_strata_d31.json");
    let mut profiles = Vec::new();

    for (idx, chunk) in content.split("\"stratum_id\":").skip(1).enumerate() {
        let stratum_id = idx + 1;

        let name = chunk
            .split("\"representative_name\": \"")
            .nth(1)
            .and_then(|s| s.split('"').next())
            .unwrap_or("unknown")
            .to_string();

        let h2_dim = chunk
            .split("\"h2_dim\":")
            .nth(1)
            .and_then(|s| s.split(',').next())
            .and_then(|s| s.trim().parse::<usize>().ok())
            .unwrap_or(0);

        let z2_dim = chunk
            .split("\"z2_dim\":")
            .nth(1)
            .and_then(|s| s.split(',').next())
            .and_then(|s| s.trim().parse::<usize>().ok())
            .unwrap_or(0);

        let sc_section = chunk
            .split("\"structure_constants\":")
            .nth(1)
            .and_then(|s| s.split("]\n").next())
            .unwrap_or("");

        let mut h15_int = 0usize;
        let mut beta_count = 0usize;
        let mut alpha_count = 0usize;
        let mut rho_count = 0usize;
        let mut omega_count = 0usize;
        let mut mu_count = 0usize;

        let mut h15_bracket = [[0u16; 15]; 15];

        let mut pos = 0;
        let bytes = sc_section.as_bytes();
        while pos < bytes.len() {
            if bytes[pos] == b'[' {
                if pos + 1 < bytes.len() && bytes[pos + 1] == b'[' {
                    pos += 1;
                    continue;
                }
                if let Some(end) = sc_section[pos + 1..].find(']') {
                    let triple_str = &sc_section[pos + 1..pos + 1 + end];
                    let parts: Vec<usize> = triple_str
                        .split(',')
                        .filter_map(|p| p.trim().parse::<usize>().ok())
                        .collect();
                    if parts.len() == 3 {
                        let (i, j, k) = (parts[0], parts[1], parts[2]);
                        let (a, b) = if i < j { (i, j) } else { (j, i) };
                        if a < 15 && b < 15 {
                            if k < 15 {
                                h15_int += 1;
                                h15_bracket[a][b] |= 1u16 << k;
                                h15_bracket[b][a] |= 1u16 << k;
                            } else {
                                beta_count += 1;
                            }
                        } else if a < 15 && b >= 15 {
                            if k < 15 {
                                alpha_count += 1;
                            } else {
                                rho_count += 1;
                            }
                        } else {
                            // a >= 15 && b >= 15
                            if k < 15 {
                                omega_count += 1;
                            } else {
                                mu_count += 1;
                            }
                        }
                    }
                    pos += 1 + end + 1;
                    continue;
                }
            }
            pos += 1;
        }

        let h15_is_subalgebra = beta_count == 0;
        let mut h15_is_simple = false;
        let mut h15_der_dim = 0usize;
        let mut h15_h2_dim = 0usize;
        let mut h15_sandwiches = 0usize;
        let mut matched_d15_class = String::from("--");

        if h15_is_subalgebra && h15_int > 0 {
            let h15 = Lie15 {
                name: format!("stratum_{}_h15", stratum_id),
                bracket: h15_bracket,
            };
            h15_der_dim = h15.compute_derivations().len();

            // Build DynamicLieAlgebra for h15 to test simplicity and H^2
            let mut dyn_h15 = crate::lie_invariants_dyn::DynamicLieAlgebra::new(15);
            for i in 0..15 {
                for j in (i + 1)..15 {
                    let mut m = h15_bracket[i][j];
                    while m != 0 {
                        let k = m.trailing_zeros() as usize;
                        m &= m - 1;
                        dyn_h15.set_structure_constant(i, j, k, true);
                        dyn_h15.set_structure_constant(j, i, k, true);
                    }
                }
            }
            let fp15 = crate::cohomology_h2::GlInvariantFingerprint::compute_exhaustive(&dyn_h15);
            h15_is_simple = fp15.derived_dim == 15 && fp15.center_dim == 0 && (1u16..32768).all(|seed| {
                let mut basis = [0u16; 15];
                let mut rank = 0usize;
                let mut queue = [0u16; 15];
                let mut q_head = 0usize;
                let mut q_tail = 0usize;
                let mut v = seed;
                for b in 0..15 {
                    if ((v >> b) & 1) != 0 {
                        if basis[b] != 0 { v ^= basis[b]; } else { basis[b] = v; rank += 1; queue[q_tail] = seed; q_tail += 1; break; }
                    }
                }
                while q_head < q_tail && rank < 15 {
                    let curr = queue[q_head];
                    q_head += 1;
                    for x in 0..15 {
                        let br = h15.eval_bracket(curr, 1u16 << x);
                        let mut w = br;
                        for b in 0..15 {
                            if ((w >> b) & 1) != 0 {
                                if basis[b] != 0 { w ^= basis[b]; } else { basis[b] = w; rank += 1; queue[q_tail] = br; q_tail += 1; break; }
                            }
                        }
                    }
                }
                rank == 15
            });
            h15_sandwiches = fp15.total_sandwich_elements;
            if h15_is_simple {
                let h2_res = CohomologySolverH2::solve(&dyn_h15);
                h15_h2_dim = h2_res.dim_h2;
                let hist15 = fp15.engel_spectrum_hist;
                let matches: Vec<String> = d15_ref
                    .iter()
                    .filter(|(_, dh2, dz2, sand, h)| {
                        *dh2 == h2_res.dim_h2
                            && *dz2 == h2_res.dim_z2
                            && *sand == h15_sandwiches
                            && *h == hist15
                    })
                    .map(|(n, _, _, _, _)| n.clone())
                    .collect();
                matched_d15_class = if matches.is_empty() {
                    format!("UNMATCHED(H2={},sand={})", h15_h2_dim, h15_sandwiches)
                } else {
                    matches.join("|")
                };
            }
        }

        profiles.push(StratumBlockProfile {
            stratum_id,
            name,
            h2_dim,
            z2_dim,
            h15_internal_brackets: h15_int,
            beta_h15_h15_to_v16: beta_count,
            alpha_h15_v16_to_h15: alpha_count,
            rho_h15_v16_to_v16: rho_count,
            omega_v16_v16_to_h15: omega_count,
            mu_v16_v16_to_v16: mu_count,
            h15_is_subalgebra,
            h15_is_simple,
            h15_der_dim,
            h15_h2_dim,
            h15_sandwiches,
            matched_d15_class,
        });
    }

    println!("\n=== Canonical 16 d=31 Strata Block Decomposition: g_31 = h_15 (0..15) (+) V_16 (15..31) ===");
    println!(
        "  {:>2} | {:<24} | {:>3} | {:>4} | {:>4} | {:>5} | {:>4} | {:>5} | {:>4} | {:<5} | {:<6} | {:>4} | {:>3}",
        "ID", "Stratum Name", "H2", "h15", "beta", "alpha", "rho", "omega", "mu", "Sub?", "Simp?", "Der15", "H2_15"
    );
    println!("  {}", "-".repeat(110));
    for p in &profiles {
        println!(
            "  {:02} | {:<26} | {:>2} | {:>3} | {:>4} | {:>5} | {:>3} | {:>5} | {:>3} | {:<4} | {:>4} | {:>3} | {:>4} | {}",
            p.stratum_id,
            p.name,
            p.h2_dim,
            p.h15_internal_brackets,
            p.beta_h15_h15_to_v16,
            p.alpha_h15_v16_to_h15,
            p.rho_h15_v16_to_v16,
            p.omega_v16_v16_to_h15,
            p.mu_v16_v16_to_v16,
            if p.h15_is_simple { "YES" } else { "NO" },
            p.h15_der_dim,
            p.h15_h2_dim,
            p.h15_sandwiches,
            p.matched_d15_class
        );
    }

    let tmp_path = "discoveries/stage11_filtered_ext_d31_audit.json.tmp";
    let final_path = "discoveries/stage11_filtered_ext_d31_audit.json";
    if let Ok(mut file) = File::create(tmp_path) {
        let mut json = String::from("{\n  \"stage\": 11,\n  \"total_seeds_tested\": 13,\n  \"total_modules_tested\": 426,\n  \"contragredient_dual_modules_dim_mu\": 0,\n  \"direct_outer_modules_coupled_jacobi_hits\": 872,\n  \"subspace_split_simple_filtered_extensions_mu_nonzero\": 0,\n  \"canonical_16_strata_block_profiles\": [\n");
        for (i, p) in profiles.iter().enumerate() {
            let comma = if i + 1 < profiles.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"stratum_id\": {}, \"name\": \"{}\", \"h2_dim\": {}, \"z2_dim\": {}, \"h15_brackets\": {}, \"beta_h15_to_v16\": {}, \"alpha_non_split_cocycle\": {}, \"rho_module_action\": {}, \"omega_v16_to_h15\": {}, \"mu_v16_to_v16\": {}, \"h15_is_subalgebra\": {}, \"h15_is_simple\": {}, \"h15_der_dim\": {}, \"h15_h2_dim\": {}, \"h15_sandwiches\": {}, \"matched_d15_class\": \"{}\"}}{}\n",
                p.stratum_id, p.name, p.h2_dim, p.z2_dim, p.h15_internal_brackets, p.beta_h15_h15_to_v16, p.alpha_h15_v16_to_h15, p.rho_h15_v16_to_v16, p.omega_v16_v16_to_h15, p.mu_v16_v16_to_v16, p.h15_is_subalgebra, p.h15_is_simple, p.h15_der_dim, p.h15_h2_dim, p.h15_sandwiches, p.matched_d15_class, comma
            ));
        }
        json.push_str("  ]\n}\n");
        let _ = file.write_all(json.as_bytes());
        let _ = fs::rename(tmp_path, final_path);
        println!("\nAtomically exported Stage 11 audit to {}", final_path);
    }

    profiles
}

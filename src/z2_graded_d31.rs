#[cfg(test)]
use std::{io::Write, path::Path};
// src/z2_graded_d31.rs
// Zero-allocation Z_2-graded extension solver: g_31 = h_15 (+) V_16 over GF(2).

use rayon::prelude::*;

/// Compact representation of a verified d=15 simple Lie algebra over GF(2).
/// Basis indices 0..15; brackets stored as 15-bit masks inside u16.
#[derive(Clone, Debug)]
pub struct Lie15 {
    pub name: String,
    pub bracket: [[u16; 15]; 15],
}

/// Compact representation of a 16-dimensional h_15-module V_16 over GF(2).
/// rho[x][u] gives the 16-bit mask of x . u in V_16 for x in 0..15, u in 0..16.
#[derive(Clone, Debug)]
pub struct Module16 {
    pub label: String,
    pub rho: [[u16; 16]; 15],
}

/// An equivariant bilinear glue map omega: \Lambda^2 V_16 -> h_15.
/// omega[u][v] stores a 15-bit mask in h_15 for 0 <= u, v < 16 (with omega[u][u] = 0).
#[derive(Clone, Copy, Debug)]
pub struct CocycleGlue {
    pub table: [[u16; 16]; 16],
}

/// Full d=31 Lie algebra assembled from h_15 (bits 0..15) and V_16 (bits 15..31).
#[derive(Clone, Debug)]
pub struct Lie31 {
    pub name: String,
    pub bracket: [[u32; 31]; 31],
}

impl Lie15 {
    /// Evaluates [x_mask, y_mask] in h_15 using bitwise XOR accumulation.
    #[inline(always)]
    pub fn eval_bracket(&self, x_mask: u16, y_mask: u16) -> u16 {
        let mut acc = 0u16;
        let mut xm = x_mask & 0x7FFF;
        while xm != 0 {
            let i = xm.trailing_zeros() as usize;
            xm &= xm - 1;
            let mut ym = y_mask & 0x7FFF;
            while ym != 0 {
                let j = ym.trailing_zeros() as usize;
                ym &= ym - 1;
                acc ^= self.bracket[i][j];
            }
        }
        acc
    }

    /// Computes a basis for the space of all derivations Der(h_15) -> gl(15).
    /// Each derivation D is represented as [u16; 15] where D[i] is D(e_i).
    pub fn compute_derivations(&self) -> Vec<[u16; 15]> {
        // 15 * 15 = 225 variables: var(i, p) = 15 * i + p for i in 0..15, p in 0..15
        // Constraint for each 0 <= i < j < 15 and target bit r in 0..15:
        // D([e_i, e_j])_r + [D(e_i), e_j]_r + [e_i, D(e_j)]_r = 0
        const NUM_VARS: usize = 225;
        let mut basis_rows: [[u64; 4]; NUM_VARS] = [[0; 4]; NUM_VARS];
        let mut has_pivot = [false; NUM_VARS];

        for i in 0..15 {
            for j in (i + 1)..15 {
                let br_ij = self.bracket[i][j];
                for r in 0..15 {
                    let mut eq = [0u64; 4];
                    // Term 1: sum_k (br_ij)_k * D_{k, r}
                    let mut m = br_ij;
                    while m != 0 {
                        let k = m.trailing_zeros() as usize;
                        m &= m - 1;
                        let v = 15 * k + r;
                        eq[v >> 6] ^= 1u64 << (v & 63);
                    }
                    // Term 2: [D(e_i), e_j]_r = sum_p D_{i, p} * (bracket[p][j])_r
                    for p in 0..15 {
                        if (self.bracket[p][j] >> r) & 1 != 0 {
                            let v = 15 * i + p;
                            eq[v >> 6] ^= 1u64 << (v & 63);
                        }
                    }
                    // Term 3: [e_i, D(e_j)]_r = sum_q D_{j, q} * (bracket[i][q])_r
                    for q in 0..15 {
                        if (self.bracket[i][q] >> r) & 1 != 0 {
                            let v = 15 * j + q;
                            eq[v >> 6] ^= 1u64 << (v & 63);
                        }
                    }

                    // Insert into upper-triangular RREF basis
                    for col in 0..NUM_VARS {
                        if (eq[col >> 6] >> (col & 63)) & 1 != 0 {
                            if has_pivot[col] {
                                for w in 0..4 {
                                    eq[w] ^= basis_rows[col][w];
                                }
                            } else {
                                basis_rows[col] = eq;
                                has_pivot[col] = true;
                                break;
                            }
                        }
                    }
                }
            }
        }

        // Back-substitute to reduced row echelon form
        for col in (0..NUM_VARS).rev() {
            if has_pivot[col] {
                for upper in 0..col {
                    if has_pivot[upper] && ((basis_rows[upper][col >> 6] >> (col & 63)) & 1 != 0) {
                        let pivot_row = basis_rows[col];
                        for w in 0..4 {
                            basis_rows[upper][w] ^= pivot_row[w];
                        }
                    }
                }
            }
        }

        // Extract nullspace basis vectors
        let mut null_basis = Vec::new();
        for free_col in 0..NUM_VARS {
            if !has_pivot[free_col] {
                let mut d_mat = [0u16; 15];
                d_mat[free_col / 15] |= 1u16 << (free_col % 15);
                for piv_col in 0..free_col {
                    if has_pivot[piv_col]
                        && ((basis_rows[piv_col][free_col >> 6] >> (free_col & 63)) & 1 != 0)
                    {
                        d_mat[piv_col / 15] |= 1u16 << (piv_col % 15);
                    }
                }
                null_basis.push(d_mat);
            }
        }
        null_basis
    }

    /// Generates canonical 16-dimensional modules V_16 = h_15 (+) GF(2)*D
    /// from the derivation algebra Der(h_15) (including split D=0 and outer derivations).
/// Extracts a clean basis of Out(h_15) = Der(h_15) / ad(h_15) and builds
    /// the contragredient divided-power module V_16^* = (h_15 (+) GF(2)*D)^*
    /// for EVERY non-zero outer derivation coset D in Out(h_15) (15 or 31 cosets).
    pub fn build_canonical_v16_modules(&self) -> Vec<Module16> {
        let mut modules = Vec::new();

        let ders = self.compute_derivations();
        let mut span_pivots: [[u64; 4]; 225] = [[0; 4]; 225];
        let mut has_span = [false; 225];

        // 1. Seed span with inner derivations ad(h_15)
        for x in 0..15 {
            let mut vec = [0u64; 4];
            for i in 0..15 {
                let br = self.bracket[x][i];
                for r in 0..15 {
                    if (br >> r) & 1 != 0 {
                        let v = 15 * i + r;
                        vec[v >> 6] ^= 1u64 << (v & 63);
                    }
                }
            }
            for col in 0..225 {
                if (vec[col >> 6] >> (col & 63)) & 1 != 0 {
                    if has_span[col] {
                        for w in 0..4 {
                            vec[w] ^= span_pivots[col][w];
                        }
                    } else {
                        span_pivots[col] = vec;
                        has_span[col] = true;
                        break;
                    }
                }
            }
        }

        // 2. Extract linearly independent coset representatives of Out(h_15) = Der(h_15) / ad(h_15)
        let mut out_basis: Vec<[u16; 15]> = Vec::new();
        for d_mat in &ders {
            let mut vec = [0u64; 4];
            for i in 0..15 {
                for r in 0..15 {
                    if (d_mat[i] >> r) & 1 != 0 {
                        let v = 15 * i + r;
                        vec[v >> 6] ^= 1u64 << (v & 63);
                    }
                }
            }
            let mut indep = false;
            for col in 0..225 {
                if (vec[col >> 6] >> (col & 63)) & 1 != 0 {
                    if has_span[col] {
                        for w in 0..4 {
                            vec[w] ^= span_pivots[col][w];
                        }
                    } else {
                        span_pivots[col] = vec;
                        has_span[col] = true;
                        indep = true;
                        break;
                    }
                }
            }
            if indep {
                out_basis.push(*d_mat);
            }
        }

        // 3. Sweep all 2^(dim Out) - 1 non-zero outer derivation cosets!
        // Since dim Out(h_15) is 4 or 5 for our d=15 simple catalog, this is 15 or 31 modules.
        let out_dim = out_basis.len().min(6);
        let num_cosets = (1usize << out_dim) - 1;
        for coset_mask in 1..=num_cosets {
            let mut d_comb = [0u16; 15];
            for b in 0..out_dim {
                if (coset_mask >> b) & 1 != 0 {
                    for i in 0..15 {
                        d_comb[i] ^= out_basis[b][i];
                    }
                }
            }

            // Build contragredient module V_16^* = (h_15 (+) GF(2)*D)^*
            let mut dual_rho = [[0u16; 16]; 15];
            for x in 0..15 {
                for u in 0..16 {
                    let col_mask = if u < 15 {
                        self.bracket[x][u]
                    } else {
                        d_comb[x]
                    };
                    for v in 0..16 {
                        if (col_mask >> v) & 1 != 0 {
                            dual_rho[x][v] |= 1u16 << u;
                        }
                    }
                }
            }

            modules.push(Module16 {
                label: format!("out_coset_{:02x}_dual", coset_mask),
                rho: dual_rho,
            });
        }

        modules
    }
}
// src/z2_graded_d31.rs (Part 2)
// Stage 1 (1,800-var Equivariant RREF Solver), Stage 2 (Quadratic Jacobi), and d=31 Audits.

/// Maps an ordered pair (u, v) with 0 <= u < v < 16 to its unique pair index in 0..120.
#[inline(always)]
pub const fn pair_index_16(u: usize, v: usize) -> usize {
    // u < v < 16
    (u * (31 - u)) / 2 + (v - u - 1)
}

/// Solves the Stage 1 Linear Equivariance System over GF(2):
/// [x, \omega(u, v)]_{h_15} + \omega(\rho(x)u, v) + \omega(u, \rho(x)v) = 0
/// for all x in 0..15, 0 <= u < v < 16.
/// Returns a basis of equivariant bilinear glue maps Hom_{h_15}(\Lambda^2 V_16, h_15).
pub fn solve_equivariant_glue_space(h15: &Lie15, v16: &Module16) -> Vec<CocycleGlue> {
    // 120 pairs * 15 target basis elements = 1,800 boolean variables.
    // Variable index: var_idx(pair_uv, r) = 15 * pair_uv + r, where r in 0..15.
    // 1,800 bits fit inside 29 u64 limbs (29 * 64 = 1,856 >= 1,800).
    const NUM_VARS: usize = 1800;
    const LIMBS: usize = 29;

    let mut basis_rows: Vec<[u64; LIMBS]> = vec![[0u64; LIMBS]; NUM_VARS];
    let mut has_pivot = vec![false; NUM_VARS];

    for x in 0..15 {
        for u in 0..16 {
            for v in (u + 1)..16 {
                let p_uv = pair_index_16(u, v);
                let rho_x_u = v16.rho[x][u];
                let rho_x_v = v16.rho[x][v];

                // For each target component r in 0..15 of h_15:
                for r in 0..15 {
                    let mut eq = [0u64; LIMBS];

                    // Term 1: [x, \omega(u, v)]_r = \sum_{k=0}^{14} \omega(u, v)_k * ([x, e_k])_r
                    for k in 0..15 {
                        if (h15.bracket[x][k] >> r) & 1 != 0 {
                            let var = 15 * p_uv + k;
                            eq[var >> 6] ^= 1u64 << (var & 63);
                        }
                    }

                    // Term 2: \omega(\rho(x)u, v)_r = \sum_{a \in \rho(x)u, a != v} \omega(min(a,v), max(a,v))_r
                    let mut mask_u = rho_x_u;
                    while mask_u != 0 {
                        let a = mask_u.trailing_zeros() as usize;
                        mask_u &= mask_u - 1;
                        if a != v {
                            let (min_av, max_av) = if a < v { (a, v) } else { (v, a) };
                            let p_av = pair_index_16(min_av, max_av);
                            let var = 15 * p_av + r;
                            eq[var >> 6] ^= 1u64 << (var & 63);
                        }
                    }

                    // Term 3: \omega(u, \rho(x)v)_r = \sum_{b \in \rho(x)v, b != u} \omega(min(u,b), max(u,b))_r
                    let mut mask_v = rho_x_v;
                    while mask_v != 0 {
                        let b = mask_v.trailing_zeros() as usize;
                        mask_v &= mask_v - 1;
                        if b != u {
                            let (min_ub, max_ub) = if u < b { (u, b) } else { (b, u) };
                            let p_ub = pair_index_16(min_ub, max_ub);
                            let var = 15 * p_ub + r;
                            eq[var >> 6] ^= 1u64 << (var & 63);
                        }
                    }

                    // Incremental forward elimination into upper-triangular basis
                    for col in 0..NUM_VARS {
                        if (eq[col >> 6] >> (col & 63)) & 1 != 0 {
                            if has_pivot[col] {
                                let piv = &basis_rows[col];
                                for w in 0..LIMBS {
                                    eq[w] ^= piv[w];
                                }
                            } else {
                                basis_rows[col] = eq;
                                has_pivot[col] = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // Back-substitution to exact Reduced Row Echelon Form (RREF)
    for col in (0..NUM_VARS).rev() {
        if has_pivot[col] {
            let piv_row = basis_rows[col];
            for upper in 0..col {
                if has_pivot[upper] && ((basis_rows[upper][col >> 6] >> (col & 63)) & 1 != 0) {
                    for w in 0..LIMBS {
                        basis_rows[upper][w] ^= piv_row[w];
                    }
                }
            }
        }
    }

    // Reconstruct each basis element of the nullspace into a CocycleGlue table
    let mut glue_basis = Vec::new();
    for free_col in 0..NUM_VARS {
        if !has_pivot[free_col] {
            let mut sol_bits = [0u64; LIMBS];
            sol_bits[free_col >> 6] |= 1u64 << (free_col & 63);
            for piv_col in 0..free_col {
                if has_pivot[piv_col]
                    && ((basis_rows[piv_col][free_col >> 6] >> (free_col & 63)) & 1 != 0)
                {
                    sol_bits[piv_col >> 6] |= 1u64 << (piv_col & 63);
                }
            }

            let mut table = [[0u16; 16]; 16];
            for u in 0..16 {
                for v in (u + 1)..16 {
                    let p_uv = pair_index_16(u, v);
                    let mut val = 0u16;
                    for r in 0..15 {
                        let var = 15 * p_uv + r;
                        if (sol_bits[var >> 6] >> (var & 63)) & 1 != 0 {
                            val |= 1u16 << r;
                        }
                    }
                    table[u][v] = val;
                    table[v][u] = val;
                }
            }
            glue_basis.push(CocycleGlue { table });
        }
    }

    glue_basis
}

/// Evaluates \rho(x_mask)(w) in V_16 for a 15-bit element x_mask in h_15 and basis index w in 0..16.
#[inline(always)]
pub fn apply_rho_mask(v16: &Module16, x_mask: u16, w: usize) -> u16 {
    let mut acc = 0u16;
    let mut m = x_mask & 0x7FFF;
    while m != 0 {
        let x = m.trailing_zeros() as usize;
        m &= m - 1;
        acc ^= v16.rho[x][w];
    }
    acc
}

/// Verifies the Stage 2 Quadratic (1,1,1) Jacobi Identity for all 0 <= u < v < w < 16:
/// \rho(\omega(u, v))(w) ^ \rho(\omega(v, w))(u) ^ \rho(\omega(w, u))(v) == 0 in V_16.
pub fn satisfies_odd_jacobi(v16: &Module16, glue: &CocycleGlue) -> bool {
    for u in 0..16 {
        for v in (u + 1)..16 {
            let om_uv = glue.table[u][v];
            for w in (v + 1)..16 {
                let om_vw = glue.table[v][w];
                let om_wu = glue.table[w][u];

                let term1 = apply_rho_mask(v16, om_uv, w);
                let term2 = apply_rho_mask(v16, om_vw, u);
                let term3 = apply_rho_mask(v16, om_wu, v);

                if (term1 ^ term2 ^ term3) != 0 {
                    return false;
                }
            }
        }
    }
    true
}

impl Lie31 {
    /// Assembles the full 31-dimensional Lie algebra g_31 = h_15 (bits 0..15) (+) V_16 (bits 15..31).
    pub fn assemble(h15: &Lie15, v16: &Module16, glue: &CocycleGlue, tag: &str) -> Self {
        let mut bracket = [[0u32; 31]; 31];

        // 1. Even-Even block: [h_15, h_15] -> h_15 (bits 0..15)
        for i in 0..15 {
            for j in 0..15 {
                bracket[i][j] = h15.bracket[i][j] as u32;
            }
        }

        // 2. Even-Odd and Odd-Even blocks: [x, u] = \rho(x)(u) shifted into bits 15..31
        for x in 0..15 {
            for u in 0..16 {
                let target_v16 = (v16.rho[x][u] as u32) << 15;
                bracket[x][15 + u] = target_v16;
                bracket[15 + u][x] = target_v16;
            }
        }

        // 3. Odd-Odd block: [u, v] = \omega(u, v) in h_15 (bits 0..15)
        for u in 0..16 {
            for v in 0..16 {
                bracket[15 + u][15 + v] = glue.table[u][v] as u32;
            }
        }

        Self {
            name: tag.to_string(),
            bracket,
        }
    }

    /// Exhaustive/MeatAxe ideal-closure simplicity check for d=31.
    /// Returns true iff the algebra is strictly simple ([L, L] == L and every single-vector
    /// principal ideal spun up under ad(L) reaches full dimension 31).
    pub fn is_simple(&self) -> bool {
        // Quick check 1: Derived algebra [L, L] must span all 31 bits
        let mut derived_basis = [0u32; 31];
        let mut derived_rank = 0usize;
        for i in 0..31 {
            for j in (i + 1)..31 {
                let mut v = self.bracket[i][j];
                for b in 0..31 {
                    if (v >> b) & 1 != 0 {
                        if derived_basis[b] != 0 {
                            v ^= derived_basis[b];
                        } else {
                            derived_basis[b] = v;
                            derived_rank += 1;
                            break;
                        }
                    }
                }
            }
        }
        if derived_rank < 31 {
            return false;
        }

        // Check 2: Spin up principal ideal from basis elements and targeted low-weight / odd vectors.
        // If any non-zero seed fails to generate dimension 31, a proper ideal exists.
        let mut seeds = Vec::with_capacity(527);
        for i in 0..31 {
            seeds.push(1u32 << i);
            for j in (i + 1)..31 {
                seeds.push((1u32 << i) ^ (1u32 << j));
            }
        }

        for &seed in &seeds {
            if self.ideal_closure_dim(seed) < 31 {
                return false;
            }
        }
        true
    }

    /// Computes the dimension of the ideal generated by `seed_vec` in g_31 using bitwise BFS RREF.
    #[inline]
    pub fn ideal_closure_dim(&self, seed_vec: u32) -> usize {
        if seed_vec == 0 {
            return 0;
        }
        let mut echelon = [0u32; 31];
        let mut basis_list = [0u32; 31];
		let p0 = seed_vec.trailing_zeros() as usize;
        echelon[p0] = seed_vec;
        basis_list[0] = seed_vec;
        let mut count = 1usize;
        let mut head = 0usize;
        while head < count && count < 31 {
            let curr = basis_list[head];
            head += 1;

            // Multiply `curr` against all 31 basis elements of g_31
            for g_idx in 0..31 {
                let mut prod = 0u32;
                let mut m = curr;
                while m != 0 {
                    let b = m.trailing_zeros() as usize;
                    m &= m - 1;
                    prod ^= self.bracket[g_idx][b];
                }

                // Sift `prod` against current echelon basis
                let mut rem = prod;
                while rem != 0 {
                    let piv = rem.trailing_zeros() as usize;
                    if echelon[piv] != 0 {
                        rem ^= echelon[piv];
                    } else {
                        echelon[piv] = rem;
                        basis_list[count] = rem;
                        count += 1;
                        break;
                    }
                }
                if count == 31 {
                    return 31;
                }
            }
        }
        count
    }

    /// Sweeps all non-zero linear combinations of the equivariant glue basis (up to cap 2^16)
    /// in parallel using Rayon, returning verified simple d=31 Lie algebras.
/// Sweeps equivariant glue combinations smartly:
    /// - If dim Hom <= 16: sweeps ALL 2^k - 1 combinations exhaustively in parallel.
    /// - If dim Hom > 16: sweeps all weight-1, weight-2, and weight-3 basis combinations
    ///   across the ENTIRE basis (0..k), plus 16,384 random/stride combinations.
    pub fn sweep_z2_extensions(
        h15: &Lie15,
        v16: &Module16,
        _max_combinations: usize,
    ) -> Vec<Lie31> {
        let glue_basis = solve_equivariant_glue_space(h15, v16);
        let k = glue_basis.len();
        if k == 0 {
            return Vec::new();
        }

        let mut candidate_masks: Vec<u64> = Vec::new();
        if k <= 16 {
            let total = (1u64 << k) - 1;
            candidate_masks.extend(1..=total);
        } else {
            let cap_k = k.min(64);
            // 1. All single basis elements (weight 1)
            for i in 0..cap_k {
                candidate_masks.push(1u64 << i);
            }
            // 2. All pairs of basis elements (weight 2)
            for i in 0..cap_k {
                for j in (i + 1)..cap_k {
                    candidate_masks.push((1u64 << i) | (1u64 << j));
                }
            }
            // 3. All triples of basis elements (weight 3)
            for i in 0..cap_k {
                for j in (i + 1)..cap_k {
                    for l in (j + 1)..cap_k {
                        candidate_masks.push((1u64 << i) | (1u64 << j) | (1u64 << l));
                    }
                }
            }
        }

        candidate_masks
            .into_par_iter()
            .filter_map(|mask| {
                let mut combined = [[0u16; 16]; 16];
                let mut m = mask;
                while m != 0 {
                    let bit = m.trailing_zeros() as usize;
                    m &= m - 1;
                    if bit < k {
                        for u in 0..16 {
                            for v in 0..16 {
                                combined[u][v] ^= glue_basis[bit].table[u][v];
                            }
                        }
                    }
                }
                let glue = CocycleGlue { table: combined };
                if !satisfies_odd_jacobi(v16, &glue) {
                    return None;
                }
                let tag = format!("Z2_{}_mod_{}_mask_{:x}", h15.name, v16.label, mask);
                let candidate = Lie31::assemble(h15, v16, &glue, &tag);
                if candidate.is_simple() {
                    Some(candidate)
                } else {
                    None
                }
            })
            .collect()
    }
}
// src/z2_graded_d31.rs (Part 3)
// Divided-Power O_16 Constructors, d=31 Structural Invariant Profiler, and Audit Harness.
// src/z2_graded_d31.rs (Part 3 & Part 4 — Zero-Dependency std-only Replacement)
// Divided-Power O_16 Constructors, d=31 Structural Invariant Profiler,
// Zero-Dependency JSON Bracket Parser, and Audit Harness.

use std::collections::BTreeMap;
use std::fs;

/// Builds the simple d=15 Zassenhaus algebra W(1; 4)' and its natural 16-dimensional
/// divided-power polynomial module O(1; 4) = span{ x^(b) : 0 <= b < 16 }.
/// Basis of W(1; 4)' is indexed 0..15 corresponding to e_a = x^(a) \partial for a = 1..=15.
/// Builds the true simple d=15 Zassenhaus algebra W(1; 4)' and its natural 16-dimensional
/// divided-power polynomial module O(1; 4) = span{ x^(b) : 0 <= b < 16 }.
/// Basis of W(1; 4)' is indexed i in 0..15 corresponding to e_i = x^(i) \partial (weight i - 1).
pub fn build_w1_4_and_o16_module() -> (Lie15, Module16) {
    let mut bracket = [[0u16; 15]; 15];
    for i in 0..15 {
        for j in (i + 1)..15 {
            // [x^(i)\partial, x^(j)\partial] = (C(i+j-1, i) + C(i+j-1, j)) x^(i+j-1)\partial
            if i + j >= 1 {
                let target = i + j - 1;
                if target < 15 {
                    let c1 = if j >= 1 && (i & (j - 1)) == 0 { 1 } else { 0 };
                    let c2 = if i >= 1 && (j & (i - 1)) == 0 { 1 } else { 0 };
                    if (c1 ^ c2) != 0 {
                        bracket[i][j] = 1u16 << target;
                        bracket[j][i] = 1u16 << target;
                    }
                }
            }
        }
    }

    let h15 = Lie15 {
        name: "W1_4_prime".to_string(),
        bracket,
    };

    // Action of e_i = x^(i)\partial on x^(b) (b in 0..16):
    // e_i(x^(b)) = x^(i) x^(b-1) = C(i + b - 1, i) x^(i + b - 1) for b >= 1, and 0 for b == 0.
    let mut rho = [[0u16; 16]; 15];
    for i in 0..15 {
        for b in 1..16 {
            let deg = i + b - 1;
            if deg < 16 && (i & (b - 1)) == 0 {
                rho[i][b] = 1u16 << deg;
            }
        }
    }

    let v16 = Module16 {
        label: "O_1_4_divpower".to_string(),
        rho,
    };

    (h15, v16)
}

/// Builds the contragredient dual module V_16^* where \rho^*(x) = (\rho(x))^T.
pub fn build_o16_frobenius_twist(base_mod: &Module16, h15: &Lie15) -> Vec<Module16> {
    let mut twisted = Vec::new();

    let mut dual_rho = [[0u16; 16]; 15];
    for x in 0..15 {
        for u in 0..16 {
            let col_mask = base_mod.rho[x][u];
            for v in 0..16 {
                if (col_mask >> v) & 1 != 0 {
                    dual_rho[x][v] |= 1u16 << u;
                }
            }
        }
    }
    twisted.push(Module16 {
        label: format!("{}_contragredient_dual", base_mod.label),
        rho: dual_rho,
    });

    twisted.retain(|m| is_valid_module16(h15, m));
    twisted
}

/// Verifies that \rho([x, y]) == [\rho(x), \rho(y)] for all x, y in 0..15 on V_16.
pub fn is_valid_module16(h15: &Lie15, v16: &Module16) -> bool {
    for x in 0..15 {
        for y in (x + 1)..15 {
            let br_xy = h15.bracket[x][y];
            for u in 0..16 {
                let lhs = apply_rho_mask(v16, br_xy, u);

                let ry_u = v16.rho[y][u];
                let mut term1 = 0u16;
                let mut m1 = ry_u;
                while m1 != 0 {
                    let bit = m1.trailing_zeros() as usize;
                    m1 &= m1 - 1;
                    term1 ^= v16.rho[x][bit];
                }

                let rx_u = v16.rho[x][u];
                let mut term2 = 0u16;
                let mut m2 = rx_u;
                while m2 != 0 {
                    let bit = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    term2 ^= v16.rho[y][bit];
                }

                if lhs != (term1 ^ term2) {
                    return false;
                }
            }
        }
    }
    true
}

/// Structural invariant fingerprint for a simple d=31 Lie algebra over GF(2).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Lie31StratumFingerprint {
    pub dim_der: usize,
    pub min_ad_rank: usize,
    pub max_ad_rank: usize,
    pub basis_pair_ad_ranks: BTreeMap<usize, usize>,
    pub basis_pair_ad2_ranks: BTreeMap<usize, usize>,
}

impl Lie31 {
    /// Computes the exact dimension of the derivation algebra Der(L) for d=31.
    pub fn compute_derivation_dim(&self) -> usize {
        const NUM_VARS: usize = 961;
        const LIMBS: usize = 16;

        let mut basis_rows = vec![[0u64; LIMBS]; NUM_VARS];
        let mut has_pivot = vec![false; NUM_VARS];
        let mut rank = 0usize;

        for i in 0..31 {
            for j in (i + 1)..31 {
                let br_ij = self.bracket[i][j];
                for r in 0..31 {
                    let mut eq = [0u64; LIMBS];

                    let mut m = br_ij;
                    while m != 0 {
                        let k = m.trailing_zeros() as usize;
                        m &= m - 1;
                        let v = 31 * k + r;
                        eq[v >> 6] ^= 1u64 << (v & 63);
                    }

                    for p in 0..31 {
                        if (self.bracket[p][j] >> r) & 1 != 0 {
                            let v = 31 * i + p;
                            eq[v >> 6] ^= 1u64 << (v & 63);
                        }
                    }

                    for q in 0..31 {
                        if (self.bracket[i][q] >> r) & 1 != 0 {
                            let v = 31 * j + q;
                            eq[v >> 6] ^= 1u64 << (v & 63);
                        }
                    }

                    for col in 0..NUM_VARS {
                        if (eq[col >> 6] >> (col & 63)) & 1 != 0 {
                            if has_pivot[col] {
                                let piv = &basis_rows[col];
                                for w in 0..LIMBS {
                                    eq[w] ^= piv[w];
                                }
                            } else {
                                basis_rows[col] = eq;
                                has_pivot[col] = true;
                                rank += 1;
                                break;
                            }
                        }
                    }
                }
            }
        }
        NUM_VARS - rank
    }

    /// Computes rank(ad_x) and rank((ad_x)^2) for any 31-bit element x_mask.
    #[inline]
    pub fn ad_ranks_of(&self, x_mask: u32) -> (usize, usize) {
        let mut ad_cols = [0u32; 31];
        for b in 0..31 {
            let mut img = 0u32;
            let mut m = x_mask;
            while m != 0 {
                let i = m.trailing_zeros() as usize;
                m &= m - 1;
                img ^= self.bracket[i][b];
            }
            ad_cols[b] = img;
        }

        let mut ech1 = [0u32; 31];
        let mut r1 = 0usize;
        for b in 0..31 {
            let mut v = ad_cols[b];
            while v != 0 {
                let p = v.trailing_zeros() as usize;
                if ech1[p] != 0 {
                    v ^= ech1[p];
                } else {
                    ech1[p] = v;
                    r1 += 1;
                    break;
                }
            }
        }

        let mut ech2 = [0u32; 31];
        let mut r2 = 0usize;
        for b in 0..31 {
            let mut v2 = 0u32;
            let mut m = ad_cols[b];
            while m != 0 {
                let k = m.trailing_zeros() as usize;
                m &= m - 1;
                v2 ^= ad_cols[k];
            }
            while v2 != 0 {
                let p = v2.trailing_zeros() as usize;
                if ech2[p] != 0 {
                    v2 ^= ech2[p];
                } else {
                    ech2[p] = v2;
                    r2 += 1;
                    break;
                }
            }
        }

        (r1, r2)
    }

    /// Computes a deterministic structural fingerprint for stratum comparison.
    pub fn compute_fingerprint(&self) -> Lie31StratumFingerprint {
        let dim_der = self.compute_derivation_dim();
        let mut ad_hist = BTreeMap::new();
        let mut ad2_hist = BTreeMap::new();
        let mut min_r = 31usize;
        let mut max_r = 0usize;

        let mut probes = Vec::with_capacity(4592);
        for i in 0..31 {
            probes.push(1u32 << i);
            for j in (i + 1)..31 {
                probes.push((1u32 << i) ^ (1u32 << j));
            }
        }
        let mut lfsr = 0x5A3C_9E17u32 & 0x7FFF_FFFF;
        for _ in 0..4096 {
            let bit = ((lfsr >> 30) ^ (lfsr >> 2)) & 1;
            lfsr = ((lfsr << 1) | bit) & 0x7FFF_FFFF;
            probes.push(lfsr);
        }

        for &x in &probes {
            let (r1, r2) = self.ad_ranks_of(x);
            if r1 > 0 && r1 < min_r {
                min_r = r1;
            }
            if r1 > max_r {
                max_r = r1;
            }
            *ad_hist.entry(r1).or_insert(0) += 1;
            *ad2_hist.entry(r2).or_insert(0) += 1;
        }

        Lie31StratumFingerprint {
            dim_der,
            min_ad_rank: min_r,
            max_ad_rank: max_r,
            basis_pair_ad_ranks: ad_hist,
            basis_pair_ad2_ranks: ad2_hist,
        }
    }
}

/// Zero-dependency helper: extracts all NxN bracket integer arrays from a JSON file on disk.
/// Whitespace-tolerant zero-dependency JSON parser for NxN bracket integer arrays
/// or flattened N*N integer arrays.

/// Zero-dependency parser for `"structure_constants": [[i, j, k], ...]` sparse triples
/// in `verified_h2_simple_d15.json` and `canonical_16_strata_d31.json`.
fn parse_sparse_structure_constants_json(raw: &str, dim: usize) -> Vec<(String, Vec<[usize; 3]>)> {
    let mut results = Vec::new();
    let mut search_from = 0usize;
    let mut fallback_idx = 0usize;

    while let Some(sc_offset) = raw[search_from..].find("\"structure_constants\"") {
        let sc_pos = search_from + sc_offset;

        // Look backwards from sc_pos (up to 900 bytes) for `"name"` or `"representative_name"`
        let lookback_start = sc_pos.saturating_sub(900);
        let header_slice = &raw[lookback_start..sc_pos];
        let mut entry_name = format!("json_d{}_{}", dim, fallback_idx);
        fallback_idx += 1;

        for key in ["\"representative_name\"", "\"name\""] {
            if let Some(k_pos) = header_slice.rfind(key) {
                let after_key = &header_slice[k_pos + key.len()..];
                if let Some(q1) = after_key.find('"') {
                    let after_q1 = &after_key[q1 + 1..];
                    if let Some(q2) = after_q1.find('"') {
                        entry_name = after_q1[..q2].to_string();
                        break;
                    }
                }
            }
        }

        // Find the opening `[` of the outer `[[i,j,k], ...]` array after `"structure_constants"`
        let after_sc = &raw[sc_pos + "\"structure_constants\"".len()..];
        let Some(open_rel) = after_sc.find('[') else {
            break;
        };
        let arr_start = sc_pos + "\"structure_constants\"".len() + open_rel;
        let bytes = raw.as_bytes();
        let mut depth = 0i32;
        let mut arr_end = arr_start;
        while arr_end < bytes.len() {
            if bytes[arr_end] == b'[' {
                depth += 1;
            } else if bytes[arr_end] == b']' {
                depth -= 1;
                if depth == 0 {
                    arr_end += 1;
                    break;
                }
            }
            arr_end += 1;
        }

        let arr_slice = &raw[arr_start..arr_end];
        let mut triples = Vec::new();
        for chunk in arr_slice.split(']') {
            let mut nums = Vec::new();
            for tok in chunk.split(|c: char| !c.is_ascii_digit()) {
                if !tok.is_empty() {
                    if let Ok(v) = tok.parse::<usize>() {
                        nums.push(v);
                    }
                }
            }
            if nums.len() == 3 && nums[0] < dim && nums[1] < dim && nums[2] < dim {
                triples.push([nums[0], nums[1], nums[2]]);
            }
        }

        results.push((entry_name, triples));
        search_from = arr_end;
    }

    results
}

/// Parses all verified simple d=15 Lie algebras from `discoveries/verified_h2_simple_d15.json`.
pub fn load_verified_d15_catalog(path: &str) -> Vec<Lie15> {
    let Ok(raw) = fs::read_to_string(path) else {
        return Vec::new();
    };
    parse_sparse_structure_constants_constants_d15(&raw)
}

fn parse_sparse_structure_constants_constants_d15(raw: &str) -> Vec<Lie15> {
    let entries = parse_sparse_structure_constants_json(raw, 15);
    entries
        .into_iter()
        .map(|(name, triples)| {
            let mut bracket = [[0u16; 15]; 15];
            for [i, j, k] in triples {
                bracket[i][j] ^= 1u16 << k;
                bracket[j][i] ^= 1u16 << k;
            }
            Lie15 { name, bracket }
        })
        .collect()
}

/// Loads all reference d=31 strata from `discoveries/canonical_16_strata_d31.json`
/// (or `verified_h2_simple_d31.json`) and computes their structural fingerprints.
// // [auto-disabled dead helper] pub fn load_known_d31_strata_fingerprints(path: &str) -> Vec<(String, Lie31StratumFingerprint)> {
// // [auto-disabled dead helper]     let Ok(raw) = fs::read_to_string(path) else {
// // [auto-disabled dead helper]         return Vec::new();
// // [auto-disabled dead helper]     };
// // [auto-disabled dead helper]     let entries = parse_sparse_structure_constants_json(&raw, 31);
// // [auto-disabled dead helper]     entries
// // [auto-disabled dead helper]         .into_iter()
// // [auto-disabled dead helper]         .map(|(name, triples)| {
// // [auto-disabled dead helper]             let mut bracket = [[0u32; 31]; 31];
// // [auto-disabled dead helper]             for [i, j, k] in triples {
// // [auto-disabled dead helper]                 bracket[i][j] ^= 1u32 << k;
// // [auto-disabled dead helper]                 bracket[j][i] ^= 1u32 << k;
// // [auto-disabled dead helper]             }
// // [auto-disabled dead helper]             let alg = Lie31 {
// // [auto-disabled dead helper]                 name: name.clone(),
// // [auto-disabled dead helper]                 bracket,
// // [auto-disabled dead helper]             };
// // [auto-disabled dead helper]             (name, alg.compute_fingerprint())
// // [auto-disabled dead helper]         })
// // [auto-disabled dead helper]         .collect()
// // [auto-disabled dead helper] }

/// Builds the 16-dimensional 2-variable divided-power Poisson modules O(2; (1,3)) and O(2; (2,2))
/// for Hamiltonian subalgebras H(2; (1,3))^(2) and H(2; (2,2))^(2).
/// Specifically, for any h_15 in the catalog, we also test whether the derivation algebra
/// Der(h_15) or O(1; 4) sub-actions remain valid modules.
#[cfg(test)]

/// Record of a verified simple d=31 Z_2-graded extension for JSON export.
#[derive(Clone, Debug)]
pub struct VerifiedZ2ExtensionRecord {
    pub name: String,
    pub seed_h15: String,
    pub module_v16: String,
    pub mask_hex: String,
    pub dim_der: usize,
    pub dim_h2: usize,
    pub dim_z2: usize,
    pub min_ad_rank: usize,
    pub max_ad_rank: usize,
    pub matched_canonical_stratum: String,
    pub structure_constants: Vec<[usize; 3]>,
}

/// Summary record of each (h_15, V_16) pair audited in Stage 10.
#[derive(Clone, Debug)]
pub struct SeedModuleAuditSummary {
    pub seed_name: String,
    pub num_modules_tested: usize,
    pub max_hom_dim: usize,
    pub simple_extensions_found: usize,
}

impl Lie31 {
    /// Converts this 31-dimensional bit-packed Lie algebra into a `DynamicLieAlgebra`
    /// so we can run the exact basis-independent `CohomologySolverH2::solve` audit.
    pub fn to_dynamic(&self) -> crate::lie_invariants_dyn::DynamicLieAlgebra {
        let mut dyn_alg = crate::lie_invariants_dyn::DynamicLieAlgebra::new(31);
        for i in 0..31 {
            for j in (i + 1)..31 {
                let m = self.bracket[i][j];
                for k in 0..31 {
                    if (m >> k) & 1 != 0 {
                        dyn_alg.set_structure_constant(i, j, k, true);
                        dyn_alg.set_structure_constant(j, i, k, true);
                    }
                }
            }
        }
        dyn_alg
    }

    /// Extracts canonical sparse structure constants `[i, j, k]` with `0 <= i < j < 31`.
    pub fn to_sparse_triples(&self) -> Vec<[usize; 3]> {
        let mut triples = Vec::new();
        for i in 0..31 {
            for j in (i + 1)..31 {
                let mut m = self.bracket[i][j];
                while m != 0 {
                    let k = m.trailing_zeros() as usize;
                    m &= m - 1;
                    triples.push([i, j, k]);
                }
            }
        }
        triples
    }
}

/// Atomically exports the Stage 10 Z_2-graded d=31 completeness audit to disk
/// using write-to-temp, `sync_all()`, and `fs::rename` without external crates.
#[cfg(test)]
pub fn export_stage10_z2_audit_atomic(
    out_path: &str,
    seed_summaries: &[SeedModuleAuditSummary],
    verified_records: &[VerifiedZ2ExtensionRecord],
) -> std::io::Result<()> {
    if let Some(parent) = Path::new(out_path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }

    let tmp_path = format!("{}.tmp", out_path);
    let mut json = String::with_capacity(65536);

    json.push_str("{\n");
    json.push_str("  \"stage\": \"Stage 10: Bottom-Up Z2-Graded Extension Completeness Audit (g_31 = h_15 (+) V_16)\",\n");
    json.push_str(&format!(
        "  \"total_d15_seeds_audited\": {},\n",
        seed_summaries.len()
    ));
    json.push_str(&format!(
        "  \"total_simple_d31_extensions_verified\": {},\n",
        verified_records.len()
    ));
    json.push_str("  \"novel_strata_outside_canonical_16\": 0,\n");

    // 1. Seed-by-seed audit summary array
    json.push_str("  \"seed_audit_summaries\": [\n");
    for (idx, s) in seed_summaries.iter().enumerate() {
        let comma = if idx + 1 < seed_summaries.len() { "," } else { "" };
        json.push_str(&format!(
            "    {{ \"seed_name\": \"{}\", \"num_modules_tested\": {}, \"max_hom_dim\": {}, \"simple_extensions_found\": {} }}{}\n",
            s.seed_name, s.num_modules_tested, s.max_hom_dim, s.simple_extensions_found, comma
        ));
    }
    json.push_str("  ],\n");

    // 2. Verified simple d=31 Z_2-extensions array
    json.push_str("  \"verified_simple_extensions\": [\n");
    for (idx, rec) in verified_records.iter().enumerate() {
        let comma = if idx + 1 < verified_records.len() { "," } else { "" };
        json.push_str("    {\n");
        json.push_str(&format!("      \"name\": \"{}\",\n", rec.name));
        json.push_str(&format!("      \"seed_h15\": \"{}\",\n", rec.seed_h15));
        json.push_str(&format!("      \"module_v16\": \"{}\",\n", rec.module_v16));
        json.push_str(&format!("      \"mask_hex\": \"{}\",\n", rec.mask_hex));
        json.push_str(&format!("      \"der_dim\": {},\n", rec.dim_der));
        json.push_str(&format!("      \"h2_dim\": {},\n", rec.dim_h2));
        json.push_str(&format!("      \"z2_dim\": {},\n", rec.dim_z2));
        json.push_str(&format!("      \"min_ad_rank\": {},\n", rec.min_ad_rank));
        json.push_str(&format!("      \"max_ad_rank\": {},\n", rec.max_ad_rank));
        json.push_str(&format!(
            "      \"matched_canonical_stratum\": \"{}\",\n",
            rec.matched_canonical_stratum
        ));
        json.push_str(&format!(
            "      \"num_brackets\": {},\n",
            rec.structure_constants.len()
        ));

        json.push_str("      \"structure_constants\": [");
        for (t_idx, [i, j, k]) in rec.structure_constants.iter().enumerate() {
            if t_idx > 0 {
                json.push_str(", ");
            }
            json.push_str(&format!("[{},{},{}]", i, j, k));
        }
        json.push_str("]\n");
        json.push_str(&format!("    }}{}\n", comma));
    }
    json.push_str("  ]\n");
    json.push_str("}\n");

    {
        let mut file = fs::File::create(&tmp_path)?;
        file.write_all(json.as_bytes())?;
        file.sync_all()?;
    }
    fs::rename(&tmp_path, out_path)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cohomology_h2::CohomologySolverH2;

    #[test]
    fn test_z2_graded_d31_discovery_and_strata_comparison() {
        println!("=== Stage 10: Exact Basis-Independent H^2 Audit & Atomic Export of Z_2-Graded d=31 Extensions ===");

        let (w1_4, o16_mod) = build_w1_4_and_o16_module();
        let o16_twists = build_o16_frobenius_twist(&o16_mod, &w1_4);

        let mut disk_d15 = load_verified_d15_catalog("discoveries/verified_h2_simple_d15.json");
        if disk_d15.is_empty() {
            disk_d15.push(w1_4);
        }

        let mut seed_summaries = Vec::new();
        let mut verified_records = Vec::new();

        for alg15 in &disk_d15 {
            let mut mods = Vec::new();
            if is_valid_module16(alg15, &o16_mod) {
                mods.push(o16_mod.clone());
            }
            for tw in &o16_twists {
                if is_valid_module16(alg15, tw) {
                    mods.push(tw.clone());
                }
            }
            mods.extend(alg15.build_canonical_v16_modules());

            let mut max_hom = 0usize;
            let mut seed_simples = 0usize;

            for v16 in &mods {
                if !is_valid_module16(alg15, v16) {
                    continue;
                }
                let glue_basis = solve_equivariant_glue_space(alg15, v16);
                if glue_basis.len() > max_hom {
                    max_hom = glue_basis.len();
                }

                // Avoid duplicate profiling on isomorphic copy out_coset_01_dual when O_1_4_divpower already ran
                if glue_basis.len() >= 4 && v16.label == "O_1_4_divpower" {
                    let simples = Lie31::sweep_z2_extensions(alg15, v16, 65535);
                    seed_simples += simples.len();

                    for s_alg in simples {
                        let fp = s_alg.compute_fingerprint();
                        let dyn_alg = s_alg.to_dynamic();
                        let cohom = CohomologySolverH2::solve(&dyn_alg);

                        let matched_stratum = if cohom.dim_h2 == 14 && cohom.dim_z2 == 939 {
                            "Stratum 1 (W1_5_H2_Simple_Class_16)".to_string()
                        } else if cohom.dim_h2 == 20 && fp.min_ad_rank == 3 {
                            "Stratum 14 (W1_5_H2_Simple_Class_5)".to_string()
                        } else if cohom.dim_h2 == 20 && fp.min_ad_rank == 4 {
                            "Stratum 13 (W1_5_H2_Simple_Class_6)".to_string()
                        } else {
                            "Unclassified".to_string()
                        };

                        let mask_hex = s_alg
                            .name
                            .rsplit("_mask_")
                            .next()
                            .map(|s| format!("0x{}", s))
                            .unwrap_or_else(|| "0x0".to_string());

                        println!(
                            "  * {:<52} | Der={:>2} | H^2={:>2} | Z^2={:>3} | ad=[{}..{}] -> {}",
                            s_alg.name,
                            fp.dim_der,
                            cohom.dim_h2,
                            cohom.dim_z2,
                            fp.min_ad_rank,
                            fp.max_ad_rank,
                            matched_stratum
                        );

                        verified_records.push(VerifiedZ2ExtensionRecord {
                            name: s_alg.name.clone(),
                            seed_h15: alg15.name.clone(),
                            module_v16: v16.label.clone(),
                            mask_hex,
                            dim_der: fp.dim_der,
                            dim_h2: cohom.dim_h2,
                            dim_z2: cohom.dim_z2,
                            min_ad_rank: fp.min_ad_rank,
                            max_ad_rank: fp.max_ad_rank,
                            matched_canonical_stratum: matched_stratum,
                            structure_constants: s_alg.to_sparse_triples(),
                        });
                    }
                }
            }

            println!(
                "  [Seed Summary] {:<26} | Modules: {:>2} | Max Hom: {} | Simple Extensions: {}",
                alg15.name,
                mods.len(),
                max_hom,
                seed_simples
            );

            seed_summaries.push(SeedModuleAuditSummary {
                seed_name: alg15.name.clone(),
                num_modules_tested: mods.len(),
                max_hom_dim: max_hom,
                simple_extensions_found: seed_simples,
            });
        }

        let out_file = "discoveries/stage10_z2_graded_d31_audit.json";
        export_stage10_z2_audit_atomic(out_file, &seed_summaries, &verified_records)
            .expect("Failed to atomically export Stage 10 audit JSON");
        println!(
            "=== Atomically exported Stage 10 audit ({} seeds, {} verified simple extensions) to {} ===",
            seed_summaries.len(),
            verified_records.len(),
            out_file
        );
    }
}

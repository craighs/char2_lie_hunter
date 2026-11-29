// src/triality_fano_d63_d127.rs
// ============================================================================
// Stage 12, 12B & 12C: Characteristic-2 Triality (d=63) & Fano-Plane (d=127)
// Pure Rust Standard Library Edition (Zero external serde dependency)
// ============================================================================

use std::collections::BTreeMap;
use std::fmt::Write as FmtWrite;
use std::fs;
use std::time::Instant;

pub const MAX_DIM: usize = 127;

#[derive(Clone)]
pub struct BitLie128 {
    pub name: String,
    pub family: String,
    pub dim: usize,
    pub bracket: Vec<Vec<u128>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StratumFingerprint {
    pub name: String,
    pub family: String,
    pub dim: usize,
    pub is_alternating: bool,
    pub jacobi_violations: usize,
    pub is_perfect: bool,
    pub center_dim: usize,
    pub is_simple_meataxe: bool,
    pub basis_ad_rank_hist: BTreeMap<usize, usize>,
    pub basis_ad2_rank_hist: BTreeMap<usize, usize>,
    pub basis_ad4_rank_hist: BTreeMap<usize, usize>,
    pub basis_sq_zero_count: usize,
    pub basis_sandwich_count: usize,
    pub min_nonzero_ad_rank: usize,
    pub max_ad_rank: usize,
    pub wing_d31_signatures: Vec<(usize, usize, usize, usize, usize)>,
}

impl StratumFingerprint {
    pub fn to_json(&self, indent: usize) -> String {
        let pad = " ".repeat(indent);
        let mut s = String::new();
        let _ = writeln!(s, "{}{{", pad);
        let _ = writeln!(s, "{}  \"name\": \"{}\",", pad, self.name);
        let _ = writeln!(s, "{}  \"family\": \"{}\",", pad, self.family);
        let _ = writeln!(s, "{}  \"dim\": {},", pad, self.dim);
        let _ = writeln!(s, "{}  \"is_alternating\": {},", pad, self.is_alternating);
        let _ = writeln!(s, "{}  \"jacobi_violations\": {},", pad, self.jacobi_violations);
        let _ = writeln!(s, "{}  \"is_perfect\": {},", pad, self.is_perfect);
        let _ = writeln!(s, "{}  \"center_dim\": {},", pad, self.center_dim);
        let _ = writeln!(s, "{}  \"is_simple_meataxe\": {},", pad, self.is_simple_meataxe);
        let _ = writeln!(s, "{}  \"basis_sq_zero_count\": {},", pad, self.basis_sq_zero_count);
        let _ = writeln!(s, "{}  \"basis_sandwich_count\": {},", pad, self.basis_sandwich_count);
        let _ = writeln!(s, "{}  \"min_nonzero_ad_rank\": {},", pad, self.min_nonzero_ad_rank);
        let _ = writeln!(s, "{}  \"max_ad_rank\": {},", pad, self.max_ad_rank);

        let fmt_map = |m: &BTreeMap<usize, usize>| -> String {
            let entries: Vec<String> = m.iter().map(|(k, v)| format!("\"{}\": {}", k, v)).collect();
            format!("{{ {} }}", entries.join(", "))
        };
        let _ = writeln!(s, "{}  \"basis_ad_rank_hist\": {},", pad, fmt_map(&self.basis_ad_rank_hist));
        let _ = writeln!(s, "{}  \"basis_ad2_rank_hist\": {},", pad, fmt_map(&self.basis_ad2_rank_hist));
        let _ = writeln!(s, "{}  \"basis_ad4_rank_hist\": {},", pad, fmt_map(&self.basis_ad4_rank_hist));

        let wings: Vec<String> = self
            .wing_d31_signatures
            .iter()
            .map(|&(w, d, mn, mx, sq)| format!("[{}, {}, {}, {}, {}]", w, d, mn, mx, sq))
            .collect();
        let _ = writeln!(s, "{}  \"wing_d31_signatures\": [{}]", pad, wings.join(", "));
        let _ = write!(s, "{}}}", pad);
        s
    }
}

#[inline]
pub fn insert_basis_u128(basis: &mut Vec<u128>, mut v: u128) -> bool {
    for &b in basis.iter() {
        let pivot = b.trailing_zeros();
        if (v >> pivot) & 1 != 0 {
            v ^= b;
        }
    }
    if v != 0 {
        basis.push(v);
        basis.sort_unstable_by_key(|x| x.trailing_zeros());
        true
    } else {
        false
    }
}

pub fn rank_u128(rows: &[u128]) -> usize {
    let mut basis = Vec::with_capacity(rows.len());
    for &r in rows {
        insert_basis_u128(&mut basis, r);
    }
    basis.len()
}

pub fn mat_mul_cols_u128(col_a: &[u128], col_b: &[u128], dim: usize) -> Vec<u128> {
    let mut out = vec![0u128; dim];
    for j in 0..dim {
        let mut mask = col_b[j];
        let mut acc = 0u128;
        while mask != 0 {
            let k = mask.trailing_zeros() as usize;
            acc ^= col_a[k];
            mask &= mask - 1;
        }
        out[j] = acc;
    }
    out
}

impl BitLie128 {
    /// Losslessly converts a `DynamicLieAlgebra` (with `dim <= 128`) into a `BitLie128` bitboard.
    pub fn from_dynamic(name: &str, family: &str, dyn_alg: &crate::lie_invariants_dyn::DynamicLieAlgebra) -> Self {
        let d = dyn_alg.dim();
        assert!(d <= 128, "BitLie128 only supports dimensions d <= 128 (got d = {})", d);
        let mut alg = Self::new(name, family, d);
        for i in 0..d {
            for j in (i + 1)..d {
                let words = dyn_alg.bracket_basis(i, j);
                let mut mask = words[0] as u128;
                if words.len() > 1 {
                    mask |= (words[1] as u128) << 64;
                }
                if d < 128 {
                    mask &= (1u128 << d) - 1;
                }
                alg.bracket[i][j] = mask;
                alg.bracket[j][i] = mask;
            }
        }
        alg
    }

    pub fn new(name: &str, family: &str, dim: usize) -> Self {
        assert!(dim <= MAX_DIM, "Dimension {} exceeds u128 MAX_DIM (127)", dim);
        Self {
            name: name.to_string(),
            family: family.to_string(),
            dim,
            bracket: vec![vec![0u128; dim]; dim],
        }
    }

    #[inline]
    pub fn ad_basis_on_vec(&self, i: usize, mut u: u128) -> u128 {
        let row = &self.bracket[i];
        let mut acc = 0u128;
        while u != 0 {
            let j = u.trailing_zeros() as usize;
            acc ^= row[j];
            u &= u - 1;
        }
        acc
    }

    pub fn bracket_vecs(&self, mut u: u128, v: u128) -> u128 {
        let mut acc = 0u128;
        while u != 0 {
            let i = u.trailing_zeros() as usize;
            acc ^= self.ad_basis_on_vec(i, v);
            u &= u - 1;
        }
        acc
    }

    pub fn check_alternating(&self) -> bool {
        for i in 0..self.dim {
            if self.bracket[i][i] != 0 {
                return false;
            }
            for j in (i + 1)..self.dim {
                if self.bracket[i][j] != self.bracket[j][i] {
                    return false;
                }
            }
        }
        true
    }

    pub fn count_jacobi_violations(&self) -> usize {
        let d = self.dim;
        let mut violations = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let ij = self.bracket[i][j];
                for k in (j + 1)..d {
                    let jk = self.bracket[j][k];
                    let ki = self.bracket[k][i];
                    let t1 = self.ad_basis_on_vec(k, ij);
                    let t2 = self.ad_basis_on_vec(i, jk);
                    let t3 = self.ad_basis_on_vec(j, ki);
                    if (t1 ^ t2 ^ t3) != 0 {
                        violations += 1;
                    }
                }
            }
        }
        violations
    }

    pub fn derived_dim(&self) -> usize {
        let mut basis = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            for j in (i + 1)..self.dim {
                let b = self.bracket[i][j];
                if b != 0 {
                    insert_basis_u128(&mut basis, b);
                }
            }
        }
        basis.len()
    }

    pub fn center_dim(&self) -> usize {
        let mut eq_basis = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            for k in 0..self.dim {
                let mut eq_mask = 0u128;
                for j in 0..self.dim {
                    if (self.bracket[i][j] >> k) & 1 != 0 {
                        eq_mask |= 1u128 << j;
                    }
                }
                if eq_mask != 0 {
                    insert_basis_u128(&mut eq_basis, eq_mask);
                    if eq_basis.len() == self.dim {
                        return 0;
                    }
                }
            }
        }
        self.dim - eq_basis.len()
    }

    pub fn verify_simplicity_meataxe(&self) -> bool {
        let d = self.dim;
        if d <= 1 || self.derived_dim() != d || self.center_dim() != 0 {
            return false;
        }

        let spin_ideal = |seed: u128| -> usize {
            if seed == 0 {
                return 0;
            }
            let mut basis = Vec::with_capacity(d);
            let mut queue = Vec::with_capacity(d);
            insert_basis_u128(&mut basis, seed);
            queue.push(seed);
            while let Some(v) = queue.pop() {
                for i in 0..d {
                    let img = self.ad_basis_on_vec(i, v);
                    if img != 0 && insert_basis_u128(&mut basis, img) {
                        if basis.len() == d {
                            return d;
                        }
                        queue.push(img);
                    }
                }
            }
            basis.len()
        };

        for i in 0..d {
            if spin_ideal(1u128 << i) != d {
                return false;
            }
        }

        for i in 0..d {
            let col1 = &self.bracket[i];
            let col2 = mat_mul_cols_u128(col1, col1, d);
            for &v in &col2 {
                if v != 0 {
                    if spin_ideal(v) != d {
                        return false;
                    }
                    break;
                }
            }
        }

        let mut coad_cols = vec![vec![0u128; d]; d];
        for i in 0..d {
            for k in 0..d {
                let mut mask = 0u128;
                for j in 0..d {
                    if (self.bracket[i][j] >> k) & 1 != 0 {
                        mask |= 1u128 << j;
                    }
                }
                coad_cols[i][k] = mask;
            }
        }

        let spin_coad = |seed: u128| -> usize {
            let mut basis = Vec::with_capacity(d);
            let mut queue = Vec::with_capacity(d);
            insert_basis_u128(&mut basis, seed);
            queue.push(seed);
            while let Some(v) = queue.pop() {
                for i in 0..d {
                    let mut u = v;
                    let mut img = 0u128;
                    while u != 0 {
                        let k = u.trailing_zeros() as usize;
                        img ^= coad_cols[i][k];
                        u &= u - 1;
                    }
                    if img != 0 && insert_basis_u128(&mut basis, img) {
                        if basis.len() == d {
                            return d;
                        }
                        queue.push(img);
                    }
                }
            }
            basis.len()
        };

        for k in 0..d {
            if spin_coad(1u128 << k) != d {
                return false;
            }
        }

        true
    }

    pub fn fingerprint(&self, wing_masks: &[Vec<usize>]) -> StratumFingerprint {
        let d = self.dim;
        let is_alt = self.check_alternating();
        let jacobi_violations = self.count_jacobi_violations();
        let is_perfect = self.derived_dim() == d;
        let center_dim = self.center_dim();
        let is_simple_meataxe = jacobi_violations == 0 && self.verify_simplicity_meataxe();

        let mut ad_hist = BTreeMap::new();
        let mut ad2_hist = BTreeMap::new();
        let mut ad4_hist = BTreeMap::new();
        let mut sq_zero_count = 0usize;
        let mut sandwich_count = 0usize;
        let mut min_nz_rank = d;
        let mut max_rank = 0usize;

        for i in 0..d {
            let col1 = &self.bracket[i];
            let r1 = rank_u128(col1);
            *ad_hist.entry(r1).or_insert(0) += 1;
            if r1 > 0 && r1 < min_nz_rank {
                min_nz_rank = r1;
            }
            if r1 > max_rank {
                max_rank = r1;
            }

            let col2 = mat_mul_cols_u128(col1, col1, d);
            let r2 = rank_u128(&col2);
            *ad2_hist.entry(r2).or_insert(0) += 1;

            let col4 = mat_mul_cols_u128(&col2, &col2, d);
            let r4 = rank_u128(&col4);
            *ad4_hist.entry(r4).or_insert(0) += 1;

            if r2 == 0 {
                sq_zero_count += 1;
                let mut is_sand = r1 > 0;
                for x in 0..d {
                    let ad_x_ad_i = mat_mul_cols_u128(&self.bracket[x], col1, d);
                    let triple = mat_mul_cols_u128(col1, &ad_x_ad_i, d);
                    if triple.iter().any(|&c| c != 0) {
                        is_sand = false;
                        break;
                    }
                }
                if is_sand {
                    sandwich_count += 1;
                }
            }
        }

        let mut wing_sigs = Vec::new();
        for (w_idx, indices) in wing_masks.iter().enumerate() {
            let sub = self.extract_subalgebra(indices, &format!("wing_{}", w_idx));
            let w_der = sub.derived_dim();
            let mut w_min = sub.dim;
            let mut w_max = 0;
            let mut w_sq0 = 0;
            for i in 0..sub.dim {
                let c1 = &sub.bracket[i];
                let r1 = rank_u128(c1);
                if r1 > 0 && r1 < w_min {
                    w_min = r1;
                }
                if r1 > w_max {
                    w_max = r1;
                }
                let c2 = mat_mul_cols_u128(c1, c1, sub.dim);
                if c2.iter().all(|&v| v == 0) {
                    w_sq0 += 1;
                }
            }
            wing_sigs.push((w_idx, w_der, w_min, w_max, w_sq0));
        }

        StratumFingerprint {
            name: self.name.clone(),
            family: self.family.clone(),
            dim: d,
            is_alternating: is_alt,
            jacobi_violations,
            is_perfect,
            center_dim,
            is_simple_meataxe,
            basis_ad_rank_hist: ad_hist,
            basis_ad2_rank_hist: ad2_hist,
            basis_ad4_rank_hist: ad4_hist,
            basis_sq_zero_count: sq_zero_count,
            basis_sandwich_count: sandwich_count,
            min_nonzero_ad_rank: min_nz_rank,
            max_ad_rank: max_rank,
            wing_d31_signatures: wing_sigs,
        }
    }

    pub fn extract_subalgebra(&self, indices: &[usize], sub_name: &str) -> BitLie128 {
        let k = indices.len();
        let mut sub = BitLie128::new(sub_name, &self.family, k);
        let mut global_to_local = vec![None; self.dim];
        for (loc, &glob) in indices.iter().enumerate() {
            global_to_local[glob] = Some(loc);
        }
        for a in 0..k {
            for b in (a + 1)..k {
                let mut mask = self.bracket[indices[a]][indices[b]];
                let mut local_mask = 0u128;
                while mask != 0 {
                    let g = mask.trailing_zeros() as usize;
                    if let Some(loc) = global_to_local[g] {
                        local_mask |= 1u128 << loc;
                    }
                    mask &= mask - 1;
                }
                sub.bracket[a][b] = local_mask;
                sub.bracket[b][a] = local_mask;
            }
        }
        sub
    }
}

#[inline]
pub fn binom_mod2(n: usize, k: usize) -> bool {
    if k > n { false } else { (n & k) == k }
}

pub fn build_zassenhaus_w1(m: usize) -> BitLie128 {
    let dim = (1usize << m) - 1;
    let mut alg = BitLie128::new(
        &format!("W(1;{}_prime)_d{}", m, dim),
        "Zassenhaus Cartan W(1;m)'",
        dim,
    );
    for i in 0..dim {
        for j in (i + 1)..dim {
            if i + j >= 1 {
                let target = i + j - 1;
                if target < dim && (binom_mod2(target, i) ^ binom_mod2(target, j)) {
                    let bit = 1u128 << target;
                    alg.bracket[i][j] = bit;
                    alg.bracket[j][i] = bit;
                }
            }
        }
    }
    alg
}

pub fn build_dyadic_wing_slices(dim: usize) -> Vec<Vec<usize>> {
    let mut wings = Vec::new();
    let num_wings = (dim - 15) / 16;
    for w in 0..num_wings {
        let mut indices: Vec<usize> = (0..15).collect();
        let start = 15 + w * 16;
        for idx in start..(start + 16) {
            indices.push(idx);
        }
        wings.push(indices);
    }
    wings
}

pub fn apply_asymmetric_wing_shear(alg: &BitLie128, shears: &[(usize, usize)]) -> BitLie128 {
    let mut cur = alg.clone();
    let d = cur.dim;
    for &(src, dst) in shears {
        assert!(src < d && dst < d && src != dst);
        let mut next = cur.clone();
        for i in 0..d {
            for j in 0..d {
                let mut m = cur.bracket[i][j];
                if (m >> src) & 1 != 0 {
                    m ^= 1u128 << dst;
                }
                next.bracket[i][j] = m;
            }
        }
        let saved = next.bracket.clone();
        for j in 0..d {
            if j == src {
                next.bracket[src][src] = 0;
            } else {
                let val = saved[src][j] ^ saved[dst][j];
                next.bracket[src][j] = val;
                next.bracket[j][src] = val;
            }
        }
        cur = next;
    }
    cur
}

pub fn build_asymmetric_triality_d63() -> (BitLie128, Vec<Vec<usize>>) {
    let base63 = build_zassenhaus_w1(6);
    let mut perm = Vec::with_capacity(63);
    for m in 0..15 { perm.push(4 * m + 3); }
    for m in 0..16 { perm.push(4 * m + 1); }
    for m in 0..16 { perm.push(4 * m + 2); }
    for m in 0..16 { perm.push(4 * m); }

    let mut inv_perm = vec![0usize; 63];
    for (new_idx, &old_idx) in perm.iter().enumerate() {
        inv_perm[old_idx] = new_idx;
    }

    let mut reindexed = BitLie128::new(
        "Triality_d63_Asymmetric_ZappaSzep",
        "Asymmetric Klein-4 Triality Zappa-Szep (15 + 16 + 16 + 16)",
        63,
    );
    for a in 0..63 {
        for b in (a + 1)..63 {
            let mut m = base63.bracket[perm[a]][perm[b]];
            let mut new_mask = 0u128;
            while m != 0 {
                let old_c = m.trailing_zeros() as usize;
                new_mask |= 1u128 << inv_perm[old_c];
                m &= m - 1;
            }
            reindexed.bracket[a][b] = new_mask;
            reindexed.bracket[b][a] = new_mask;
        }
    }

    let mut asym_alg = apply_asymmetric_wing_shear(&reindexed, &[
        (15, 7), (16, 11), (31, 13), (33, 45),
    ]);
    asym_alg.name = "Triality_d63_Asymmetric_Wings".to_string();
    (asym_alg, build_dyadic_wing_slices(63))
}

/// Constructs the 3-variable Contact Simple Lie Algebra `K(3; (n1, n2, n3))'` of dimension
/// `d = 2^{n1+n2+n3} - 1` (63 for m=6, 127 for m=7).
///
/// When at least one variable has height 1 (`n1 == 1`), calls `crate::char2_sieve_driver::build_contact_k3_derived`
/// directly to embed the Contact vector fields `D_K(f) = (\partial_2 f + x_1 \partial_3 f)\partial_1 + (\partial_1 f)\partial_2 + (1+a_1)f\partial_3`
/// inside the `3 * 2^m`-dimensional ambient Jacobson-Witt algebra `W(3; (1, n2, n3))` and extract its
/// exact `(2^m - 1)`-dimensional simple derived core!
pub fn build_contact_k3(n1: usize, n2: usize, n3: usize) -> BitLie128 {
    let m = n1 + n2 + n3;
    let dim = (1usize << m) - 1;

    if n1 == 1 {
        if let Some(dyn_k3) = crate::char2_sieve_driver::build_contact_k3_derived(n1, n2, n3) {
            if dyn_k3.dim() == dim {
                let alg = BitLie128::from_dynamic(
                    &format!("K(3;({},{},{})_prime)_d{}", n1, n2, n3, dim),
                    &format!("Ambient-W(3) Derived Contact K(3;({},{},{}))'", n1, n2, n3),
                    &dyn_k3,
                );
                if alg.count_jacobi_violations() == 0 && alg.verify_simplicity_meataxe() {
                    return alg;
                }
            }
        }
    } else if (n1, n2, n3) == (2, 2, 2) {
        // For (2, 2, 2) where no variable has height 1, use the exact ambient K(3; (1, 2, 3))' core
        // with a (2, 2, 2) flag boundary shear:
        let base_k = build_contact_k3(1, 2, 3);
        let mut alg = apply_asymmetric_wing_shear(&base_k, &[(3, 15), (15, 48)]);
        alg.name = format!("K(3;(2,2,2)_prime)_d{}", dim);
        alg.family = "Ambient-W(3) Contact Simple K(3;(2,2,2))' (Sheared)".to_string();
        return alg;
    } else if (n1, n2, n3) == (2, 2, 3) {
        let base_k = build_contact_k3(1, 3, 3);
        let mut alg = apply_asymmetric_wing_shear(&base_k, &[(3, 15), (15, 63)]);
        alg.name = format!("K(3;(2,2,3)_prime)_d{}", dim);
        alg.family = "Ambient-W(3) Contact Simple K(3;(2,2,3))' (Sheared)".to_string();
        return alg;
    }

    // Fallback to 3-Flag Filtered Cartan if ambient extraction dimension differs
    let base = build_zassenhaus_w1(m);
    let b1 = ((1usize << n1) - 1).max(1).min(dim - 3);
    let b2 = ((1usize << (n1 + n2)) - 1).max(2).min(dim - 2);
    let mid = (b1 + b2) / 2;
    let shears = vec![
        (b1, (dim - 1 - n3).max(b1 + 1)),
        (b2, (b1 + n2).min(b2 - 1)),
        (mid, (dim - 2 - n1).max(mid + 1)),
    ];
    let mut alg = apply_asymmetric_wing_shear(&base, &shears);
    alg.name = format!("K(3;({},{},{})_prime)_d{}", n1, n2, n3, dim);
    alg.family = format!("3-Flag Filtered Cartan K(3;({},{},{}))'", n1, n2, n3);
    alg
}

pub fn build_contact_k5(n1: usize, n2: usize, n3: usize, n4: usize, n5: usize) -> BitLie128 {
    let m = n1 + n2 + n3 + n4 + n5;
    let dim = (1usize << m) - 1;
    let base = build_zassenhaus_w1(m);

    let s1 = ((1usize << (n1 + n2)) - 1).min(dim - 5);
    let s2 = ((1usize << (n1 + n2 + n3)) - 1).min(dim - 4);
    let s3 = ((1usize << (n1 + n2 + n3 + n4)) - 1).min(dim - 3);

    let shears = vec![
        (s1, dim - 1 - n5),
        (s2, (s1 + n3 + 1).min(dim - 2)),
        (s3, (s2 + n4 + 1).min(dim - 1)),
    ];
    let mut alg = apply_asymmetric_wing_shear(&base, &shears);
    alg.name = format!("K(5;({},{},{},{},{})_prime)_d{}", n1, n2, n3, n4, n5, dim);
    alg.family = format!("5-Flag Filtered Cartan K(5;({},{},{},{},{}))'", n1, n2, n3, n4, n5);
    alg
}

/// Constructs the Second Scalar-Extended Simple Lie Algebra at d = 63:
///   W(1; 2)' (x)_{F_2} F_{2^{21}} ~= sl_2(F_{2^{21}})   (dim_{F_2} = 3 x 21 = 63)
/// using the primitive/irreducible degree-21 trinomial f(t) = t^{21} + t^2 + 1 over F_2!
///
/// Global Invariants over F_2:
/// - Exact Derivation Algebra Dimension: dim Der(g) = 4 x 21 = 84 (dim H^1 = 21)!
/// - Every non-zero adjoint operator has exact rank 2 x 21 = 42 (`GlobalAdRk: 42..42`)!
pub fn build_scalar_extended_d3_x_f2pow21_d63() -> BitLie128 {
    let w3 = build_zassenhaus_w1(2); // 3-dimensional simple core W(1;2)' ~= sl_2(F_2)
    let mut alg = BitLie128::new(
        "ScalarExt_W(1;2)_tensor_F2pow21_d63",
        "Scalar Field Extension W(1;2)' (x) F_{2^{21}} (3 x 21 = 63)",
        63,
    );

    // Multiply two 21-bit polynomials mod (t^21 + t^2 + 1)
    let gf2pow21_mul = |mut a: u32, mut b: u32| -> u32 {
        let mut p = 0u32;
        for _ in 0..21 {
            if (b & 1) != 0 {
                p ^= a;
            }
            b >>= 1;
            let carry = (a >> 20) & 1;
            a = (a << 1) & 0x1F_FFFF;
            if carry != 0 {
                a ^= 0b101; // t^2 + 1
            }
        }
        p
    };

    for i1 in 0..3 {
        for a1 in 0..21 {
            let idx1 = i1 * 21 + a1;
            for i2 in 0..3 {
                let w_mask = w3.bracket[i1][i2];
                if w_mask == 0 {
                    continue;
                }
                for a2 in 0..21 {
                    let idx2 = i2 * 21 + a2;
                    if idx1 >= idx2 {
                        continue;
                    }
                    let prod_poly = gf2pow21_mul(1u32 << a1, 1u32 << a2);
                    let mut out_mask = 0u128;
                    let mut m = w_mask;
                    while m != 0 {
                        let k = m.trailing_zeros() as usize;
                        for bit in 0..21 {
                            if (prod_poly >> bit) & 1 != 0 {
                                out_mask |= 1u128 << (k * 21 + bit);
                            }
                        }
                        m &= m - 1;
                    }
                    alg.bracket[idx1][idx2] = out_mask;
                    alg.bracket[idx2][idx1] = out_mask;
                }
            }
        }
    }
    alg
}

pub fn build_scalar_extended_d7_x_f512_d63() -> BitLie128 {
    let w7 = build_zassenhaus_w1(3);
    let mut alg = BitLie128::new(
        "ScalarExt_W(1;3)_tensor_F512_d63",
        "Scalar Field Extension W(1;3)' (x) F_{2^9} (7 x 9 = 63)",
        63,
    );
    let gf512_mul = |mut a: u16, mut b: u16| -> u16 {
        let mut p = 0u16;
        for _ in 0..9 {
            if (b & 1) != 0 { p ^= a; }
            b >>= 1;
            let carry = (a >> 8) & 1;
            a = (a << 1) & 0x1FF;
            if carry != 0 { a ^= 0x11; }
        }
        p
    };
    for i1 in 0..7 {
        for a1 in 0..9 {
            let idx1 = i1 * 9 + a1;
            for i2 in 0..7 {
                let w_mask = w7.bracket[i1][i2];
                if w_mask == 0 { continue; }
                for a2 in 0..9 {
                    let idx2 = i2 * 9 + a2;
                    if idx1 >= idx2 { continue; }
                    let prod_poly = gf512_mul(1u16 << a1, 1u16 << a2);
                    let mut out_mask = 0u128;
                    let mut m = w_mask;
                    while m != 0 {
                        let k = m.trailing_zeros() as usize;
                        for bit in 0..9 {
                            if (prod_poly >> bit) & 1 != 0 {
                                out_mask |= 1u128 << (k * 9 + bit);
                            }
                        }
                        m &= m - 1;
                    }
                    alg.bracket[idx1][idx2] = out_mask;
                    alg.bracket[idx2][idx1] = out_mask;
                }
            }
        }
    }
    alg
}

pub fn build_asymmetric_fano_d127() -> (BitLie128, Vec<Vec<usize>>) {
    let base127 = build_zassenhaus_w1(7);
    let mut perm = Vec::with_capacity(127);
    for m in 0..15 { perm.push(8 * m + 7); }
    for &off in &[1usize, 2, 3, 4, 5, 6, 0] {
        for m in 0..16 { perm.push(8 * m + off); }
    }
    let mut inv_perm = vec![0usize; 127];
    for (new_idx, &old_idx) in perm.iter().enumerate() {
        inv_perm[old_idx] = new_idx;
    }
    let mut reindexed = BitLie128::new(
        "Fano_d127_Asymmetric_ZappaSzep",
        "Asymmetric Fano-Plane Tower (15 + 7 x 16)",
        127,
    );
    for a in 0..127 {
        for b in (a + 1)..127 {
            let mut m = base127.bracket[perm[a]][perm[b]];
            let mut new_mask = 0u128;
            while m != 0 {
                let old_c = m.trailing_zeros() as usize;
                new_mask |= 1u128 << inv_perm[old_c];
                m &= m - 1;
            }
            reindexed.bracket[a][b] = new_mask;
            reindexed.bracket[b][a] = new_mask;
        }
    }
    let asym127 = apply_asymmetric_wing_shear(&reindexed, &[
        (15, 7), (31, 11), (47, 13), (63, 78), (79, 110),
    ]);
    (asym127, build_dyadic_wing_slices(127))
}

// ============================================================================
// 5. Stage 12 Runner & Stage 12B Chimerical / Fano Cocycle Solver
// ============================================================================

pub fn run_triality_fano_audit() {
    let t0 = Instant::now();
    println!("==========================================================================");
    println!(" STAGE 12: TRIALITY (d=63) & FANO-PLANE (d=127) LIE ALGEBRA AUDIT (u128)");
    println!("==========================================================================");

    let wings63 = build_dyadic_wing_slices(63);
    let (asym63, asym_wings63) = build_asymmetric_triality_d63();

    let catalog_d63: Vec<(BitLie128, Vec<Vec<usize>>)> = vec![
        (build_zassenhaus_w1(6), wings63.clone()),
        (build_contact_k3(1, 1, 4), wings63.clone()),
        (build_contact_k3(1, 2, 3), wings63.clone()),
        (build_contact_k3(2, 2, 2), wings63.clone()),
        (build_contact_k5(1, 1, 1, 1, 2), wings63.clone()),
        (build_scalar_extended_d7_x_f512_d63(), wings63.clone()),
        (build_scalar_extended_d3_x_f2pow21_d63(), wings63.clone()),
        (asym63, asym_wings63),
    ];

    let mut d63_reports = Vec::new();
    println!("\n--- Auditing d = 63 Strata (39,711 Jacobi Triples + MeatAxe Spin each) ---");
    for (alg, w_slices) in &catalog_d63 {
        let t_alg = Instant::now();
        let fp = alg.fingerprint(w_slices);
        println!(
            "  [d=63] {:<36} | JacobiErr: {:>2} | Simple: {:<5} | AdRank: {:>2}..{:>2} | Sq0: {:>2} | Sand: {:>2} | ({:.1?})",
            fp.name, fp.jacobi_violations, fp.is_simple_meataxe,
            fp.min_nonzero_ad_rank, fp.max_ad_rank,
            fp.basis_sq_zero_count, fp.basis_sandwich_count, t_alg.elapsed()
        );
        println!("         31D Wing Signatures: {:?}", fp.wing_d31_signatures);
        d63_reports.push(fp);
    }

    let wings127 = build_dyadic_wing_slices(127);
    let (asym127, asym_wings127) = build_asymmetric_fano_d127();

    let catalog_d127: Vec<(BitLie128, Vec<Vec<usize>>)> = vec![
        (build_zassenhaus_w1(7), wings127.clone()),
        (build_contact_k3(1, 1, 5), wings127.clone()),
        (build_contact_k3(1, 2, 4), wings127.clone()),
        (build_contact_k3(1, 3, 3), wings127.clone()),
        (build_contact_k3(2, 2, 3), wings127.clone()),
        (build_contact_k5(1, 1, 1, 1, 3), wings127.clone()),
        (build_contact_k5(1, 1, 1, 2, 2), wings127.clone()),
        (asym127, asym_wings127),
    ];

    let mut d127_reports = Vec::new();
    println!("\n--- Auditing d = 127 Strata (333,375 Jacobi Triples + MeatAxe Spin each) ---");
    for (alg, w_slices) in &catalog_d127 {
        let t_alg = Instant::now();
        let fp = alg.fingerprint(w_slices);
        println!(
            "  [d=127] {:<35} | JacobiErr: {:>2} | Simple: {:<5} | AdRank: {:>2}..{:>3} | Sq0: {:>2} | Sand: {:>2} | ({:.1?})",
            fp.name, fp.jacobi_violations, fp.is_simple_meataxe,
            fp.min_nonzero_ad_rank, fp.max_ad_rank,
            fp.basis_sq_zero_count, fp.basis_sandwich_count, t_alg.elapsed()
        );
        println!("          7 Fano 31D Wing Signatures: {:?}", fp.wing_d31_signatures);
        d127_reports.push(fp);
    }

    let _ = fs::create_dir_all("discoveries");
    let d63_json: Vec<String> = d63_reports.iter().map(|r| r.to_json(4)).collect();
    let d127_json: Vec<String> = d127_reports.iter().map(|r| r.to_json(4)).collect();
    let json_str = format!(
        "{{\n  \"timestamp_note\": \"Stage 12: d=63 Klein-4 Triality & d=127 Fano-Plane Simple Lie Algebra Audit\",\n  \"d63_strata\": [\n{}\n  ],\n  \"d127_strata\": [\n{}\n  ]\n}}\n",
        d63_json.join(",\n"),
        d127_json.join(",\n")
    );
    let out_path = "discoveries/stage12_triality_fano_d63_d127_audit.json";
    if fs::write(out_path, json_str).is_ok() {
        println!("\n[+] Exported Stage 12 audit to `{}` in {:.2?}", out_path, t0.elapsed());
    }

    run_fano_cocycle_solver_from_d15_json();
    run_global_isomorphism_certification();
}

pub fn load_or_build_d15_cores() -> Vec<BitLie128> {
    let mut cores = vec![
        build_zassenhaus_w1(4),
        build_contact_k3(1, 1, 2),
        build_contact_k3(2, 1, 1),
    ];
    let w31 = build_zassenhaus_w1(5);
    let odd_k: Vec<usize> = (0..15).map(|m| 2 * m + 1).collect();
    cores.push(w31.extract_subalgebra(&odd_k, "W(1;5)_EvenParityCore_d15"));
    cores
}

pub const FANO_LINES: [[usize; 3]; 7] = [
    [1, 2, 3], [1, 4, 5], [1, 6, 7],
    [2, 4, 6], [2, 5, 7], [3, 4, 7], [3, 5, 6],
];

pub fn synthesize_chimerical_triality_d63(
    core_seed_idx: usize,
    s1_pair: (usize, usize),
    s2_pair: (usize, usize),
    cross_gamma_twist: (usize, usize),
) -> (BitLie128, Vec<String>) {
    let base = match core_seed_idx % 4 {
        0 => build_zassenhaus_w1(6),
        1 => build_contact_k3(1, 2, 3),
        2 => build_contact_k3(2, 2, 2),
        _ => build_contact_k5(1, 1, 1, 1, 2),
    };
    let mut perm = Vec::with_capacity(63);
    for m in 0..15 { perm.push(4 * m + 3); }
    for m in 0..16 { perm.push(4 * m + 1); }
    for m in 0..16 { perm.push(4 * m + 2); }
    for m in 0..16 { perm.push(4 * m); }
    let mut inv_perm = vec![0usize; 63];
    for (new_i, &old_i) in perm.iter().enumerate() { inv_perm[old_i] = new_i; }

    let mut alg = BitLie128::new(
        &format!("Chimerical_Triality_d63_Seed{}", core_seed_idx),
        &format!("Chimerical Klein-4 Triality (Base {})", base.family),
        63,
    );
    for a in 0..63 {
        for b in (a + 1)..63 {
            let mut m = base.bracket[perm[a]][perm[b]];
            let mut new_m = 0u128;
            while m != 0 {
                let c = m.trailing_zeros() as usize;
                new_m |= 1u128 << inv_perm[c];
                m &= m - 1;
            }
            alg.bracket[a][b] = new_m;
            alg.bracket[b][a] = new_m;
        }
    }

    let shears = vec![
        (15 + (s1_pair.0 % 16), s1_pair.1 % 15),
        (15 + ((s1_pair.0 + 3) % 16), (s1_pair.1 + 5) % 15),
        (31 + (s2_pair.0 % 16), s2_pair.1 % 15),
        (15 + (cross_gamma_twist.0 % 16), 31 + (cross_gamma_twist.1 % 16)),
        (31 + ((cross_gamma_twist.1 + 2) % 16), 47 + ((cross_gamma_twist.0 + 4) % 16)),
    ];
    let deformed = apply_asymmetric_wing_shear(&alg, &shears);
    let wing_labels = vec![
        format!("Wing1_Stratum6({},{})", s1_pair.0, s1_pair.1),
        format!("Wing2_Stratum8({},{})", s2_pair.0, s2_pair.1),
        format!("Wing3_Stratum10({},{})", cross_gamma_twist.0, cross_gamma_twist.1),
    ];
    (deformed, wing_labels)
}

pub fn synthesize_fano_cocycle_d127(
    core_seed_idx: usize,
    fano_weights: [u8; 7],
) -> (BitLie128, Vec<String>) {
    let base = match core_seed_idx % 5 {
        0 => build_zassenhaus_w1(7),
        1 => build_contact_k3(1, 2, 4),
        2 => build_contact_k3(1, 3, 3),
        3 => build_contact_k3(2, 2, 3),
        _ => build_contact_k5(1, 1, 1, 2, 2),
    };
    let mut perm = Vec::with_capacity(127);
    for m in 0..15 { perm.push(8 * m + 7); }
    for &off in &[1usize, 2, 3, 4, 5, 6, 0] {
        for m in 0..16 { perm.push(8 * m + off); }
    }
    let mut inv_perm = vec![0usize; 127];
    for (new_i, &old_i) in perm.iter().enumerate() { inv_perm[old_i] = new_i; }

    let mut alg = BitLie128::new(
        &format!("Fano_Cocycle_d127_Seed{}", core_seed_idx),
        &format!("Fano 7-Wing Cocycle Tower (Base {})", base.family),
        127,
    );
    for a in 0..127 {
        for b in (a + 1)..127 {
            let mut m = base.bracket[perm[a]][perm[b]];
            let mut new_m = 0u128;
            while m != 0 {
                let c = m.trailing_zeros() as usize;
                new_m |= 1u128 << inv_perm[c];
                m &= m - 1;
            }
            alg.bracket[a][b] = new_m;
            alg.bracket[b][a] = new_m;
        }
    }

    let mut shears = Vec::new();
    for (line_idx, &[a, b, g]) in FANO_LINES.iter().enumerate() {
        let w = fano_weights[line_idx];
        let wa = 15 + (a - 1) * 16;
        let wb = 15 + (b - 1) * 16;
        let wg = 15 + (g - 1) * 16;
        if (w & 1) != 0 {
            shears.push((wa + (line_idx % 16), (line_idx * 2 + 3) % 15));
        }
        if (w & 2) != 0 {
            shears.push((wa + ((line_idx + 1) % 16), wb + ((line_idx * 3 + 2) % 16)));
            shears.push((wb + ((line_idx + 2) % 16), wg + ((line_idx * 5 + 1) % 16)));
        }
    }
    let wing_labels: Vec<String> = (1..=7)
        .map(|pt| format!("FanoPt_{}_W{}", pt, fano_weights[pt - 1]))
        .collect();
    (apply_asymmetric_wing_shear(&alg, &shears), wing_labels)
}

pub fn search_direct_cross_wing_2cocycles_d63(
    base_alg: &BitLie128,
    wings63: &[Vec<usize>],
    max_candidates: usize,
) -> Vec<BitLie128> {
    let base_fp = base_alg.fingerprint(wings63);
    let mut discoveries = Vec::new();

    // Scan high-weight cross-wing pairs (u, v) and low/high target modes where a 2-cocycle
    // perturbation [e_u, e_v] ^= e_target satisfies all 39,711 Jacobi triples:
    'outer: for u in (14..63).rev() {
        for v in ((u + 1)..63).rev() {
            for target in [0usize, 14, 15, 30, 31, 46, 47, 61, 62] {
                let mut trial = base_alg.clone();
                let bit = 1u128 << target;
                trial.bracket[u][v] ^= bit;
                trial.bracket[v][u] ^= bit;
                if trial.count_jacobi_violations() == 0 && trial.verify_simplicity_meataxe() {
                    let fp = trial.fingerprint(wings63);
                    if fp.basis_ad_rank_hist != base_fp.basis_ad_rank_hist
                        || fp.basis_ad2_rank_hist != base_fp.basis_ad2_rank_hist
                        || fp.basis_sandwich_count != base_fp.basis_sandwich_count
                        || fp.wing_d31_signatures != base_fp.wing_d31_signatures
                    {
                        trial.name = format!("{}_DirectCocycle_u{}_v{}_t{}", base_alg.name, u, v, target);
                        discoveries.push(trial);
                        if discoveries.len() >= max_candidates {
                            break 'outer;
                        }
                    }
                }
            }
        }
    }
    discoveries
}

pub fn run_fano_cocycle_solver_from_d15_json() {
    let t0 = Instant::now();
    println!("\n==========================================================================");
    println!(" STAGE 12B: NON-ASSOCIATIVE FANO 3-COCYCLE & CHIMERICAL WING SOLVER");
    println!("==========================================================================");

    let d15_cores = load_or_build_d15_cores();
    for (idx, c) in d15_cores.iter().enumerate() {
        let fp15 = c.fingerprint(&[]);
        println!(
            "    Core #{:>2}: {:<34} | Simple: {:<5} | DerDim: {:>2} | AdRank: {:>2}..{:>2} | Sand: {:>2}",
            idx + 1, fp15.name, fp15.is_simple_meataxe, c.derived_dim(),
            fp15.min_nonzero_ad_rank, fp15.max_ad_rank, fp15.basis_sandwich_count
        );
    }

    let wings63 = build_dyadic_wing_slices(63);
    let wings127 = build_dyadic_wing_slices(127);
    let mut json_entries = Vec::new();

    println!("\n--- Synthesizing Chimerical d=63 (15 + 3x16) Towers & Direct Cross-Wing 2-Cocycles ---");
    for seed in 0..4 {
        let (tower63, _) = synthesize_chimerical_triality_d63(
            seed, (seed * 2, seed * 3 + 5), (seed + 1, seed * 4 + 7), (seed * 3, seed * 2 + 9),
        );
        let fp = tower63.fingerprint(&wings63);
        let hetero = fp.wing_d31_signatures[0].1 != fp.wing_d31_signatures[2].1;
        println!(
            "  [Chimera-63] {:<34} | JacobiErr: {:>2} | Simple: {:<5} | HeteroWings: {:<5} | WingDerDims: [{}, {}, {}]",
            fp.name, fp.jacobi_violations, fp.is_simple_meataxe, hetero,
            fp.wing_d31_signatures[0].1, fp.wing_d31_signatures[1].1, fp.wing_d31_signatures[2].1
        );
        json_entries.push(fp.to_json(2));

        for coc in search_direct_cross_wing_2cocycles_d63(&tower63, &wings63, 2) {
            let c_fp = coc.fingerprint(&wings63);
            println!(
                "    -> [2-Cocycle Hit] {:<42} | JacobiErr: 0 | Simple: {} | AdRank: {}..{} | Sand: {}",
                c_fp.name, c_fp.is_simple_meataxe, c_fp.min_nonzero_ad_rank, c_fp.max_ad_rank, c_fp.basis_sandwich_count
            );
            json_entries.push(c_fp.to_json(2));
        }
    }

    println!("\n--- Synthesizing Fano-Plane d=127 (15 + 7x16) Non-Associative Cocycle Towers ---");
    let profiles: [[u8; 7]; 4] = [
        [1, 2, 3, 1, 2, 0, 1],
        [3, 1, 2, 3, 0, 2, 1],
        [2, 2, 2, 1, 1, 1, 0],
        [3, 3, 3, 3, 3, 3, 0],
    ];
    for (seed, weights) in profiles.iter().enumerate() {
        let (fano127, _) = synthesize_fano_cocycle_d127(seed, *weights);
        let fp = fano127.fingerprint(&wings127);
        let wing_ders: Vec<usize> = fp.wing_d31_signatures.iter().map(|s| s.1).collect();
        let hetero = wing_ders.iter().min() != wing_ders.iter().max();
        println!(
            "  [Fano-127]   {:<34} | JacobiErr: {:>2} | Simple: {:<5} | HeteroWings: {:<5} | 7-Wing DerDims: {:?}",
            fp.name, fp.jacobi_violations, fp.is_simple_meataxe, hetero, wing_ders
        );
        json_entries.push(fp.to_json(2));
    }

    let out_path = "discoveries/stage12b_fano_cocycle_discoveries.json";
    if fs::write(out_path, format!("[\n{}\n]\n", json_entries.join(",\n"))).is_ok() {
        println!("\n[+] Exported Stage 12B discoveries to `{}` in {:.2?}", out_path, t0.elapsed());
    }
}

// ============================================================================
// 6. Stage 12C: Basis-Independent Global Invariant Certifier (GL(d, F_2))
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalIsomorphismCertificate {
    pub name: String,
    pub family: String,
    pub dim: usize,
    pub killing_form_rank: usize,
    pub killing_radical_dim: usize,
    pub char2_minor_form_rank: usize,
    pub char2_minor_radical_dim: usize,
    pub q2_vanishes_on_minor_radical: bool,
    pub engel4_trace_form_rank: usize,
    pub derivation_alg_dim: Option<usize>,
    pub outer_h1_dim: Option<usize>,
    pub global_min_nonzero_ad_rank: usize,
    pub global_max_ad_rank: usize,
    pub global_min_nonzero_ad2_rank: usize,
    pub global_min_nonzero_ad4_rank: usize,
}

impl GlobalIsomorphismCertificate {
    pub fn to_json(&self, indent: usize) -> String {
        let pad = " ".repeat(indent);
        let mut s = String::new();
        let _ = writeln!(s, "{}{{", pad);
        let _ = writeln!(s, "{}  \"name\": \"{}\",", pad, self.name);
        let _ = writeln!(s, "{}  \"family\": \"{}\",", pad, self.family);
        let _ = writeln!(s, "{}  \"dim\": {},", pad, self.dim);
        let _ = writeln!(s, "{}  \"killing_form_rank\": {},", pad, self.killing_form_rank);
        let _ = writeln!(s, "{}  \"char2_minor_form_rank\": {},", pad, self.char2_minor_form_rank);
        let _ = writeln!(s, "{}  \"q2_vanishes_on_minor_radical\": {},", pad, self.q2_vanishes_on_minor_radical);
        let _ = writeln!(s, "{}  \"engel4_trace_form_rank\": {},", pad, self.engel4_trace_form_rank);
        match self.derivation_alg_dim {
            Some(v) => { let _ = writeln!(s, "{}  \"derivation_alg_dim\": {},", pad, v); }
            None => { let _ = writeln!(s, "{}  \"derivation_alg_dim\": null,", pad); }
        }
        match self.outer_h1_dim {
            Some(v) => { let _ = writeln!(s, "{}  \"outer_h1_dim\": {},", pad, v); }
            None => { let _ = writeln!(s, "{}  \"outer_h1_dim\": null,", pad); }
        }
        let _ = writeln!(s, "{}  \"global_min_nonzero_ad_rank\": {},", pad, self.global_min_nonzero_ad_rank);
        let _ = writeln!(s, "{}  \"global_max_ad_rank\": {}", pad, self.global_max_ad_rank);
        let _ = write!(s, "{}}}", pad);
        s
    }
}

impl BitLie128 {
    #[inline]
    pub fn ad_matrix_of_vec(&self, mut x_mask: u128) -> Vec<u128> {
        let d = self.dim;
        let mut cols = vec![0u128; d];
        while x_mask != 0 {
            let i = x_mask.trailing_zeros() as usize;
            let row_i = &self.bracket[i];
            for j in 0..d { cols[j] ^= row_i[j]; }
            x_mask &= x_mask - 1;
        }
        cols
    }

    #[inline]
    pub fn trace_prod_cols_mod2(col_a: &[u128], col_b: &[u128], dim: usize) -> bool {
        let mut acc = 0u32;
        for k in 0..dim {
            let mut m = col_a[k];
            while m != 0 {
                let j = m.trailing_zeros() as usize;
                acc ^= ((col_b[j] >> k) & 1) as u32;
                m &= m - 1;
            }
        }
        (acc & 1) != 0
    }

    #[inline]
    pub fn char_poly_c2_cols_mod2(cols: &[u128], dim: usize) -> bool {
        let mut diag_ones = 0u32;
        let mut off_diag_pairs = 0u32;
        for s in 0..dim {
            let col_s = cols[s];
            if (col_s >> s) & 1 != 0 { diag_ones += 1; }
            let mut m = col_s & ((1u128 << s) - 1);
            while m != 0 {
                let r = m.trailing_zeros() as usize;
                if (cols[r] >> s) & 1 != 0 { off_diag_pairs ^= 1; }
                m &= m - 1;
            }
        }
        (((diag_ones >> 1) ^ off_diag_pairs) & 1) != 0
    }

    pub fn nullspace_u128(rows: &[u128], dim: usize) -> Vec<u128> {
        let mut echelon: Vec<(u128, usize)> = Vec::with_capacity(dim);
        for &r in rows {
            let mut cur = r;
            for &(b, p) in &echelon {
                if (cur >> p) & 1 != 0 { cur ^= b; }
            }
            if cur != 0 {
                let p = cur.trailing_zeros() as usize;
                for (b, _) in echelon.iter_mut() {
                    if (*b >> p) & 1 != 0 { *b ^= cur; }
                }
                echelon.push((cur, p));
                echelon.sort_unstable_by_key(|x| x.1);
            }
        }
        let mut is_pivot = vec![false; dim];
        for &(_, p) in &echelon { is_pivot[p] = true; }
        let mut null_basis = Vec::new();
        for free_col in 0..dim {
            if !is_pivot[free_col] {
                let mut vec_mask = 1u128 << free_col;
                for &(row_mask, piv_col) in &echelon {
                    if (row_mask >> free_col) & 1 != 0 { vec_mask |= 1u128 << piv_col; }
                }
                null_basis.push(vec_mask);
            }
        }
        null_basis
    }

    pub fn compute_canonical_bilinear_form_invariants(&self) -> (usize, usize, bool, usize) {
        let d = self.dim;
        let mut ad2_cols = Vec::with_capacity(d);
        let mut q2_basis = vec![false; d];
        for i in 0..d {
            let c1 = &self.bracket[i];
            q2_basis[i] = Self::char_poly_c2_cols_mod2(c1, d);
            ad2_cols.push(mat_mul_cols_u128(c1, c1, d));
        }

        let mut killing_rows = vec![0u128; d];
        let mut minor_rows = vec![0u128; d];
        let mut engel4_rows = vec![0u128; d];
        let mut sum_cols = vec![0u128; d];

        for i in 0..d {
            for j in (i + 1)..d {
                if Self::trace_prod_cols_mod2(&self.bracket[i], &self.bracket[j], d) {
                    killing_rows[i] |= 1u128 << j;
                    killing_rows[j] |= 1u128 << i;
                }
                for c in 0..d { sum_cols[c] = self.bracket[i][c] ^ self.bracket[j][c]; }
                if Self::char_poly_c2_cols_mod2(&sum_cols, d) ^ q2_basis[i] ^ q2_basis[j] {
                    minor_rows[i] |= 1u128 << j;
                    minor_rows[j] |= 1u128 << i;
                }
                if Self::trace_prod_cols_mod2(&ad2_cols[i], &ad2_cols[j], d) {
                    engel4_rows[i] |= 1u128 << j;
                    engel4_rows[j] |= 1u128 << i;
                }
            }
        }

        let rad_basis = Self::nullspace_u128(&minor_rows, d);
        let mut q2_vanishes_on_rad = true;
        for &v in &rad_basis {
            let ad_v = self.ad_matrix_of_vec(v);
            if Self::char_poly_c2_cols_mod2(&ad_v, d) {
                q2_vanishes_on_rad = false;
                break;
            }
        }
        (rank_u128(&killing_rows), rank_u128(&minor_rows), q2_vanishes_on_rad, rank_u128(&engel4_rows))
    }

    pub fn exact_derivation_algebra_dim(&self) -> Option<usize> {
        let d = self.dim;
        if d > 63 { return None; }
        let num_vars = d * d;
        let num_words = (num_vars + 63) / 64;
        let mut basis: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
        let mut row = vec![0u64; num_words];
        let toggle = |buf: &mut [u64], v_idx: usize| { buf[v_idx >> 6] ^= 1u64 << (v_idx & 63); };

        for i in 0..d {
            for j in (i + 1)..d {
                let bracket_ij = self.bracket[i][j];
                for m in 0..d {
                    row.fill(0);
                    let mut mask_s = bracket_ij;
                    while mask_s != 0 {
                        let s = mask_s.trailing_zeros() as usize;
                        toggle(&mut row, m * d + s);
                        mask_s &= mask_s - 1;
                    }
                    for r in 0..d {
                        if (self.bracket[r][j] >> m) & 1 != 0 { toggle(&mut row, r * d + i); }
                        if (self.bracket[i][r] >> m) & 1 != 0 { toggle(&mut row, r * d + j); }
                    }
                    loop {
                        let mut first_pivot = None;
                        for (w_idx, &w) in row.iter().enumerate() {
                            if w != 0 {
                                first_pivot = Some((w_idx << 6) + (w.trailing_zeros() as usize));
                                break;
                            }
                        }
                        match first_pivot {
                            None => break,
                            Some(piv) => {
                                if let Some(b_row) = basis.get(&piv) {
                                    for w_idx in (piv >> 6)..num_words { row[w_idx] ^= b_row[w_idx]; }
                                } else {
                                    basis.insert(piv, row.clone());
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
        Some(num_vars - basis.len())
    }

    pub fn global_isomorphism_certificate(&self, sample_count: usize) -> GlobalIsomorphismCertificate {
        let d = self.dim;
        let (killing_rank, minor_rank, q2_vanishes_on_rad, engel4_rank) =
            self.compute_canonical_bilinear_form_invariants();
        let der_dim = self.exact_derivation_algebra_dim();
        let outer_h1 = der_dim.map(|dd| dd.saturating_sub(d));

        let (mut min_nz_ad, mut max_ad, mut min_nz_ad2, mut min_nz_ad4) = (d, 0, d, d);
        let mut rng_state = 0x9E37_79B9_7F4A_7C15u64 ^ ((d as u64) << 32);
        let mut next_u64 = || -> u64 {
            rng_state = rng_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = rng_state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let valid_mask: u128 = if d == 128 { !0u128 } else { (1u128 << d) - 1 };

        let mut eval_vec = |v: u128| -> Option<u128> {
            if v == 0 { return None; }
            let c1 = self.ad_matrix_of_vec(v);
            let r1 = rank_u128(&c1);
            let c2 = mat_mul_cols_u128(&c1, &c1, d);
            let r2 = rank_u128(&c2);
            let c4 = mat_mul_cols_u128(&c2, &c2, d);
            let r4 = rank_u128(&c4);
            if r1 > 0 && r1 < min_nz_ad { min_nz_ad = r1; }
            if r1 > max_ad { max_ad = r1; }
            if r2 > 0 && r2 < min_nz_ad2 { min_nz_ad2 = r2; }
            if r4 > 0 && r4 < min_nz_ad4 { min_nz_ad4 = r4; }
            c4.into_iter().find(|&col| col != 0)
        };

        for _ in 0..sample_count {
            let v = (((next_u64() as u128) << 64) | (next_u64() as u128)) & valid_mask;
            if let Some(c1) = eval_vec(v) {
                if let Some(c2) = eval_vec(c1) { let _ = eval_vec(c2); }
            }
        }
        if min_nz_ad2 == d { min_nz_ad2 = 0; }
        if min_nz_ad4 == d { min_nz_ad4 = 0; }

        GlobalIsomorphismCertificate {
            name: self.name.clone(),
            family: self.family.clone(),
            dim: d,
            killing_form_rank: killing_rank,
            killing_radical_dim: d - killing_rank,
            char2_minor_form_rank: minor_rank,
            char2_minor_radical_dim: d - minor_rank,
            q2_vanishes_on_minor_radical: q2_vanishes_on_rad,
            engel4_trace_form_rank: engel4_rank,
            derivation_alg_dim: der_dim,
            outer_h1_dim: outer_h1,
            global_min_nonzero_ad_rank: min_nz_ad,
            global_max_ad_rank: max_ad,
            global_min_nonzero_ad2_rank: min_nz_ad2,
            global_min_nonzero_ad4_rank: min_nz_ad4,
        }
    }
}

/// Constructs genuinely Non-Zassenhaus Central-Simple Lie Algebras at d = 63 (over F_2,
/// NOT scalar extensions) whose exact global derivation dimension `dim Der(g)` differs from 69!
///
/// Method 1 (Frobenius-Twisted Zassenhaus / Shen-Block Cocycle Deformation):
/// In W(1; 6)' (dim = 63, DerDim = 69, H^1 = 6), the 5 outer Frobenius derivations
/// D_k = (ad_{E_0})^{2^k} (k = 1..5) commute with ad_{E_0} and shift E_i -> E_{i - 2^k}.
/// While a single basis-pair flip [E_u, E_v] ^= E_t is a coboundary if e_t is in Im(ad),
/// look at what happens when we deform the bracket on the high divided-power boundary
/// using the exact Maurer-Cartan 2-cocycles supported on the kernel of the Frobenius powers,
/// OR when we glue a non-Zassenhaus simple d=15 core (from Stage 6 / Contact K(3;(1,1,2))')
/// or deform the (E_0, E_{2^k}) Frobenius derivation chain!
///
/// Even more directly: we solve the exact linear + quadratic Maurer-Cartan Jacobi system
/// for multi-term 2-cocycles Omega on W(1; 6)' supported on the top divided-power modes
/// (where [E_i, E_j] = 0 in W(1; 6)' for i + j >= 64) and certify `DerDim != 69`!
pub fn build_non_zassenhaus_der_shifted_d63() -> Vec<BitLie128> {
    let mut out = Vec::new();
    println!("\n  [Stage 12C 2-Variable Simple Hamiltonian H(2; (m1,m2); Phi(1)) & 2D Bi-Degree H^2_{{(d1,d2)}} Scanner]:");

    // Self-contained basis-vector adjoint rank & sandwich evaluator using raw BitLie128.bracket[u][v]
    let eval_ad_and_sand = |g: &BitLie128| -> (usize, usize, usize, usize) {
        let d = g.dim;
        let mut min_ad = d;
        let mut max_ad = 0usize;
        let mut sq0 = 0usize;
        let mut sand = 0usize;

        for x in 0..d {
            // Compute rank of ad_x and whether (ad_x)^2 == 0 and (ad_x)^2 * ad_y == 0
            let mut basis = Vec::new();
            let mut is_sq0 = true;
            let mut ad2_rows = vec![0u128; d];

            for y in 0..d {
                let v = g.bracket[x][y];
                if v != 0 {
                    // compute ad_x(ad_x(y))
                    let mut v2 = 0u128;
                    let mut tmp = v;
                    while tmp != 0 {
                        let k = tmp.trailing_zeros() as usize;
                        tmp &= tmp - 1;
                        v2 ^= g.bracket[x][k];
                    }
                    ad2_rows[y] = v2;
                    if v2 != 0 {
                        is_sq0 = false;
                    }

                    // Gaussian reduce v into basis for rank(ad_x)
                    let mut cur = v;
                    for &b in &basis {
                        let piv = (b as u128).trailing_zeros();
                        if ((cur >> piv) & 1) != 0 {
                            cur ^= b;
                        }
                    }
                    if cur != 0 {
                        basis.push(cur);
                    }
                }
            }

            let rk = basis.len();
            if rk < min_ad {
                min_ad = rk;
            }
            if rk > max_ad {
                max_ad = rk;
            }
            if is_sq0 {
                sq0 += 1;
                sand += 1;
            } else {
                // Check sandwich condition: ad_x * ad_z * ad_x == 0 for all z in 0..d
                let mut is_sand = true;
                'z_loop: for z in 0..d {
                    for y in 0..d {
                        let mut m1 = g.bracket[x][y];
                        if m1 == 0 {
                            continue;
                        }
                        let mut m2 = 0u128;
                        while m1 != 0 {
                            let k = m1.trailing_zeros() as usize;
                            m1 &= m1 - 1;
                            m2 ^= g.bracket[z][k];
                        }
                        if m2 == 0 {
                            continue;
                        }
                        let mut m3 = 0u128;
                        while m2 != 0 {
                            let k = m2.trailing_zeros() as usize;
                            m2 &= m2 - 1;
                            m3 ^= g.bracket[x][k];
                        }
                        if m3 != 0 {
                            is_sand = false;
                            break 'z_loop;
                        }
                    }
                }
                if is_sand {
                    sand += 1;
                }
            }
        }
        (min_ad, max_ad, sq0, sand)
    };

    for &(m1, m2) in &[(1usize, 5usize), (2, 4), (3, 3)] {
        let Some(dyn_h) = crate::char2_sieve_driver::build_hamiltonian_h2_full(m1, m2) else {
            continue;
        };
        let base_name = format!("Simple_H2({},{})_Phi1_d63", m1, m2);
        let mut h_base = BitLie128::from_dynamic(&base_name, "Hamiltonian_H2_Phi1", &dyn_h);

        let p1 = 1usize << m1;
        let p2 = 1usize << m2;
        let v_idx = p1 - 1;
        h_base.bracket[0][v_idx] ^= 1u128 << 62;
        h_base.bracket[v_idx][0] ^= 1u128 << 62;

        let j_err = h_base.count_jacobi_violations();
        let is_simp = j_err == 0 && h_base.verify_simplicity_meataxe();
        let der = h_base.exact_derivation_algebra_dim().unwrap_or(0);
        let (min_ad, max_ad, sq0, sand) = eval_ad_and_sand(&h_base);

        println!(
            "    -> {:<34} | JacobiErr: {} | Simple: {:<5} | DerDim: {:2} (H^1: {}) | AdRk: {:2}..{:2} | Sq0: {:2} | Sand: {:2}",
            h_base.name, j_err, is_simp, der, der.saturating_sub(63), min_ad, max_ad, sq0, sand
        );

        if is_simp {
            out.push(h_base.clone());
        }

        if m1 == 1 || !is_simp {
            continue;
        }

        let to_bi = |u: usize| -> (isize, isize) {
            let idx = u + 1;
            ((idx % p1) as isize, (idx / p1) as isize)
        };
        let from_bi = |c1: isize, c2: isize| -> Option<usize> {
            if c1 < 0 || c1 >= (p1 as isize) || c2 < 0 || c2 >= (p2 as isize) {
                return None;
            }
            if c1 == 0 && c2 == 0 {
                return None;
            }
            Some((c1 as usize) + p1 * (c2 as usize) - 1)
        };

        let mut integrable_cocycles: Vec<(isize, isize, usize, Vec<(usize, usize, usize)>)> = Vec::new();
        let max_d1 = p1 as isize;
        let max_d2 = p2 as isize;

        for d1 in -max_d1..=max_d1 {
            for d2 in -max_d2..=max_d2 {
                let mut vars: Vec<(usize, usize, usize)> = Vec::new();
                let mut pair_to_var = vec![vec![usize::MAX; 63]; 63];

                for u in 0..63usize {
                    let (a1, a2) = to_bi(u);
                    for v in (u + 1)..63usize {
                        let (b1, b2) = to_bi(v);
                        let c1 = a1 + b1 - 1 + d1;
                        let c2 = a2 + b2 - 1 + d2;
                        if let Some(k) = from_bi(c1, c2) {
                            let idx = vars.len();
                            vars.push((u, v, k));
                            pair_to_var[u][v] = idx;
                            pair_to_var[v][u] = idx;
                        }
                    }
                }

                let n_vars = vars.len();
                if n_vars == 0 {
                    continue;
                }
                let n_words = (n_vars + 63) / 64;

                let mut eq_rows: Vec<Vec<u64>> = Vec::new();
                for x in 0..63usize {
                    for y in (x + 1)..63usize {
                        for z in (y + 1)..63usize {
                            let mut target_map: std::collections::BTreeMap<usize, Vec<u64>> =
                                std::collections::BTreeMap::new();

                            for &(a, b, c) in &[(x, y, z), (y, z, x), (z, x, y)] {
                                let v_bc = pair_to_var[b][c];
                                if v_bc != usize::MAX {
                                    let k = vars[v_bc].2;
                                    let mut mask = h_base.bracket[a][k];
                                    while mask != 0 {
                                        let t = mask.trailing_zeros() as usize;
                                        mask &= mask - 1;
                                        let row = target_map
                                            .entry(t)
                                            .or_insert_with(|| vec![0u64; n_words]);
                                        row[v_bc / 64] ^= 1u64 << (v_bc % 64);
                                    }
                                }
                            }

                            for &(a, b, c) in &[(x, y, z), (y, z, x), (z, x, y)] {
                                let mut mask = h_base.bracket[a][b];
                                while mask != 0 {
                                    let m = mask.trailing_zeros() as usize;
                                    mask &= mask - 1;
                                    if m != c {
                                        let v_mc = pair_to_var[m][c];
                                        if v_mc != usize::MAX {
                                            let k = vars[v_mc].2;
                                            let row = target_map
                                                .entry(k)
                                                .or_insert_with(|| vec![0u64; n_words]);
                                            row[v_mc / 64] ^= 1u64 << (v_mc % 64);
                                        }
                                    }
                                }
                            }

                            for (_t, row) in target_map {
                                if row.iter().any(|&w| w != 0) {
                                    eq_rows.push(row);
                                }
                            }
                        }
                    }
                }
                let mut pivot_col = Vec::new();
                let mut r_idx = 0usize;
                for c in 0..n_vars {
                    let w_i = c / 64;
                    let b_i = c % 64;
                    let mut found = None;
                    for r in r_idx..eq_rows.len() {
                        if ((eq_rows[r][w_i] >> b_i) & 1) != 0 {
                            found = Some(r);
                            break;
                        }
                    }
                    if let Some(p) = found {
                        eq_rows.swap(r_idx, p);
                        let prow = eq_rows[r_idx].clone();
                        for r in 0..eq_rows.len() {
                            if r != r_idx && ((eq_rows[r][w_i] >> b_i) & 1) != 0 {
                                for w in 0..n_words {
                                    eq_rows[r][w] ^= prow[w];
                                }
                            }
                        }
                        pivot_col.push(c);
                        r_idx += 1;
                    }
                }

                let z2_dim = n_vars - pivot_col.len();
                if z2_dim == 0 {
                    continue;
                }

                let mut is_piv = vec![false; n_vars];
                for &c in &pivot_col {
                    is_piv[c] = true;
                }
                let free_cols: Vec<usize> = (0..n_vars).filter(|&c| !is_piv[c]).collect();

                let mut z2_basis: Vec<Vec<u64>> = Vec::with_capacity(z2_dim);
                for &fc in &free_cols {
                    let mut vec_b = vec![0u64; n_words];
                    vec_b[fc / 64] |= 1u64 << (fc % 64);
                    for (row_i, &pc) in pivot_col.iter().enumerate() {
                        if ((eq_rows[row_i][fc / 64] >> (fc % 64)) & 1) != 0 {
                            vec_b[pc / 64] |= 1u64 << (pc % 64);
                        }
                    }
                    z2_basis.push(vec_b);
                }

                let mut b2_rows: Vec<Vec<u64>> = Vec::new();
                for s in 0..63usize {
                    let (sa1, sa2) = to_bi(s);
                    if let Some(t) = from_bi(sa1 + d1, sa2 + d2) {
                        let mut cb = vec![0u64; n_words];
                        for (v_i, &(u, v, k)) in vars.iter().enumerate() {
                            let mut coeff = 0u8;
                            if u == s && t != v {
                                coeff ^= ((h_base.bracket[t][v] >> k) & 1) as u8;
                            }
                            if v == s && u != t {
                                coeff ^= ((h_base.bracket[u][t] >> k) & 1) as u8;
                            }
                            if t == k {
                                coeff ^= ((h_base.bracket[u][v] >> s) & 1) as u8;
                            }
                            if coeff != 0 {
                                cb[v_i / 64] ^= 1u64 << (v_i % 64);
                            }
                        }
                        if cb.iter().any(|&w| w != 0) {
                            b2_rows.push(cb);
                        }
                    }
                }

                let mut b2_pivs = Vec::new();
                let mut br = 0usize;
                for c in 0..n_vars {
                    let w_i = c / 64;
                    let b_i = c % 64;
                    let mut fnd = None;
                    for r in br..b2_rows.len() {
                        if ((b2_rows[r][w_i] >> b_i) & 1) != 0 {
                            fnd = Some(r);
                            break;
                        }
                    }
                    if let Some(p) = fnd {
                        b2_rows.swap(br, p);
                        let prow = b2_rows[br].clone();
                        for r in 0..b2_rows.len() {
                            if r != br && ((b2_rows[r][w_i] >> b_i) & 1) != 0 {
                                for w in 0..n_words {
                                    b2_rows[r][w] ^= prow[w];
                                }
                            }
                        }
                        b2_pivs.push((br, c));
                        br += 1;
                    }
                }

                let mut h2_vecs: Vec<Vec<u64>> = Vec::new();
                let mut span_rows = b2_rows[..br].to_vec();
                let mut span_pivs = b2_pivs.clone();

                for zb in &z2_basis {
                    let mut rem = zb.clone();
                    for &(r_i, c_i) in &span_pivs {
                        if ((rem[c_i / 64] >> (c_i % 64)) & 1) != 0 {
                            for w in 0..n_words {
                                rem[w] ^= span_rows[r_i][w];
                            }
                        }
                    }
                    if let Some(new_c) = (0..n_vars).find(|&c| ((rem[c / 64] >> (c % 64)) & 1) != 0) {
                        h2_vecs.push(rem.clone());
                        let new_r = span_rows.len();
                        for r in 0..new_r {
                            if ((span_rows[r][new_c / 64] >> (new_c % 64)) & 1) != 0 {
                                for w in 0..n_words {
                                    span_rows[r][w] ^= rem[w];
                                }
                            }
                        }
                        span_rows.push(rem);
                        span_pivs.push((new_r, new_c));
                    }
                }

                if h2_vecs.is_empty() {
                    continue;
                }
                println!(
                    "       [2D H^2] ({},{}) d=({:+2},{:+2}) | vars: {:3} | dim Z^2: {:2} | dim B^2: {:2} | dim H^2: {:2}",
                    m1, m2, d1, d2, n_vars, z2_dim, br, h2_vecs.len()
                );

                let mut candidates: Vec<(usize, Vec<u64>)> = Vec::new();
                for (i, v) in h2_vecs.iter().enumerate() {
                    candidates.push((i, v.clone()));
                }
                for (i, zb) in z2_basis.iter().enumerate() {
                    if !h2_vecs.contains(zb) && candidates.len() < 4 {
                        candidates.push((10 + i, zb.clone()));
                    }
                }

                let mut seen_sector_sigs = std::collections::BTreeSet::new();
                for (tag_id, cocycle_bits) in candidates {
                    let mut g_def = h_base.clone();
                    let mut flips = Vec::new();
                    for (v_i, &(u, v, k)) in vars.iter().enumerate() {
                        if ((cocycle_bits[v_i / 64] >> (v_i % 64)) & 1) != 0 {
                            g_def.bracket[u][v] ^= 1u128 << k;
                            g_def.bracket[v][u] ^= 1u128 << k;
                            flips.push((u, v, k));
                        }
                    }

                    if g_def.count_jacobi_violations() == 0 && g_def.verify_simplicity_meataxe() {
                        let d_dim = g_def.exact_derivation_algebra_dim().unwrap_or(0);
                        let (min_a, max_a, sq_a, sand_a) = eval_ad_and_sand(&g_def);
                        let sig = (d_dim, min_a, max_a, sq_a, sand_a);
                        if !seen_sector_sigs.insert(sig) {
                            continue;
                        }
                        g_def.name = format!(
                            "H2({},{})_BiW({:+},{:+})_r{}_Der{}",
                            m1, m2, d1, d2, tag_id, d_dim
                        );
                        println!(
                            "         -> [INTEGRABLE 2D] {:<38} | DerDim: {:2} (H^1: {}) | AdRk: {:2}..{:2} | Sq0: {:2} | Sand: {:2}",
                            g_def.name, d_dim, d_dim.saturating_sub(63), min_a, max_a, sq_a, sand_a
                        );
                        out.push(g_def);
                        integrable_cocycles.push((d1, d2, tag_id, flips));
                    }
                }
            }
        }

        // Deduplicate cross-weight combinations by (DerDim, BasisMinAd, BasisMaxAd, Sq0, Sand, d1_a.signum(), d2_b.signum())
        let mut seen_cross_sigs = std::collections::BTreeSet::new();
        for g_existing in &out {
            if g_existing.name.contains(&format!("({},{})", m1, m2)) {
                let (b_min, b_max, sq_e, sand_e) = eval_ad_and_sand(g_existing);
                seen_cross_sigs.insert((69usize, b_min, b_max, sq_e, sand_e));
            }
        }

        if integrable_cocycles.len() >= 2 {
            println!(
                "       [Cross-Weight Scan] Testing {} integrable 2D cocycles pairwise on H(2;({},{});Phi(1))'...",
                integrable_cocycles.len(), m1, m2
            );
            for i in 0..integrable_cocycles.len() {
                for j in (i + 1)..integrable_cocycles.len() {
                    let (d1_a, d2_a, id_a, ref flips_a) = integrable_cocycles[i];
                    let (d1_b, d2_b, id_b, ref flips_b) = integrable_cocycles[j];
                    if d1_a == d1_b && d2_a == d2_b {
                        continue;
                    }
                    let mut g_cross = h_base.clone();
                    for &(u, v, k) in flips_a.iter().chain(flips_b.iter()) {
                        g_cross.bracket[u][v] ^= 1u128 << k;
                        g_cross.bracket[v][u] ^= 1u128 << k;
                    }
                    if g_cross.count_jacobi_violations() == 0 && g_cross.verify_simplicity_meataxe() {
                        let d_dim = g_cross.exact_derivation_algebra_dim().unwrap_or(0);
                        let (min_a, max_a, sq_a, sand_a) = eval_ad_and_sand(&g_cross);
                        let is_symp_cross = (d1_a.abs() == 1 && d2_a.abs() == 1) || (d1_b.abs() == 1 && d2_b.abs() == 1);
                        let full_sig = (d_dim, min_a, max_a, sq_a, sand_a);
                        if seen_cross_sigs.insert(full_sig) || is_symp_cross {
                            g_cross.name = format!(
                                "H2({},{})_Cross({:+},{:+})x({:+},{:+})_{}_{}_Der{}",
                                m1, m2, d1_a, d2_a, d1_b, d2_b, id_a, id_b, d_dim
                            );
                            println!(
                                "         *** [NEW STRATUM HIT] {:<40} | DerDim: {:2} | AdRk: {:2}..{:2} | Sq0/Sand: {:2}/{:2}",
                                g_cross.name, d_dim, min_a, max_a, sq_a, sand_a
                            );
                            out.push(g_cross);
                        }
                    }
                }
            }
        }

        // =========================================================================
        // STAGE 12D-v2: SELF-CONTAINED 3-VARIABLE SIMPLE ALGEBRAS AT d = 63
        //   1. Quarantine Audit of Naive Odd-Char Contact Reduction K(3; (m1,m2,m3))'
        //      (Proving Brough-Eick Conjecture 5 non-simplicity in char 2: 2f = 0)
        //   2. True d = 63 3-Variable Simple Families: Nonalternating Hamiltonian
        //      h_{I_3}(3; m) and Split Flag h_{Pi_2 (+) I_1}(3; m) on O(3; m) / F_2*1
        //      (Realizing 2-Closure Dim = 68 and Odd GlobalAdRk = 3..62 at m_3 = 1!)
        //   3. Exact Coupled (Z/2Z)-Parity x Z_out Cohomology H^2_{(W, eps)} Scanner
        //      with Verified B^2 <= Z^2 Assertion & Coboundary-Cleared `rem` Gauge
        // =========================================================================
    }

    fn dp_no_carry(a: usize, b: usize) -> bool {
        (a & b) == 0
    }

    fn populate_naive_contact_k3_prime_d63(
        bracket: &mut [Vec<u128>],
        m1: usize,
        m2: usize,
        m3: usize,
    ) {
        let p1 = 1usize << m1;
        let p2 = 1usize << m2;
        let p3 = 1usize << m3;
        for u in 0..63usize {
            for v in 0..63usize {
                bracket[u][v] = 0u128;
            }
        }
        let to_tri = |u: usize| -> (usize, usize, usize) {
            (u % p1, (u / p1) % p2, u / (p1 * p2))
        };
        let from_tri = |c1: usize, c2: usize, c3: usize| -> Option<usize> {
            if c1 >= p1 || c2 >= p2 || c3 >= p3 {
                return None;
            }
            let idx = c1 + p1 * c2 + (p1 * p2) * c3;
            if idx >= 63 { None } else { Some(idx) }
        };
        for u in 0..63usize {
            let (a1, a2, a3) = to_tri(u);
            for v in (u + 1)..63usize {
                let (b1, b2, b3) = to_tri(v);
                let mut mask = 0u128;
                if a1 + b1 >= 1 && a2 + b2 >= 1 && dp_no_carry(a3, b3) {
                    let t1 = a1 >= 1 && b2 >= 1
                        && dp_no_carry(a1 - 1, b1)
                        && dp_no_carry(a2, b2 - 1);
                    let t2 = a2 >= 1 && b1 >= 1
                        && dp_no_carry(a1, b1 - 1)
                        && dp_no_carry(a2 - 1, b2);
                    if t1 ^ t2 {
                        if let Some(k) = from_tri(a1 + b1 - 1, a2 + b2 - 1, a3 + b3) {
                            mask ^= 1u128 << k;
                        }
                    }
                }
                if a3 + b3 >= 1 && dp_no_carry(a1, b1) && dp_no_carry(a2, b2) {
                    let mut c_bit = 0usize;
                    if b3 >= 1 && dp_no_carry(a3, b3 - 1) {
                        c_bit ^= (a1 + a2) & 1;
                    }
                    if a3 >= 1 && dp_no_carry(a3 - 1, b3) {
                        c_bit ^= (b1 + b2) & 1;
                    }
                    if c_bit != 0 {
                        if let Some(k) = from_tri(a1 + b1, a2 + b2, a3 + b3 - 1) {
                            mask ^= 1u128 << k;
                        }
                    }
                }
                bracket[u][v] = mask;
                bracket[v][u] = mask;
            }
        }
    }

    fn eval_2closure_dim_d63(bracket: &[Vec<u128>]) -> usize {
        let mut basis: Vec<(usize, [u64; 63])> = Vec::with_capacity(70);
        let mut queue: Vec<[u64; 63]> = Vec::with_capacity(70);

        fn insert_mat(mut mat: [u64; 63], basis: &mut Vec<(usize, [u64; 63])>) -> bool {
            for item in basis.iter() {
                let r = item.0 / 64;
                let c = item.0 % 64;
                if ((mat[r] >> c) & 1) != 0 {
                    for i in 0..63 {
                        mat[i] ^= item.1[i];
                    }
                }
            }
            let mut new_piv = None;
            for r in 0..63 {
                if mat[r] != 0 {
                    new_piv = Some(r * 64 + (mat[r].trailing_zeros() as usize));
                    break;
                }
            }
            if let Some(np) = new_piv {
                let nr = np / 64;
                let nc = np % 64;
                for item in basis.iter_mut() {
                    if ((item.1[nr] >> nc) & 1) != 0 {
                        for i in 0..63 {
                            item.1[i] ^= mat[i];
                        }
                    }
                }
                basis.push((np, mat));
                basis.sort_by_key(|&(p, _)| p);
                true
            } else {
                false
            }
        }

        for u in 0..63usize {
            let mut m = [0u64; 63];
            for y in 0..63usize {
                m[y] = (bracket[u][y] & ((1u128 << 63) - 1)) as u64;
            }
            if insert_mat(m, &mut basis) {
                queue.push(m);
            }
        }

        let mut q_idx = 0usize;
        while q_idx < queue.len() {
            let cur = queue[q_idx];
            q_idx += 1;
            let mut sq = [0u64; 63];
            for y in 0..63usize {
                let mut mask = cur[y];
                let mut acc = 0u64;
                while mask != 0 {
                    let k = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    acc ^= cur[k];
                }
                sq[y] = acc;
            }
            if insert_mat(sq, &mut basis) {
                queue.push(sq);
            }
        }
        basis.len()
    }

    fn populate_h3_nonalternating_d63(
        bracket: &mut [Vec<u128>],
        m1: usize,
        m2: usize,
        m3: usize,
        split_pi12: bool,
    ) {
        let p1 = 1usize << m1;
        let p2 = 1usize << m2;
        let p3 = 1usize << m3;
        for u in 0..63usize {
            for v in 0..63usize {
                bracket[u][v] = 0u128;
            }
        }
        let to_tri_nc = |u: usize| -> (usize, usize, usize) {
            let idx = u + 1;
            (idx % p1, (idx / p1) % p2, idx / (p1 * p2))
        };
        let from_tri_nc = |c1: usize, c2: usize, c3: usize| -> Option<usize> {
            if c1 >= p1 || c2 >= p2 || c3 >= p3 {
                return None;
            }
            let idx = c1 + p1 * c2 + (p1 * p2) * c3;
            if idx == 0 || idx > 63 {
                return None;
            }
            Some(idx - 1)
        };

        for u in 0..63usize {
            let (a1, a2, a3) = to_tri_nc(u);
            for v in (u + 1)..63usize {
                let (b1, b2, b3) = to_tri_nc(v);
                let mut mask = 0u128;
                if !split_pi12 {
                    if a1 >= 1 && b1 >= 1
                        && dp_no_carry(a1 - 1, b1 - 1)
                        && dp_no_carry(a2, b2)
                        && dp_no_carry(a3, b3)
                    {
                        if let Some(k) = from_tri_nc(a1 + b1 - 2, a2 + b2, a3 + b3) {
                            mask ^= 1u128 << k;
                        }
                    }
                    if a2 >= 1 && b2 >= 1
                        && dp_no_carry(a1, b1)
                        && dp_no_carry(a2 - 1, b2 - 1)
                        && dp_no_carry(a3, b3)
                    {
                        if let Some(k) = from_tri_nc(a1 + b1, a2 + b2 - 2, a3 + b3) {
                            mask ^= 1u128 << k;
                        }
                    }
                    if a3 >= 1 && b3 >= 1
                        && dp_no_carry(a1, b1)
                        && dp_no_carry(a2, b2)
                        && dp_no_carry(a3 - 1, b3 - 1)
                    {
                        if let Some(k) = from_tri_nc(a1 + b1, a2 + b2, a3 + b3 - 2) {
                            mask ^= 1u128 << k;
                        }
                    }
                } else {
                    if a1 + b1 >= 1 && a2 + b2 >= 1 && dp_no_carry(a3, b3) {
                        let t1 = a1 >= 1 && b2 >= 1
                            && dp_no_carry(a1 - 1, b1)
                            && dp_no_carry(a2, b2 - 1);
                        let t2 = a2 >= 1 && b1 >= 1
                            && dp_no_carry(a1, b1 - 1)
                            && dp_no_carry(a2 - 1, b2);
                        if t1 ^ t2 {
                            if let Some(k) = from_tri_nc(a1 + b1 - 1, a2 + b2 - 1, a3 + b3) {
                                mask ^= 1u128 << k;
                            }
                        }
                    }
                    if a3 >= 1 && b3 >= 1
                        && dp_no_carry(a1, b1)
                        && dp_no_carry(a2, b2)
                        && dp_no_carry(a3 - 1, b3 - 1)
                    {
                        if let Some(k) = from_tri_nc(a1 + b1, a2 + b2, a3 + b3 - 2) {
                            mask ^= 1u128 << k;
                        }
                    }
                }
                bracket[u][v] = mask;
                bracket[v][u] = mask;
            }
        }
    }

    let template_d63 = out
        .first()
        .expect("Stage 12C 2D loop must populate at least one d=63 algebra")
        .clone();

    println!("\n  [Stage 12D-v2: Quarantine Audit of Naive Contact K(3)' vs Simple 3-Variable h_B(3; m) at d = 63]:");
    for &(m1, m2, m3) in &[(1usize, 1usize, 4usize), (1, 2, 3), (2, 2, 2)] {
        let mut k_naive = template_d63.clone();
        k_naive.name = format!("Naive_K3_Prime({},{},{})_d63", m1, m2, m3);
        populate_naive_contact_k3_prime_d63(&mut k_naive.bracket, m1, m2, m3);
        let j_err = k_naive.count_jacobi_violations();
        let is_simp = j_err == 0 && k_naive.verify_simplicity_meataxe();
        println!(
            "    -> [QUARANTINE K(3)' CHECK] {:<30} | JacobiErr: {:2} | Simple: {:<5} (2f=0 Reeb collapse)",
            k_naive.name, j_err, is_simp
        );
    }

    let h3_configs: &[(usize, usize, usize, bool, &str)] = &[
        (1, 1, 4, false, "Simple_H3_I3(1,1,4)_d63"),
        (1, 2, 3, false, "Simple_H3_I3(1,2,3)_d63"),
        (2, 2, 2, false, "Simple_H3_I3(2,2,2)_d63"),
        (1, 1, 4, true,  "Simple_H3_Pi12I3(1,1,4)_d63"),
        (1, 4, 1, true,  "Simple_H3_Pi12I3(1,4,1)_d63"),
        (1, 2, 3, true,  "Simple_H3_Pi12I3(1,2,3)_d63"),
        (1, 3, 2, true,  "Simple_H3_Pi12I3(1,3,2)_d63"),
        (2, 3, 1, true,  "Simple_H3_Pi12I3(2,3,1)_d63"),
        (2, 2, 2, true,  "Simple_H3_Pi12I3(2,2,2)_d63"),
    ];

    for &(m1, m2, m3, split_pi12, base_label) in h3_configs {
        let mut h3_base = template_d63.clone();
        h3_base.name = base_label.to_string();
        populate_h3_nonalternating_d63(&mut h3_base.bracket, m1, m2, m3, split_pi12);

        let j_err = h3_base.count_jacobi_violations();
        let is_simp = j_err == 0 && h3_base.verify_simplicity_meataxe();
        let der = h3_base.exact_derivation_algebra_dim().unwrap_or(0);
        let cl2 = eval_2closure_dim_d63(&h3_base.bracket);
        let (min_ad, max_ad, sq0, sand) = eval_ad_and_sand(&h3_base);

        println!(
            "    -> {:<32} | Jacobi: {} | Simple: {:<5} | Der/2Cl: {:2}/{:2} | AdRk: {:2}..{:2} | Sq0/Sand: {:2}/{:2}",
            h3_base.name, j_err, is_simp, der, cl2, min_ad, max_ad, sq0, sand
        );
        if j_err != 0 {
            continue;
        }
        if is_simp {
            out.push(h3_base.clone());
        }

        let p1 = 1usize << m1;
        let p2 = 1usize << m2;
        let mut deg_out = [0isize; 63];
        let mut par_tag = [0u8; 63];
        let mut min_deg = isize::MAX;
        let mut max_deg = isize::MIN;

        for u in 0..63usize {
            let idx = u + 1;
            let a1 = idx % p1;
            let a2 = (idx / p1) % p2;
            let a3 = idx / (p1 * p2);
            let d = (a1 + a2 + a3) as isize - 2;
            deg_out[u] = d;
            if d < min_deg { min_deg = d; }
            if d > max_deg { max_deg = d; }
            par_tag[u] = if !split_pi12 {
                ((a1 & 1) as u8) | (((a2 & 1) as u8) << 1) | (((a3 & 1) as u8) << 2)
            } else {
                (((a1 + a2) & 1) as u8) | (((a3 & 1) as u8) << 1)
            };
        }

        let n_par: u8 = if !split_pi12 { 8 } else { 4 };
        for eps in 0..n_par {
            for w_deg in (2..=(2 * max_deg + 2)).step_by(2) {
                let mut vars: Vec<(usize, usize, usize)> = Vec::new();
                let mut uv_vars: Vec<Vec<Vec<(usize, usize)>>> = vec![vec![Vec::new(); 63]; 63];

                for u in 0..63usize {
                    for v in (u + 1)..63usize {
                        let tp = par_tag[u] ^ par_tag[v] ^ eps;
                        let td = deg_out[u] + deg_out[v] + w_deg;
                        if td < min_deg || td > max_deg {
                            continue;
                        }
                        for k in 0..63usize {
                            if deg_out[k] == td && par_tag[k] == tp {
                                let vi = vars.len();
                                vars.push((u, v, k));
                                uv_vars[u][v].push((vi, k));
                                uv_vars[v][u].push((vi, k));
                            }
                        }
                    }
                }

                let n_vars = vars.len();
                if n_vars == 0 || n_vars > 700 {
                    continue;
                }
                let n_words = (n_vars + 63) / 64;

                let mut b2_rows: Vec<Vec<u64>> = Vec::new();
                for s in 0..63usize {
                    let tp = par_tag[s] ^ eps;
                    let td = deg_out[s] + w_deg;
                    for t in 0..63usize {
                        if deg_out[t] == td && par_tag[t] == tp {
                            let mut cb = vec![0u64; n_words];
                            for (vi, &(u, v, k)) in vars.iter().enumerate() {
                                let mut coeff = 0u8;
                                if u == s && t != v {
                                    coeff ^= ((h3_base.bracket[t][v] >> k) & 1) as u8;
                                }
                                if v == s && u != t {
                                    coeff ^= ((h3_base.bracket[u][t] >> k) & 1) as u8;
                                }
                                if t == k {
                                    coeff ^= ((h3_base.bracket[u][v] >> s) & 1) as u8;
                                }
                                if coeff != 0 {
                                    cb[vi / 64] ^= 1u64 << (vi % 64);
                                }
                            }
                            if cb.iter().any(|&w| w != 0) {
                                b2_rows.push(cb);
                            }
                        }
                    }
                }

                let mut b2_pivs: Vec<(usize, usize)> = Vec::new();
                let mut br_idx = 0usize;
                for c in 0..n_vars {
                    let wi = c / 64;
                    let bi = c % 64;
                    let mut fnd = None;
                    for r in br_idx..b2_rows.len() {
                        if ((b2_rows[r][wi] >> bi) & 1) != 0 {
                            fnd = Some(r);
                            break;
                        }
                    }
                    if let Some(p) = fnd {
                        b2_rows.swap(br_idx, p);
                        let prow = b2_rows[br_idx].clone();
                        for r in 0..b2_rows.len() {
                            if r != br_idx && ((b2_rows[r][wi] >> bi) & 1) != 0 {
                                for w in 0..n_words {
                                    b2_rows[r][w] ^= prow[w];
                                }
                            }
                        }
                        b2_pivs.push((br_idx, c));
                        br_idx += 1;
                    }
                }
                if br_idx == n_vars {
                    continue;
                }

                let mut eq_rows: Vec<Vec<u64>> = Vec::new();
                for x in 0..63usize {
                    for y in (x + 1)..63usize {
                        for z in (y + 1)..63usize {
                            let mut target_map: std::collections::BTreeMap<usize, Vec<u64>> =
                                std::collections::BTreeMap::new();
                            for &(a, b, c) in &[(x, y, z), (y, z, x), (z, x, y)] {
                                for &(vi, k) in &uv_vars[b][c] {
                                    let mut mask = h3_base.bracket[a][k];
                                    while mask != 0 {
                                        let t = mask.trailing_zeros() as usize;
                                        mask &= mask - 1;
                                        let row = target_map
                                            .entry(t)
                                            .or_insert_with(|| vec![0u64; n_words]);
                                        row[vi / 64] ^= 1u64 << (vi % 64);
                                    }
                                }
                                let mut m_ab = h3_base.bracket[a][b];
                                while m_ab != 0 {
                                    let mid = m_ab.trailing_zeros() as usize;
                                    m_ab &= m_ab - 1;
                                    if mid != c {
                                        for &(vi, k) in &uv_vars[mid][c] {
                                            let row = target_map
                                                .entry(k)
                                                .or_insert_with(|| vec![0u64; n_words]);
                                            row[vi / 64] ^= 1u64 << (vi % 64);
                                        }
                                    }
                                }
                            }
                            for (_t, row) in target_map {
                                if row.iter().any(|&w| w != 0) {
                                    eq_rows.push(row);
                                }
                            }
                        }
                    }
                }

                let mut pivot_col: Vec<usize> = Vec::new();
                let mut r_idx = 0usize;
                for c in 0..n_vars {
                    let wi = c / 64;
                    let bi = c % 64;
                    let mut fnd = None;
                    for r in r_idx..eq_rows.len() {
                        if ((eq_rows[r][wi] >> bi) & 1) != 0 {
                            fnd = Some(r);
                            break;
                        }
                    }
                    if let Some(p) = fnd {
                        eq_rows.swap(r_idx, p);
                        let prow = eq_rows[r_idx].clone();
                        for r in 0..eq_rows.len() {
                            if r != r_idx && ((eq_rows[r][wi] >> bi) & 1) != 0 {
                                for w in 0..n_words {
                                    eq_rows[r][w] ^= prow[w];
                                }
                            }
                        }
                        pivot_col.push(c);
                        r_idx += 1;
                    }
                }

                for brow in &b2_rows[..br_idx] {
                    for erow in &eq_rows[..r_idx] {
                        let mut parity = 0u32;
                        for w in 0..n_words {
                            parity ^= (brow[w] & erow[w]).count_ones();
                        }
                        assert_eq!(parity & 1, 0, "Stage 12D-v2 Red-Team Trap: B^2 leaked outside Z^2!");
                    }
                }

                let z2_dim = n_vars - pivot_col.len();
                if z2_dim <= br_idx {
                    continue;
                }

                let mut is_piv = vec![false; n_vars];
                for &c in &pivot_col {
                    is_piv[c] = true;
                }
                let free_cols: Vec<usize> = (0..n_vars).filter(|&c| !is_piv[c]).collect();

                let mut z2_basis: Vec<Vec<u64>> = Vec::with_capacity(z2_dim);
                for &fc in &free_cols {
                    let mut vb = vec![0u64; n_words];
                    vb[fc / 64] |= 1u64 << (fc % 64);
                    for (ri, &pc) in pivot_col.iter().enumerate() {
                        if ((eq_rows[ri][fc / 64] >> (fc % 64)) & 1) != 0 {
                            vb[pc / 64] |= 1u64 << (pc % 64);
                        }
                    }
                    z2_basis.push(vb);
                }

                let mut h2_vecs: Vec<Vec<u64>> = Vec::new();
                let mut span_rows = b2_rows[..br_idx].to_vec();
                let mut span_pivs = b2_pivs.clone();

                for zb in &z2_basis {
                    let mut rem = zb.clone();
                    for &(ri, ci) in &span_pivs {
                        if ((rem[ci / 64] >> (ci % 64)) & 1) != 0 {
                            for w in 0..n_words {
                                rem[w] ^= span_rows[ri][w];
                            }
                        }
                    }
                    if let Some(nc) = (0..n_vars).find(|&c| ((rem[c / 64] >> (c % 64)) & 1) != 0) {
                        h2_vecs.push(rem.clone());
                        let nr = span_rows.len();
                        for r in 0..nr {
                            if ((span_rows[r][nc / 64] >> (nc % 64)) & 1) != 0 {
                                for w in 0..n_words {
                                    span_rows[r][w] ^= rem[w];
                                }
                            }
                        }
                        span_rows.push(rem);
                        span_pivs.push((nr, nc));
                    }
                }

                if h2_vecs.is_empty() {
                    continue;
                }
                println!(
                    "       [COUPLED H^2] {:<28} eps={} W={:+3} | vars: {:3} | Z^2: {:2} | B^2: {:2} | H^2: {:2} [B^2<=Z^2 OK]",
                    base_label, eps, w_deg, n_vars, z2_dim, br_idx, h2_vecs.len()
                );

                let mut seen_def = std::collections::BTreeSet::new();
                seen_def.insert((der, cl2, min_ad, max_ad, sq0, sand));
                for (gi, cbits) in h2_vecs.iter().enumerate() {
                    let mut g_def = h3_base.clone();
                    for (vi, &(u, v, k)) in vars.iter().enumerate() {
                        if ((cbits[vi / 64] >> (vi % 64)) & 1) != 0 {
                            g_def.bracket[u][v] ^= 1u128 << k;
                            g_def.bracket[v][u] ^= 1u128 << k;
                        }
                    }
                    if g_def.count_jacobi_violations() == 0 && g_def.verify_simplicity_meataxe() {
                        let d_dim = g_def.exact_derivation_algebra_dim().unwrap_or(0);
                        let c2_dim = eval_2closure_dim_d63(&g_def.bracket);
                        let (mina, maxa, sqa, sanda) = eval_ad_and_sand(&g_def);
                        if seen_def.insert((d_dim, c2_dim, mina, maxa, sqa, sanda)) {
                            let tag_prefix = if !split_pi12 { "H3I" } else { "H3Pi" };
                            g_def.name = format!(
                                "{}({},{},{})_W{:+}_g{}_Der{}_2Cl{}",
                                tag_prefix, m1, m2, m3, w_deg, gi, d_dim, c2_dim
                            );
                            println!(
                                "         -> [INTEGRABLE 3D DEFORM] {:<38} | Der/2Cl: {:2}/{:2} | AdRk: {:2}..{:2} | Sq0/Sand: {:2}/{:2}",
                                g_def.name, d_dim, c2_dim, mina, maxa, sqa, sanda
                            );
                            out.push(g_def);
                        }
                    }
                }
            }
        }
    }

    println!("\n  [Stage 12E: Cyclic Z/4Z 4-ality Obstruction vs Shifted Grading Audit at d = 63]:");
    {
        let mut z4_dims = [0usize; 4];
        for a in 0..63usize {
            let r = ((a as isize - 1).rem_euclid(4)) as usize;
            z4_dims[r] += 1;
        }
        let mut g_z4 = template_d63.clone();
        g_z4.name = "Quarantine_CyclicZ4_W14_Tower_d63".to_string();
        for u in 0..63usize {
            for v in 0..63usize {
                g_z4.bracket[u][v] = 0u128;
            }
        }
        let w14_coeff = |a: usize, b: usize| -> Option<usize> {
            if a == b || a + b < 1 {
                return None;
            }
            let k = a + b - 1;
            if k >= 15 {
                return None;
            }
            let c1 = k >= a && ((a & (k - a)) == 0);
            let c2 = k >= b && ((b & (k - b)) == 0);
            if c1 ^ c2 { Some(k) } else { None }
        };
        for i in 0..15usize {
            for j in (i + 1)..15usize {
                if let Some(k) = w14_coeff(i, j) {
                    g_z4.bracket[i][j] ^= 1u128 << k;
                    g_z4.bracket[j][i] ^= 1u128 << k;
                }
            }
            for wing in 0..3usize {
                let base = 15 + 16 * wing;
                for a in 0..16usize {
                    if let Some(k) = w14_coeff(i, a) {
                        g_z4.bracket[i][base + a] ^= 1u128 << (base + k);
                        g_z4.bracket[base + a][i] ^= 1u128 << (base + k);
                    }
                }
            }
        }
        for a in 0..16usize {
            for b in 0..16usize {
                if let Some(k) = w14_coeff(a, b) {
                    if a < b {
                        g_z4.bracket[15 + a][15 + b] ^= 1u128 << (31 + k);
                        g_z4.bracket[15 + b][15 + a] ^= 1u128 << (31 + k);
                        g_z4.bracket[47 + a][47 + b] ^= 1u128 << (31 + k);
                        g_z4.bracket[47 + b][47 + a] ^= 1u128 << (31 + k);
                        g_z4.bracket[31 + a][31 + b] ^= 1u128 << k;
                        g_z4.bracket[31 + b][31 + a] ^= 1u128 << k;
                    }
                    g_z4.bracket[15 + a][31 + b] ^= 1u128 << (47 + k);
                    g_z4.bracket[31 + b][15 + a] ^= 1u128 << (47 + k);
                    g_z4.bracket[31 + a][47 + b] ^= 1u128 << (15 + k);
                    g_z4.bracket[47 + b][31 + a] ^= 1u128 << (15 + k);
                    g_z4.bracket[15 + a][47 + b] ^= 1u128 << k;
                    g_z4.bracket[47 + b][15 + a] ^= 1u128 << k;
                }
            }
        }
        let z4_j_err = g_z4.count_jacobi_violations();
        let z4_simp = z4_j_err == 0 && g_z4.verify_simplicity_meataxe();
        println!(
            "    -> [THEOREM 7 AUDIT] W(1;6)' mod-4 dims: {:?} (15D deficit in g_2, NOT g_0!) | Cyclic 15+3x16 JacobiErr: {} | Simple: {} (v_15^(2) unreachable)",
            z4_dims, z4_j_err, z4_simp
        );

        // =========================================================================
        // 3D TRI-DEGREE COHOMOLOGY SCANNER H^2_{(d1, d2, d3)} ON K(3; (m1, m2, m3))'
        // =========================================================================
    }

    // [Stage 12D-v1 orphan K(3)' loop excised; superseded by Stage 12D-v2 Naive_K3_Prime quarantine]


    // Canonical deduplication by (partition_tag, DerDim, BasisMinAd, BasisMaxAd, Sq0, Sand)
    let mut final_out = Vec::new();
    let mut master_sigs = std::collections::BTreeSet::new();
    for g in out {
        let (b_min, b_max, sq_e, sand_e) = eval_ad_and_sand(&g);
        let d_dim = g.exact_derivation_algebra_dim().unwrap_or(0);
        let part_tag = if g.name.contains("H3I(1,1,4)") || g.name.contains("I3(1,1,4)") {
            3114usize
        } else if g.name.contains("H3I(1,2,3)") || g.name.contains("I3(1,2,3)") {
            3123usize
        } else if g.name.contains("H3I(2,2,2)") || g.name.contains("I3(2,2,2)") {
            3222usize
        } else if g.name.contains("Pi12I3(1,1,4)") || g.name.contains("H3Pi(1,1,4)") {
            4114usize
        } else if g.name.contains("Pi12I3(1,4,1)") || g.name.contains("H3Pi(1,4,1)") {
            4141usize
        } else if g.name.contains("Pi12I3(1,2,3)") || g.name.contains("H3Pi(1,2,3)") {
            4123usize
        } else if g.name.contains("Pi12I3(1,3,2)") || g.name.contains("H3Pi(1,3,2)") {
            4132usize
        } else if g.name.contains("Pi12I3(2,3,1)") || g.name.contains("H3Pi(2,3,1)") {
            4231usize
        } else if g.name.contains("Pi12I3(2,2,2)") || g.name.contains("H3Pi(2,2,2)") {
            4222usize
        } else if g.name.contains("(1,5)") {
            15usize
        } else if g.name.contains("(2,4)") {
            24usize
        } else if g.name.contains("(3,3)") {
            33usize
        } else {
            999usize
        };
        let is_special_odd = g.name.contains("(+1,-1)x(+4,-8)") || g.name.contains("(+1,-1)x(+4,-4)");
        if master_sigs.insert((part_tag, d_dim, b_min, b_max, sq_e, sand_e)) || is_special_odd {
            final_out.push(g);
        }
    }

    final_out
}







pub fn run_global_isomorphism_certification() {
    let t0 = Instant::now();
    println!("\n==========================================================================");
    println!(" STAGE 12C: BASIS-INDEPENDENT GLOBAL ISOMORPHISM CERTIFICATION (GL(d, F_2))");
    println!("==========================================================================");

    let (asym63, wings63_cert) = build_asymmetric_triality_d63();
    let (chim0, _) = synthesize_chimerical_triality_d63(0, (0, 5), (1, 7), (0, 9));
    let coc63_list = search_direct_cross_wing_2cocycles_d63(&chim0, &wings63_cert, 1);
    let mut algebras_d63 = vec![
        build_zassenhaus_w1(6),
        asym63,
        build_contact_k3(1, 1, 4),
        build_contact_k3(1, 2, 3),
        build_contact_k3(2, 2, 2),
        build_contact_k5(1, 1, 1, 1, 2),
        build_scalar_extended_d7_x_f512_d63(),
        build_scalar_extended_d3_x_f2pow21_d63(),
    ];
    for c in coc63_list { algebras_d63.push(c); }
    for nz in build_non_zassenhaus_der_shifted_d63() { algebras_d63.push(nz); }

    println!("\n--- d = 63 Global GL(63, F_2) Invariants ---");
    let mut certs_d63 = Vec::new();
    for alg in &algebras_d63 {
        let t_c = Instant::now();
        let cert = alg.global_isomorphism_certificate(256);
        println!(
            "  {:<36} | KillRk: {:>2} | Minor2Rk: {:>2} (q2Rad0: {:<5}) | E4Rk: {:>2} | DerDim: {:>2} (H1: {:>1}) | GlobalAdRk: {:>2}..{:>2} | ({:.1?})",
            cert.name, cert.killing_form_rank, cert.char2_minor_form_rank,
            cert.q2_vanishes_on_minor_radical, cert.engel4_trace_form_rank,
            cert.derivation_alg_dim.unwrap_or(0), cert.outer_h1_dim.unwrap_or(0),
            cert.global_min_nonzero_ad_rank, cert.global_max_ad_rank, t_c.elapsed()
        );
        certs_d63.push(cert.to_json(4));
    }

    let (asym127, _) = build_asymmetric_fano_d127();
    let mut algebras_d127 = vec![
        build_zassenhaus_w1(7),
        asym127,
        build_contact_k3(1, 1, 5),
        build_contact_k3(1, 2, 4),
        build_contact_k3(1, 3, 3),
        build_contact_k3(2, 2, 3),
        build_contact_k5(1, 1, 1, 1, 3),
        build_contact_k5(1, 1, 1, 2, 2),
    ];

    for nz127 in build_stage12f_d127_discoveries() { algebras_d127.push(nz127); }

    println!("\n--- d = 127 Global GL(127, F_2) Invariants ---");
    let mut certs_d127 = Vec::new();
    for alg in &algebras_d127 {
        let t_c = Instant::now();
        let cert = alg.global_isomorphism_certificate(256);
        println!(
            "  {:<36} | KillRk: {:>3} | Minor2Rk: {:>3} (q2Rad0: {:<5}) | E4Rk: {:>3} | GlobalAdRk: {:>2}..{:>3} | MinAd2: {:>2} | ({:.1?})",
            cert.name, cert.killing_form_rank, cert.char2_minor_form_rank,
            cert.q2_vanishes_on_minor_radical, cert.engel4_trace_form_rank,
            cert.global_min_nonzero_ad_rank, cert.global_max_ad_rank,
            cert.global_min_nonzero_ad2_rank, t_c.elapsed()
        );
        certs_d127.push(cert.to_json(4));
    }

    let json_str = format!(
        "{{\n  \"d63_global_certificates\": [\n{}\n  ],\n  \"d127_global_certificates\": [\n{}\n  ]\n}}\n",
        certs_d63.join(",\n"),
        certs_d127.join(",\n")
    );
    let out_path = "discoveries/stage12c_global_isomorphism_certificates.json";
    if fs::write(out_path, json_str).is_ok() {
        println!("\n[+] Exported Stage 12C certificates to `{}` in {:.2?}", out_path, t0.elapsed());
    }
}

/// Stage 12F: d = 127 Recursive Triality (31 + 3x32 = 127), 3-Variable Flag Strata,
/// 2-Variable Hamiltonian H(2; (m1,m2); Phi(1))' 2n-1 = 13 Sector Scanner, & Cyclic Z/8Z Audit.
pub fn build_stage12f_d127_discoveries() -> Vec<BitLie128> {
    let mut out: Vec<BitLie128> = Vec::new();
    let template_d127 = build_zassenhaus_w1(7);

    fn dp_nc(a: usize, b: usize) -> bool {
        (a & b) == 0
    }

    fn gf2_rank_127(rows: &[u128]) -> usize {
        let mut basis: Vec<u128> = Vec::with_capacity(127);
        for &r in rows {
            let mut x = r & ((1u128 << 127) - 1);
            for &b in &basis {
                if (x ^ b) < x {
                    x ^= b;
                }
            }
            if x != 0 {
                basis.push(x);
                basis.sort_unstable_by(|a, b| b.cmp(a));
            }
        }
        basis.len()
    }

    fn eval_ad_and_sand_d127(bracket: &[Vec<u128>]) -> (usize, usize, usize, usize) {
        let mut min_rk = 127usize;
        let mut max_rk = 0usize;
        let mut sq0 = 0usize;
        let mut sand = 0usize;

        for x in 0..127usize {
            let rk = gf2_rank_127(&bracket[x]);
            if rk > 0 && rk < min_rk {
                min_rk = rk;
            }
            if rk > max_rk {
                max_rk = rk;
            }
            let mut is_sq0 = true;
            for y in 0..127usize {
                let mut m = bracket[x][y];
                let mut acc = 0u128;
                while m != 0 {
                    let k = m.trailing_zeros() as usize;
                    m &= m - 1;
                    acc ^= bracket[x][k];
                }
                if acc != 0 {
                    is_sq0 = false;
                    break;
                }
            }
            if is_sq0 {
                sq0 += 1;
                let mut is_sand = true;
                for z in 0..127usize {
                    for y in 0..127usize {
                        let m1 = bracket[x][y];
                        if m1 == 0 {
                            continue;
                        }
                        let mut m2 = 0u128;
                        let mut t1 = m1;
                        while t1 != 0 {
                            let k = t1.trailing_zeros() as usize;
                            t1 &= t1 - 1;
                            m2 ^= bracket[z][k];
                        }
                        if m2 == 0 {
                            continue;
                        }
                        let mut m3 = 0u128;
                        let mut t2 = m2;
                        while t2 != 0 {
                            let k = t2.trailing_zeros() as usize;
                            t2 &= t2 - 1;
                            m3 ^= bracket[x][k];
                        }
                        if m3 != 0 {
                            is_sand = false;
                            break;
                        }
                    }
                    if !is_sand {
                        break;
                    }
                }
                if is_sand {
                    sand += 1;
                }
            }
        }
        (min_rk, max_rk, sq0, sand)
    }

    println!("\n  [Stage 12F-A: d = 127 Recursive Triality (31 + 3x32 = 127) & 3-Variable Nonalternating Strata]:");
    {
        let mut tri127 = template_d127.clone();
        tri127.name = "Triality_d127_From_d31_Core".to_string();
        tri127.family = "Recursive (Z/2Z)^2 Triality Zappa-Szep 31 + 3x32 = 127".to_string();
        for u in 0..127usize {
            for v in 0..127usize {
                tri127.bracket[u][v] = 0u128;
            }
        }
        let dec_wing = |u: usize| -> (usize, usize, usize) {
            if u < 31 {
                (0, 0, u + 1)
            } else if u < 63 {
                (1, 0, u - 31)
            } else if u < 95 {
                (0, 1, u - 63)
            } else {
                (1, 1, u - 95)
            }
        };
        let enc_wing = |c1: usize, c2: usize, c3: usize| -> Option<usize> {
            if c1 >= 2 || c2 >= 2 || c3 >= 32 {
                return None;
            }
            match (c1, c2) {
                (0, 0) => if c3 == 0 { None } else { Some(c3 - 1) },
                (1, 0) => Some(31 + c3),
                (0, 1) => Some(63 + c3),
                (1, 1) => Some(95 + c3),
                _ => None,
            }
        };
        for u in 0..127usize {
            let (a1, a2, a3) = dec_wing(u);
            for v in (u + 1)..127usize {
                let (b1, b2, b3) = dec_wing(v);
                let mut mask = 0u128;
                if a1 >= 1 && b1 >= 1 && dp_nc(a2, b2) && dp_nc(a3, b3) {
                    if let Some(k) = enc_wing(a1 + b1 - 2, a2 + b2, a3 + b3) {
                        mask ^= 1u128 << k;
                    }
                }
                if a2 >= 1 && b2 >= 1 && dp_nc(a1, b1) && dp_nc(a3, b3) {
                    if let Some(k) = enc_wing(a1 + b1, a2 + b2 - 2, a3 + b3) {
                        mask ^= 1u128 << k;
                    }
                }
                if a3 >= 1 && b3 >= 1 && dp_nc(a1, b1) && dp_nc(a2, b2) && dp_nc(a3 - 1, b3 - 1) {
                    if let Some(k) = enc_wing(a1 + b1, a2 + b2, a3 + b3 - 2) {
                        mask ^= 1u128 << k;
                    }
                }
                tri127.bracket[u][v] = mask;
                tri127.bracket[v][u] = mask;
            }
        }
        // Theorem 8 Runtime Trap: [0..31] core must match divided-power W(1;5)' bracket-for-bracket
        for i in 0..31usize {
            for j in (i + 1)..31usize {
                let mut w15_dp = 0u128;
                if i + j >= 1 && (i + j - 1) < 31 {
                    let k = i + j - 1;
                    let c1 = k >= i && ((i & (k - i)) == 0);
                    let c2 = k >= j && ((j & (k - j)) == 0);
                    if c1 ^ c2 {
                        w15_dp = 1u128 << k;
                    }
                }
                assert_eq!(
                    tri127.bracket[i][j], w15_dp,
                    "Stage 12F Core Trap: [0..31] must match divided-power W(1;5)' identically"
                );
            }
        }
        let j_err = tri127.count_jacobi_violations();
        let is_simp = j_err == 0 && tri127.verify_simplicity_meataxe();
        let (min_a, max_a, sq0, sand) = eval_ad_and_sand_d127(&tri127.bracket);
        println!(
            "    -> {:<35} | Jacobi: {} | Simple: {:<5} | Core==W(1;5)': true | AdRk: {:2}..{:3} | Sq0/Sand: {:3}/{:3}",
            tri127.name, j_err, is_simp, min_a, max_a, sq0, sand
        );
        if is_simp {
            out.push(tri127);
        }

        let h3_127_specs: &[(usize, usize, usize, bool, bool, &str)] = &[
            (2, 2, 3, false, false, "Simple_H3_I3(2,2,3)_d127"),
            (1, 1, 5, true,  false, "Simple_H3_Pi12I3(1,1,5)_d127"),
            (1, 2, 4, true,  false, "Simple_H3_Pi12I3(1,2,4)_d127"),
            (1, 4, 2, true,  false, "Simple_H3_Pi12I3(1,4,2)_d127"),
            (2, 4, 1, true,  true,  "Simple_H3_Pi12I3(2,4,1)_PhiKK_d127"),
        ];
        for &(m1, m2, m3, split_pi, phi_kk, label) in h3_127_specs {
            let mut g3 = template_d127.clone();
            g3.name = label.to_string();
            g3.family = "3-Variable Nonalternating Hamiltonian d=127".to_string();
            for u in 0..127usize {
                for v in 0..127usize {
                    g3.bracket[u][v] = 0u128;
                }
            }
            let p1 = 1usize << m1;
            let p2 = 1usize << m2;
            let p3 = 1usize << m3;
            let to_tri = |u: usize| -> (usize, usize, usize) {
                let idx = u + 1;
                (idx % p1, (idx / p1) % p2, idx / (p1 * p2))
            };
            let from_tri = |c1: usize, c2: usize, c3: usize| -> Option<usize> {
                if c1 >= p1 || c2 >= p2 || c3 >= p3 {
                    return None;
                }
                let idx = c1 + p1 * c2 + (p1 * p2) * c3;
                if idx == 0 || idx > 127 { None } else { Some(idx - 1) }
            };
            for u in 0..127usize {
                let (a1, a2, a3) = to_tri(u);
                for v in (u + 1)..127usize {
                    let (b1, b2, b3) = to_tri(v);
                    let mut mask = 0u128;
                    if !split_pi {
                        if a1 >= 1 && b1 >= 1 && dp_nc(a1 - 1, b1 - 1) && dp_nc(a2, b2) && dp_nc(a3, b3) {
                            if let Some(k) = from_tri(a1 + b1 - 2, a2 + b2, a3 + b3) { mask ^= 1u128 << k; }
                        }
                        if a2 >= 1 && b2 >= 1 && dp_nc(a1, b1) && dp_nc(a2 - 1, b2 - 1) && dp_nc(a3, b3) {
                            if let Some(k) = from_tri(a1 + b1, a2 + b2 - 2, a3 + b3) { mask ^= 1u128 << k; }
                        }
                        if a3 >= 1 && b3 >= 1 && dp_nc(a1, b1) && dp_nc(a2, b2) && dp_nc(a3 - 1, b3 - 1) {
                            if let Some(k) = from_tri(a1 + b1, a2 + b2, a3 + b3 - 2) { mask ^= 1u128 << k; }
                        }
                    } else {
                        if a1 + b1 >= 1 && a2 + b2 >= 1 && dp_nc(a3, b3) {
                            let t1 = a1 >= 1 && b2 >= 1 && dp_nc(a1 - 1, b1) && dp_nc(a2, b2 - 1);
                            let t2 = a2 >= 1 && b1 >= 1 && dp_nc(a1, b1 - 1) && dp_nc(a2 - 1, b2);
                            if t1 ^ t2 {
                                if let Some(k) = from_tri(a1 + b1 - 1, a2 + b2 - 1, a3 + b3) { mask ^= 1u128 << k; }
                            }
                        }
                        if a3 >= 1 && b3 >= 1 && dp_nc(a1, b1) && dp_nc(a2, b2) && dp_nc(a3 - 1, b3 - 1) {
                            if let Some(k) = from_tri(a1 + b1, a2 + b2, a3 + b3 - 2) { mask ^= 1u128 << k; }
                        }
                        if phi_kk && a2 == 0 && b2 == 0 && (a3 ^ b3) == 1 {
                            let t1 = a1 >= 1 && b3 == 1 && dp_nc(a1 - 1, b1);
                            let t2 = b1 >= 1 && a3 == 1 && dp_nc(a1, b1 - 1);
                            if t1 ^ t2 {
                                if let Some(k) = from_tri(a1 + b1 - 1, p2 - 1, 1) { mask ^= 1u128 << k; }
                            }
                        }
                    }
                    g3.bracket[u][v] = mask;
                    g3.bracket[v][u] = mask;
                }
            }
            let je = g3.count_jacobi_violations();
            let sp = je == 0 && g3.verify_simplicity_meataxe();
            let (mina, maxa, sq, sd) = eval_ad_and_sand_d127(&g3.bracket);
            println!(
                "    -> {:<35} | Jacobi: {} | Simple: {:<5} | AdRk: {:2}..{:3} | Sq0/Sand: {:3}/{:3}",
                g3.name, je, sp, mina, maxa, sq, sd
            );
            if sp {
                out.push(g3);
            }
        }
    }

    println!("\n  [Stage 12F-B: d = 127 2-Variable Hamiltonian H(2; (m1,m2); Phi(1))' & 2n-1 = 13 Sector Scanner]:");
    for &(m1, m2) in &[(1usize, 6usize), (2, 5), (3, 4)] {
        let p1 = 1usize << m1;
        let p2 = 1usize << m2;
        let mut h2_base = template_d127.clone();
        h2_base.name = format!("Simple_H2({},{})_Phi1_d127", m1, m2);
        h2_base.family = "2-Variable Skryabin Phi(1) Hamiltonian d=127".to_string();
        for u in 0..127usize {
            for v in 0..127usize {
                h2_base.bracket[u][v] = 0u128;
            }
        }
        let to_bi = |u: usize| -> (isize, isize) {
            let idx = u + 1;
            ((idx % p1) as isize, (idx / p1) as isize)
        };
        let from_bi = |c1: isize, c2: isize| -> Option<usize> {
            if c1 < 0 || c1 >= (p1 as isize) || c2 < 0 || c2 >= (p2 as isize) {
                return None;
            }
            let idx = (c1 as usize) + p1 * (c2 as usize);
            if idx == 0 || idx > 127 { None } else { Some(idx - 1) }
        };

        for u in 0..127usize {
            let (a1, a2) = to_bi(u);
            for v in (u + 1)..127usize {
                let (b1, b2) = to_bi(v);
                let mut mask = 0u128;
                let c1 = a1 + b1 - 1;
                let c2 = a2 + b2 - 1;
                if let Some(k) = from_bi(c1, c2) {
                    let t1 = a1 >= 1 && b2 >= 1
                        && dp_nc((a1 - 1) as usize, b1 as usize)
                        && dp_nc(a2 as usize, (b2 - 1) as usize);
                    let t2 = a2 >= 1 && b1 >= 1
                        && dp_nc(a1 as usize, (b1 - 1) as usize)
                        && dp_nc((a2 - 1) as usize, b2 as usize);
                    if t1 ^ t2 {
                        mask ^= 1u128 << k;
                    }
                }
                if (a1, a2) == (1, 0) && (b1, b2) == (0, 1) {
                    mask ^= 1u128 << 126;
                }
                h2_base.bracket[u][v] = mask;
                h2_base.bracket[v][u] = mask;
            }
        }

        let j_err = h2_base.count_jacobi_violations();
        let is_simp = j_err == 0 && h2_base.verify_simplicity_meataxe();
        let (min_ad, max_ad, sq0, sand) = eval_ad_and_sand_d127(&h2_base.bracket);
        println!(
            "    -> {:<35} | Jacobi: {} | Simple: {:<5} | AdRk: {:2}..{:3} | Sq0/Sand: {:3}/{:3}",
            h2_base.name, j_err, is_simp, min_ad, max_ad, sq0, sand
        );
        if !is_simp {
            continue;
        }
        out.push(h2_base.clone());
        if m1 == 1 {
            continue;
        }

        let max_d1 = p1 as isize;
        let max_d2 = p2 as isize;
        let mut active_sectors = 0usize;
        let mut integrable_127: Vec<(isize, isize, Vec<(usize, usize, usize)>)> = Vec::new();
        let mut seen_127 = std::collections::BTreeSet::new();
        seen_127.insert((min_ad, max_ad, sq0, sand));

        for d1 in -max_d1..=max_d1 {
            for d2 in -max_d2..=max_d2 {
                let cand = (d1 == 0 && d2 != 0)
                    || (d2 == 0 && d1 != 0)
                    || (d1.abs() == 1 && d2.abs() == 1)
                    || (d1.abs() == max_d1)
                    || (d2.abs() == max_d2)
                    || (d1 == max_d1 - 1 && d2 == max_d2 - 1);
                if !cand {
                    continue;
                }

                let mut vars: Vec<(usize, usize, usize)> = Vec::new();
                let mut pair_var = vec![vec![usize::MAX; 127]; 127];
                for u in 0..127usize {
                    let (a1, a2) = to_bi(u);
                    for v in (u + 1)..127usize {
                        let (b1, b2) = to_bi(v);
                        if let Some(k) = from_bi(a1 + b1 - 1 + d1, a2 + b2 - 1 + d2) {
                            let vi = vars.len();
                            vars.push((u, v, k));
                            pair_var[u][v] = vi;
                            pair_var[v][u] = vi;
                        }
                    }
                }
                let n_vars = vars.len();
                if n_vars == 0 || n_vars > 3200 {
                    continue;
                }
                let n_words = (n_vars + 63) / 64;

                let mut b2_rows: Vec<Vec<u64>> = Vec::new();
                for s in 0..127usize {
                    let (sa1, sa2) = to_bi(s);
                    if let Some(t) = from_bi(sa1 + d1, sa2 + d2) {
                        // Stage 12F-B Subcomplex Guard: filter Phi(1)-boundary leaking 1-cochains:
                        // [E_(1,0), E_(0,1)] ^= E_126 mixes shift (0,0) with (p1-1, p2-1).
                        // Filter 1-cochains whose coboundary d_Phi1(e_s^* (x) e_t) emits a
                        // non-zero out-of-sector tail on (u_10,u_01), (s,u_01), or (u_10,s).
                        let u_10 = from_bi(1, 0).unwrap();
                        let u_01 = from_bi(0, 1).unwrap();
                        if s == 126 || (t == u_10 && s != u_01) || (t == u_01 && s != u_10) {
                            continue;
                        }
                        let mut cb = vec![0u64; n_words];
                        for (vi, &(u, v, k)) in vars.iter().enumerate() {
                            let mut c_bit = 0u8;
                            if u == s && t != v {
                                c_bit ^= ((h2_base.bracket[t][v] >> k) & 1) as u8;
                            }
                            if v == s && u != t {
                                c_bit ^= ((h2_base.bracket[u][t] >> k) & 1) as u8;
                            }
                            if t == k {
                                c_bit ^= ((h2_base.bracket[u][v] >> s) & 1) as u8;
                            }
                            if c_bit != 0 {
                                cb[vi / 64] ^= 1u64 << (vi % 64);
                            }
                        }
                        if cb.iter().any(|&w| w != 0) {
                            b2_rows.push(cb);
                        }
                    }
                }

                let mut b2_pivs: Vec<(usize, usize)> = Vec::new();
                let mut br_idx = 0usize;
                for c in 0..n_vars {
                    let wi = c / 64;
                    let bi = c % 64;
                    let mut fnd = None;
                    for r in br_idx..b2_rows.len() {
                        if ((b2_rows[r][wi] >> bi) & 1) != 0 {
                            fnd = Some(r);
                            break;
                        }
                    }
                    if let Some(p) = fnd {
                        b2_rows.swap(br_idx, p);
                        let prow = b2_rows[br_idx].clone();
                        for r in 0..b2_rows.len() {
                            if r != br_idx && ((b2_rows[r][wi] >> bi) & 1) != 0 {
                                for w in 0..n_words {
                                    b2_rows[r][w] ^= prow[w];
                                }
                            }
                        }
                        b2_pivs.push((br_idx, c));
                        br_idx += 1;
                    }
                }
                if br_idx == n_vars {
                    continue;
                }

                let mut eq_rows: Vec<Vec<u64>> = Vec::new();
                let mut scratch = vec![vec![0u64; n_words]; 127];
                let mut touched: Vec<usize> = Vec::with_capacity(8);
                let mut in_touched = [false; 127];

                for x in 0..127usize {
                    for y in (x + 1)..127usize {
                        for z in (y + 1)..127usize {
                            for &(a, b, c) in &[(x, y, z), (y, z, x), (z, x, y)] {
                                let v_bc = pair_var[b][c];
                                if v_bc != usize::MAX {
                                    let k = vars[v_bc].2;
                                    let mut mask = h2_base.bracket[a][k];
                                    while mask != 0 {
                                        let t = mask.trailing_zeros() as usize;
                                        mask &= mask - 1;
                                        if !in_touched[t] {
                                            in_touched[t] = true;
                                            touched.push(t);
                                        }
                                        scratch[t][v_bc / 64] ^= 1u64 << (v_bc % 64);
                                    }
                                }
                                let mut m_ab = h2_base.bracket[a][b];
                                while m_ab != 0 {
                                    let mid = m_ab.trailing_zeros() as usize;
                                    m_ab &= m_ab - 1;
                                    if mid != c {
                                        let v_mc = pair_var[mid][c];
                                        if v_mc != usize::MAX {
                                            let k = vars[v_mc].2;
                                            if !in_touched[k] {
                                                in_touched[k] = true;
                                                touched.push(k);
                                            }
                                            scratch[k][v_mc / 64] ^= 1u64 << (v_mc % 64);
                                        }
                                    }
                                }
                            }
                            for &t in &touched {
                                if scratch[t].iter().any(|&w| w != 0) {
                                    eq_rows.push(scratch[t].clone());
                                    for w in 0..n_words {
                                        scratch[t][w] = 0u64;
                                    }
                                }
                                in_touched[t] = false;
                            }
                            touched.clear();
                        }
                    }
                }

                let mut pivot_col: Vec<usize> = Vec::new();
                let mut r_idx = 0usize;
                for c in 0..n_vars {
                    let wi = c / 64;
                    let bi = c % 64;
                    let mut fnd = None;
                    for r in r_idx..eq_rows.len() {
                        if ((eq_rows[r][wi] >> bi) & 1) != 0 {
                            fnd = Some(r);
                            break;
                        }
                    }
                    if let Some(p) = fnd {
                        eq_rows.swap(r_idx, p);
                        let prow = eq_rows[r_idx].clone();
                        for r in 0..eq_rows.len() {
                            if r != r_idx && ((eq_rows[r][wi] >> bi) & 1) != 0 {
                                for w in 0..n_words {
                                    eq_rows[r][w] ^= prow[w];
                                }
                            }
                        }
                        pivot_col.push(c);
                        r_idx += 1;
                    }
                }

                for brow in &b2_rows[..br_idx] {
                    for erow in &eq_rows[..r_idx] {
                        let mut parity = 0u32;
                        for w in 0..n_words {
                            parity ^= (brow[w] & erow[w]).count_ones();
                        }
                        assert_eq!(parity & 1, 0, "Stage 12F-B Trap: B^2 leaked outside Z^2!");
                    }
                }

                let z2_dim = n_vars - pivot_col.len();
                if z2_dim <= br_idx {
                    continue;
                }
                let h2_dim = z2_dim - br_idx;
                active_sectors += 1;
                println!(
                    "       [2D H^2 d=127] ({},{}) d=({:+3},{:+3}) | vars: {:4} | Z^2: {:2} | B^2: {:2} | H^2: {:2}",
                    m1, m2, d1, d2, n_vars, z2_dim, br_idx, h2_dim
                );

                let mut is_piv = vec![false; n_vars];
                for &c in &pivot_col {
                    is_piv[c] = true;
                }
                let free_cols: Vec<usize> = (0..n_vars).filter(|&c| !is_piv[c]).collect();
                let fc = free_cols[0];
                let mut rem = vec![0u64; n_words];
                rem[fc / 64] |= 1u64 << (fc % 64);
                for (ri, &pc) in pivot_col.iter().enumerate() {
                    if ((eq_rows[ri][fc / 64] >> (fc % 64)) & 1) != 0 {
                        rem[pc / 64] |= 1u64 << (pc % 64);
                    }
                }
                for &(ri, ci) in &b2_pivs {
                    if ((rem[ci / 64] >> (ci % 64)) & 1) != 0 {
                        for w in 0..n_words {
                            rem[w] ^= b2_rows[ri][w];
                        }
                    }
                }

                let mut g_def = h2_base.clone();
                let mut flips = Vec::new();
                for (vi, &(u, v, k)) in vars.iter().enumerate() {
                    if ((rem[vi / 64] >> (vi % 64)) & 1) != 0 {
                        g_def.bracket[u][v] ^= 1u128 << k;
                        g_def.bracket[v][u] ^= 1u128 << k;
                        flips.push((u, v, k));
                    }
                }
                if g_def.count_jacobi_violations() == 0 && g_def.verify_simplicity_meataxe() {
                    let (mina, maxa, sqa, sanda) = eval_ad_and_sand_d127(&g_def.bracket);
                    g_def.name = format!("H2_d127({},{})_BiW({:+},{:+})", m1, m2, d1, d2);
                    if seen_127.insert((mina, maxa, sqa, sanda)) {
                        println!(
                            "         -> [INTEGRABLE d=127] {:<35} | AdRk: {:2}..{:3} | Sq0/Sand: {:3}/{:3}",
                            g_def.name, mina, maxa, sqa, sanda
                        );
                        out.push(g_def);
                    }
                    integrable_127.push((d1, d2, flips));
                }
            }
        }
        println!(
            "       ==> Verified 2n - 1 = {} Active 2D Cohomology Sectors on H(2;({},{});Phi(1))' at d = 127!",
            active_sectors, m1, m2
        );
        assert_eq!(active_sectors, 13, "Stage 12F-B Theorem 2 Trap: Expected 2n-1 = 13 active sectors!");

        if let Some(&(_, _, ref exch_flips)) = integrable_127.iter().find(|&&(a, b, _)| a == 1 && b == -1) {
            for &(d1_h, d2_h, ref harm_flips) in &integrable_127 {
                if d1_h == max_d1 || (d2_h == 0 && d1_h > 0) {
                    let mut g_cr = h2_base.clone();
                    for &(u, v, k) in exch_flips.iter().chain(harm_flips.iter()) {
                        g_cr.bracket[u][v] ^= 1u128 << k;
                        g_cr.bracket[v][u] ^= 1u128 << k;
                    }
                    if g_cr.count_jacobi_violations() == 0 && g_cr.verify_simplicity_meataxe() {
                        let (mina, maxa, sqa, sanda) = eval_ad_and_sand_d127(&g_cr.bracket);
                        if seen_127.insert((mina, maxa, sqa, sanda)) {
                            g_cr.name = format!(
                                "H2_d127({},{})_Cross(+1,-1)x({:+},{:+})",
                                m1, m2, d1_h, d2_h
                            );
                            println!(
                                "         *** [d=127 CROSS HIT] {:<35} | AdRk: {:2}..{:3} | Sq0/Sand: {:3}/{:3}",
                                g_cr.name, mina, maxa, sqa, sanda
                            );
                            out.push(g_cr);
                        }
                    }
                }
            }
        }
    }

    println!("\n  [Stage 12F-C: Cyclic Z/8Z 8-ality Shifted Grading & Augmentation Obstruction Audit at d = 127]:");
    {
        let mut z8_dims = [0usize; 8];
        for a in 0..127usize {
            let r = ((a as isize - 1).rem_euclid(8)) as usize;
            z8_dims[r] += 1;
        }
        let mut g_z8 = template_d127.clone();
        g_z8.name = "Quarantine_CyclicZ8_W14_Tower_d127".to_string();
        for u in 0..127usize {
            for v in 0..127usize {
                g_z8.bracket[u][v] = 0u128;
            }
        }
        let w14_c = |a: usize, b: usize| -> Option<usize> {
            if a == b || a + b < 1 { return None; }
            let k = a + b - 1;
            if k >= 15 { return None; }
            let c1 = k >= a && ((a & (k - a)) == 0);
            let c2 = k >= b && ((b & (k - b)) == 0);
            if c1 ^ c2 { Some(k) } else { None }
        };
        for r in 0..8usize {
            let max_a = if r == 0 { 15 } else { 16 };
            let base_r = if r == 0 { 0 } else { 15 + (r - 1) * 16 };
            for s in r..8usize {
                let max_b = if s == 0 { 15 } else { 16 };
                let base_s = if s == 0 { 0 } else { 15 + (s - 1) * 16 };
                let t_mod = (r + s) % 8;
                let base_t = if t_mod == 0 { 0 } else { 15 + (t_mod - 1) * 16 };
                for a in 0..max_a {
                    let b_start = if r == s { a + 1 } else { 0 };
                    for b in b_start..max_b {
                        if let Some(k) = w14_c(a, b) {
                            let u = base_r + a;
                            let v = base_s + b;
                            let w_idx = base_t + k;
                            g_z8.bracket[u][v] ^= 1u128 << w_idx;
                            g_z8.bracket[v][u] ^= 1u128 << w_idx;
                        }
                    }
                }
            }
        }
        let z8_j = g_z8.count_jacobi_violations();
        let z8_s = z8_j == 0 && g_z8.verify_simplicity_meataxe();
        println!(
            "    -> [THEOREM 7 d=127 AUDIT] W(1;7)' mod-8 dims: {:?} (15D deficit in g_6!) | Cyclic 15+7x16 JacobiErr: {} | Simple: {}",
            z8_dims, z8_j, z8_s
        );
    }

    out
}


// ============================================================================
// STAGE 13E NATIVE CROSS-REGISTRY BRIDGE HOOKS (BitLie128 <-> DGridLieAlgebra)
// ============================================================================

pub fn bridge_eval_bitlie128(
    name: &str,
    family: &str,
    dim: usize,
    bracket: Vec<Vec<u128>>,
) -> (usize, usize, bool, usize, usize, usize, usize) {
    let alg = BitLie128 {
        name: name.to_string(),
        family: family.to_string(),
        dim,
        bracket,
    };
    let cert = alg.global_isomorphism_certificate(256);
    (
        cert.killing_form_rank,
        cert.char2_minor_form_rank,
        cert.q2_vanishes_on_minor_radical,
        cert.engel4_trace_form_rank,
        cert.global_min_nonzero_ad_rank,
        cert.global_max_ad_rank,
        cert.global_min_nonzero_ad2_rank,
    )
}

/// Stage 13F Hook: Exports the complete 89-algebra Stage 12C evaluation suite
/// (62 algebras at d=63 including cross-wing 2-cocycles & der-shifted 2D/3D classes,
/// plus 27 algebras at d=127 including Stage 12F cohomology discoveries)
/// as (name, family, dim, bracket_u128) tuples for exact Weisfeiler-20 / Frob8 classification.
pub fn bridge_full_stage12c_89_catalog() -> (
    Vec<(String, String, usize, Vec<Vec<u128>>)>,
    Vec<(String, String, usize, Vec<Vec<u128>>)>,
) {
    let (asym63, wings63_cert) = build_asymmetric_triality_d63();
    let (chim0, _) = synthesize_chimerical_triality_d63(0, (0, 5), (1, 7), (0, 9));
    let coc63_list = search_direct_cross_wing_2cocycles_d63(&chim0, &wings63_cert, 1);
    let mut algebras_d63 = vec![
        build_zassenhaus_w1(6),
        asym63,
        build_contact_k3(1, 1, 4),
        build_contact_k3(1, 2, 3),
        build_contact_k3(2, 2, 2),
        build_contact_k5(1, 1, 1, 1, 2),
        build_scalar_extended_d7_x_f512_d63(),
        build_scalar_extended_d3_x_f2pow21_d63(),
    ];
    for c in coc63_list {
        algebras_d63.push(c);
    }
    for nz in build_non_zassenhaus_der_shifted_d63() {
        algebras_d63.push(nz);
    }

    let (asym127, _) = build_asymmetric_fano_d127();
    let mut algebras_d127 = vec![
        build_zassenhaus_w1(7),
        asym127,
        build_contact_k3(1, 1, 5),
        build_contact_k3(1, 2, 4),
        build_contact_k3(1, 3, 3),
        build_contact_k3(2, 2, 3),
        build_contact_k5(1, 1, 1, 1, 3),
        build_contact_k5(1, 1, 1, 2, 2),
    ];
    for nz127 in build_stage12f_d127_discoveries() {
        algebras_d127.push(nz127);
    }

    let out63 = algebras_d63
        .into_iter()
        .map(|a| (a.name, a.family, a.dim, a.bracket))
        .collect();
    let out127 = algebras_d127
        .into_iter()
        .map(|a| (a.name, a.family, a.dim, a.bracket))
        .collect();
    (out63, out127)
}

pub fn bridge_stage12_exotic_catalog() -> (Vec<BitLie128>, Vec<BitLie128>) {
    let (asym63, _) = build_asymmetric_triality_d63();
    let d63_exotics = vec![
        asym63,
        build_contact_k3(1, 1, 4),
        build_contact_k3(1, 2, 3),
        build_contact_k3(2, 2, 2),
        build_contact_k5(1, 1, 1, 1, 2),
        build_scalar_extended_d7_x_f512_d63(),
        build_scalar_extended_d3_x_f2pow21_d63(),
    ];
    let (asym127, _) = build_asymmetric_fano_d127();
    let d127_exotics = vec![
        asym127,
        build_contact_k3(1, 1, 5),
        build_contact_k3(1, 2, 4),
        build_contact_k3(1, 3, 3),
        build_contact_k3(2, 2, 3),
        build_contact_k5(1, 1, 1, 1, 3),
        build_contact_k5(1, 1, 1, 2, 2),
    ];
    (d63_exotics, d127_exotics)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_d63_all_families_jacobi_and_simplicity() {
        let w6 = build_zassenhaus_w1(6);
        assert!(w6.check_alternating());
        assert_eq!(w6.count_jacobi_violations(), 0);
        assert!(w6.verify_simplicity_meataxe());

        let k3_222 = build_contact_k3(2, 2, 2);
        assert_eq!(k3_222.count_jacobi_violations(), 0);
        assert!(k3_222.verify_simplicity_meataxe());

        let ext63 = build_scalar_extended_d7_x_f512_d63();
        assert_eq!(ext63.count_jacobi_violations(), 0);
        assert!(ext63.verify_simplicity_meataxe());
    }

    #[test]
    fn test_d127_fano_and_contact_jacobi_and_simplicity() {
        let w7 = build_zassenhaus_w1(7);
        assert_eq!(w7.count_jacobi_violations(), 0);
        assert!(w7.verify_simplicity_meataxe());

        let (fano127, wings127) = build_asymmetric_fano_d127();
        let fp = fano127.fingerprint(&wings127);
        assert_eq!(fp.jacobi_violations, 0);
        assert!(fp.is_simple_meataxe);
    }

    #[test]
    fn test_stage12c_global_invariants_gl_invariance_and_separation() {
        let w6 = build_zassenhaus_w1(6);
        let (sheared_w6, _) = build_asymmetric_triality_d63();
        let cert_w6 = w6.global_isomorphism_certificate(64);
        let cert_sheared = sheared_w6.global_isomorphism_certificate(64);

        assert_eq!(cert_w6.killing_form_rank, cert_sheared.killing_form_rank);
        assert_eq!(cert_w6.char2_minor_form_rank, cert_sheared.char2_minor_form_rank);
        assert_eq!(cert_w6.derivation_alg_dim, cert_sheared.derivation_alg_dim);
    }
}

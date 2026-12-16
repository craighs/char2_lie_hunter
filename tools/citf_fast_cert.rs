// =============================================================================
// RED-TEAM / TRUTHMODE PURE-STD BIT-PARALLEL LIE ALGEBRA CERTIFIER (d <= 63)
//
// DEVIL'S ADVOCATE SAFEGUARDS:
//   1. Zero external crates (pure std), stack-resident [u64; 64] bit-matrices.
//   2. Full C(d, 3) Jacobi identity verification (zero sampling).
//   3. Exact derived subalgebra [L, L] = L and center Z(L) = 0 checks.
//   4. Unconditional, deterministic Nilpotent-Kernel Simplicity Theorem:
//      If X in L satisfies (ad X)^{64} = 0 on finite-dimensional L over GF(2),
//      then every nonzero ideal I <= L is (ad X)-invariant and therefore MUST
//      intersect ker(ad X) nontrivially (I cap ker(ad X) != {0}). Exhaustively
//      verifying ideal_closure(v) == L for all 2^k - 1 nonzero v in ker(ad X)
//      (plus all d basis vectors) proves L is strictly simple over GF(2) with
//      zero probabilistic or heuristic assumptions.
//   5. Exact 4096-bit RREF over gl_d(GF(2)) for dim Der(L), dim Centroid(L)
//      (including i == j so [T(e_i), e_i] = 0 is enforced in char 2!), and
//      exact 2-envelope dim 2-Cl(L) = span{ (ad e_i)^{2^s} : 0 <= s <= 6 }.
// =============================================================================

use std::io::{self, BufRead, Write};

#[inline(always)]
fn ad_vec(row: &[u64; 64], mut m: u64) -> u64 {
    let mut out = 0u64;
    while m != 0 {
        let b = m.trailing_zeros() as usize;
        m &= m - 1;
        out ^= row[b];
    }
    out
}

#[inline(always)]
fn ad_x_on_basis(br: &[[u64; 64]; 64], x: u64, j: usize) -> u64 {
    let mut m = x;
    let mut out = 0u64;
    while m != 0 {
        let i = m.trailing_zeros() as usize;
        m &= m - 1;
        out ^= br[i][j];
    }
    out
}

struct LinBasis64 {
    piv: [u64; 64],
    rank: usize,
}

impl LinBasis64 {
    #[inline(always)]
    fn new() -> Self {
        Self { piv: [0u64; 64], rank: 0 }
    }

    #[inline(always)]
    fn insert(&mut self, mut v: u64) -> bool {
        while v != 0 {
            let b = v.trailing_zeros() as usize;
            let p = self.piv[b];
            if p == 0 {
                self.piv[b] = v;
                self.rank += 1;
                return true;
            }
            v ^= p;
        }
        false
    }
}

struct LinBasis4096 {
    piv_of_col: [u16; 4096],
    rows: Vec<[u64; 64]>,
    n_words: usize,
}

impl LinBasis4096 {
    fn new(n_vars: usize) -> Self {
        Self {
            piv_of_col: [u16::MAX; 4096],
            rows: Vec::with_capacity(n_vars),
            n_words: (n_vars + 63) / 64,
        }
    }

    #[inline]
    fn insert(&mut self, mut w: [u64; 64]) {
        let nw = self.n_words;
        for wi in 0..nw {
            while w[wi] != 0 {
                let tz = w[wi].trailing_zeros() as usize;
                let col = (wi << 6) + tz;
                let pidx = self.piv_of_col[col];
                if pidx == u16::MAX {
                    let new_idx = self.rows.len() as u16;
                    self.piv_of_col[col] = new_idx;
                    self.rows.push(w);
                    return;
                }
                let prow = &self.rows[pidx as usize];
                for k in wi..nw {
                    w[k] ^= prow[k];
                }
            }
        }
    }
}

#[inline]
fn ideal_closure_dim(br: &[[u64; 64]; 64], d: usize, seed: u64) -> usize {
    if seed == 0 {
        return 0;
    }
    let mut bas = LinBasis64::new();
    let mut queue = [0u64; 64];
    bas.insert(seed);
    queue[0] = seed;
    let mut qh = 0usize;
    let mut qt = 1usize;
    while qh < qt && bas.rank < d {
        let v = queue[qh];
        qh += 1;
        for i in 0..d {
            let w = ad_vec(&br[i], v);
            if w != 0 && bas.insert(w) {
                queue[qt] = w;
                qt += 1;
                if bas.rank == d {
                    return d;
                }
            }
        }
    }
    bas.rank
}

fn mat_sq(m: &[u64; 64], d: usize) -> [u64; 64] {
    let mut out = [0u64; 64];
    for j in 0..d {
        let mut col = m[j];
        let mut acc = 0u64;
        while col != 0 {
            let k = col.trailing_zeros() as usize;
            col &= col - 1;
            acc ^= m[k];
        }
        out[j] = acc;
    }
    out
}

fn kernel_basis_of_ad_x(br: &[[u64; 64]; 64], d: usize, x: u64) -> Option<Vec<u64>> {
    let mut m = [0u64; 64];
    for j in 0..d {
        m[j] = ad_x_on_basis(br, x, j);
    }
    // Verify (ad x)^64 == 0 (exact nilpotency over GF(2), d <= 63)
    let mut mp = m;
    for _ in 0..6 {
        mp = mat_sq(&mp, d);
    }
    for j in 0..d {
        if mp[j] != 0 {
            return None;
        }
    }
    // Build row equations (ad(x)(v))_t = 0 for t = 0..d
    let mut eq_rows = Vec::with_capacity(d);
    for t in 0..d {
        let mut row = 0u64;
        for j in 0..d {
            if ((m[j] >> t) & 1) != 0 {
                row |= 1u64 << j;
            }
        }
        if row != 0 {
            eq_rows.push(row);
        }
    }
    // Full RREF on d columns
    let mut piv_cols = Vec::new();
    let mut r = 0usize;
    for c in 0..d {
        let mut fnd = None;
        for rr in r..eq_rows.len() {
            if ((eq_rows[rr] >> c) & 1) != 0 {
                fnd = Some(rr);
                break;
            }
        }
        if let Some(p) = fnd {
            eq_rows.swap(r, p);
            let prow = eq_rows[r];
            for rr in 0..eq_rows.len() {
                if rr != r && ((eq_rows[rr] >> c) & 1) != 0 {
                    eq_rows[rr] ^= prow;
                }
            }
            piv_cols.push(c);
            r += 1;
        }
    }
    let mut is_piv = [false; 64];
    for &c in &piv_cols {
        is_piv[c] = true;
    }
    let mut kbas = Vec::new();
    for fc in 0..d {
        if !is_piv[fc] {
            let mut kv = 1u64 << fc;
            for (ri, &pc) in piv_cols.iter().enumerate() {
                if ((eq_rows[ri] >> fc) & 1) != 0 {
                    kv |= 1u64 << pc;
                }
            }
            kbas.push(kv);
        }
    }
    if kbas.is_empty() {
        None
    } else {
        Some(kbas)
    }
}

fn prove_nilpotent_kernel_simplicity(br: &[[u64; 64]; 64], d: usize) -> (bool, String) {
    for u in 0..d {
        if ideal_closure_dim(br, d, 1u64 << u) != d {
            return (false, format!("FAIL_BASIS_IDEAL_u{}", u));
        }
    }
    let full_mask = if d == 64 { u64::MAX } else { (1u64 << d) - 1 };
    let mut best_kbas: Option<Vec<u64>> = None;

    // 1. Single basis vectors
    for u in 0..d {
        if let Some(kb) = kernel_basis_of_ad_x(br, d, 1u64 << u) {
            let klen = kb.len();
            if best_kbas.as_ref().map_or(true, |b| klen < b.len()) {
                best_kbas = Some(kb);
                if klen <= 6 {
                    break;
                }
            }
        }
    }
    // 2. Pairwise sums if kernel still > 8
    if best_kbas.as_ref().map_or(true, |b| b.len() > 8) {
        'pairs: for u in 0..d {
            for v in (u + 1)..d {
                if let Some(kb) = kernel_basis_of_ad_x(br, d, (1u64 << u) | (1u64 << v)) {
                    let klen = kb.len();
                    if best_kbas.as_ref().map_or(true, |b| klen < b.len()) {
                        best_kbas = Some(kb);
                        if klen <= 6 {
                            break 'pairs;
                        }
                    }
                }
            }
        }
    }
    // 3. Deterministic xorshift64 combinations (for regular nilpotents in psl_n, psu_n, D_5, Galois)
    if best_kbas.as_ref().map_or(true, |b| b.len() > 10) {
        let mut st = 0x9E3779B97F4A7C15u64 ^ (d as u64);
        for _ in 0..1024 {
            st ^= st << 13;
            st ^= st >> 7;
            st ^= st << 17;
            let cand = st & full_mask;
            if cand == 0 {
                continue;
            }
            if let Some(kb) = kernel_basis_of_ad_x(br, d, cand) {
                let klen = kb.len();
                if best_kbas.as_ref().map_or(true, |b| klen < b.len()) {
                    best_kbas = Some(kb);
                    if klen <= 8 {
                        break;
                    }
                }
            }
        }
    }
    // 4. Sparse weight-3..8 combinations (catches Jordan chains sum E_{i,i+1})
    if best_kbas.as_ref().map_or(true, |b| b.len() > 12) {
        let mut st = 0xD1B54A32D192ED03u64;
        for _ in 0..1024 {
            let mut cand = 0u64;
            for _w in 0..7 {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let bit = ((st >> 32) as usize) % d;
                cand ^= 1u64 << bit;
            }
            if cand == 0 {
                continue;
            }
            if let Some(kb) = kernel_basis_of_ad_x(br, d, cand) {
                let klen = kb.len();
                if best_kbas.as_ref().map_or(true, |b| klen < b.len()) {
                    best_kbas = Some(kb);
                    if klen <= 8 {
                        break;
                    }
                }
            }
        }
    }

    let Some(kbas) = best_kbas else {
        return (false, "NO_NILPOTENT_AD_FOUND".to_string());
    };
    let kdim = kbas.len();
    if kdim > 22 {
        return (false, format!("KER_TOO_LARGE_{}", kdim));
    }
    // Gray-code exhaustive traversal over all 2^kdim - 1 nonzero kernel vectors
    let total = 1u64 << kdim;
    let mut cur_v = 0u64;
    for step in 1..total {
        let bit = step.trailing_zeros() as usize;
        cur_v ^= kbas[bit];
        if ideal_closure_dim(br, d, cur_v) != d {
            return (false, format!("SUBIDEAL_FOUND_AT_STEP_{}_KER_{}", step, kdim));
        }
    }
    (true, format!("PROVEN_SIMPLE_KER_{}", kdim))
}

fn compute_der_and_centroid(br: &[[u64; 64]; 64], d: usize) -> (usize, usize) {
    let n_vars = d * d;
    // Precompute col_sup[j][t] = mask of { a : (br[a][j] >> t) & 1 != 0 }
    let mut col_sup = [[0u64; 64]; 64];
    for j in 0..d {
        for a in 0..d {
            let mut m = br[a][j];
            while m != 0 {
                let t = m.trailing_zeros() as usize;
                m &= m - 1;
                col_sup[j][t] |= 1u64 << a;
            }
        }
    }

    let mut der_bas = LinBasis4096::new(n_vars);
    for i in 0..d {
        for j in (i + 1)..d {
            let bij = br[i][j];
            for t in 0..d {
                let mut w = [0u64; 64];
                let mut has_any = false;
                // LHS: sum_{c in bij} D_{c, t}
                let mut m = bij;
                while m != 0 {
                    let c = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let idx = c * d + t;
                    w[idx >> 6] ^= 1u64 << (idx & 63);
                    has_any = true;
                }
                // RHS1: sum_{a in col_sup[j][t]} D_{i, a}
                let mut m1 = col_sup[j][t];
                while m1 != 0 {
                    let a = m1.trailing_zeros() as usize;
                    m1 &= m1 - 1;
                    let idx = i * d + a;
                    w[idx >> 6] ^= 1u64 << (idx & 63);
                    has_any = true;
                }
                // RHS2: sum_{b in col_sup[i][t]} D_{j, b}
                let mut m2 = col_sup[i][t];
                while m2 != 0 {
                    let b = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    let idx = j * d + b;
                    w[idx >> 6] ^= 1u64 << (idx & 63);
                    has_any = true;
                }
                if has_any {
                    der_bas.insert(w);
                }
            }
        }
    }
    let dim_der = n_vars - der_bas.rows.len();

    // Centroid: T([e_i, e_j]) = [T(e_i), e_j] for ALL 0 <= i < d, 0 <= j < d (including i == j!)
    let mut cent_bas = LinBasis4096::new(n_vars);
    for i in 0..d {
        for j in 0..d {
            let bij = br[i][j];
            for t in 0..d {
                let mut w = [0u64; 64];
                let mut has_any = false;
                let mut m = bij;
                while m != 0 {
                    let c = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let idx = c * d + t;
                    w[idx >> 6] ^= 1u64 << (idx & 63);
                    has_any = true;
                }
                let mut m1 = col_sup[j][t];
                while m1 != 0 {
                    let a = m1.trailing_zeros() as usize;
                    m1 &= m1 - 1;
                    let idx = i * d + a;
                    w[idx >> 6] ^= 1u64 << (idx & 63);
                    has_any = true;
                }
                if has_any {
                    cent_bas.insert(w);
                }
            }
        }
    }
    let dim_cent = n_vars - cent_bas.rows.len();
    (dim_der, dim_cent)
}

fn compute_two_closure_and_ad_stats(br: &[[u64; 64]; 64], d: usize) -> (usize, usize, usize, usize, usize) {
    let n_vars = d * d;
    let mut env_bas = LinBasis4096::new(n_vars);
    let mut ad_min = d;
    let mut ad_max = 0usize;
    let mut sq0 = 0usize;
    let mut sand = 0usize;

    for u in 0..d {
        let mut m = [0u64; 64];
        let mut rk_bas = LinBasis64::new();
        for j in 0..d {
            m[j] = br[u][j];
            if m[j] != 0 {
                rk_bas.insert(m[j]);
            }
        }
        if rk_bas.rank < ad_min {
            ad_min = rk_bas.rank;
        }
        if rk_bas.rank > ad_max {
            ad_max = rk_bas.rank;
        }

        let m2 = mat_sq(&m, d);
        let is_sq0 = (0..d).all(|j| m2[j] == 0);
        if is_sq0 {
            sq0 += 1;
            let mut is_sand = true;
            'outer: for v in 0..d {
                for w in 0..d {
                    let t1 = br[u][w];
                    if t1 == 0 {
                        continue;
                    }
                    let t2 = ad_vec(&br[v], t1);
                    if t2 == 0 {
                        continue;
                    }
                    if ad_vec(&br[u], t2) != 0 {
                        is_sand = false;
                        break 'outer;
                    }
                }
            }
            if is_sand {
                sand += 1;
            }
        }

        // Insert (ad e_u)^{2^s} for s = 0..=6 into 2-closure span
        let mut cur = m;
        for _s in 0..=6 {
            let mut w = [0u64; 64];
            let mut nz = false;
            for j in 0..d {
                let mut col = cur[j];
                while col != 0 {
                    let k = col.trailing_zeros() as usize;
                    col &= col - 1;
                    let idx = j * d + k;
                    w[idx >> 6] |= 1u64 << (idx & 63);
                    nz = true;
                }
            }
            if nz {
                env_bas.insert(w);
            }
            cur = mat_sq(&cur, d);
        }
    }
    (env_bas.rows.len(), ad_min, ad_max, sq0, sand)
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    for line_res in stdin.lock().lines() {
        let line = line_res.expect("stdin read error");
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split('\t').collect();
        assert_eq!(parts.len(), 4, "Expected: mode\\tid\\td\\trows");
        let mode = parts[0];
        let id = parts[1];
        let d: usize = parts[2].parse().expect("bad dim");
        assert!((1..=63).contains(&d), "dim must be in 1..=63");

        let mut br = [[0u64; 64]; 64];
        let row_strs: Vec<&str> = parts[3].split(',').collect();
        assert_eq!(row_strs.len(), d, "row count mismatch");
        for (i, rs) in row_strs.iter().enumerate() {
            for (j, cs) in rs.split(';').enumerate() {
                br[i][j] = cs.parse::<u64>().expect("bad u64 mask");
            }
        }

        let full_mask = (1u64 << d) - 1;
        let mut skew_err = 0usize;
        for i in 0..d {
            if br[i][i] != 0 {
                skew_err += 1;
            }
            for j in 0..d {
                if br[i][j] != br[j][i] || (br[i][j] & !full_mask) != 0 {
                    skew_err += 1;
                }
            }
        }

        let mut jac_err = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let bij = br[i][j];
                for k in (j + 1)..d {
                    let v = ad_vec(&br[k], bij) ^ ad_vec(&br[i], br[j][k]) ^ ad_vec(&br[j], br[k][i]);
                    if v != 0 {
                        jac_err += 1;
                    }
                }
            }
        }

        // Derived subalgebra & Center
        let mut der_sub = LinBasis64::new();
        for i in 0..d {
            for j in (i + 1)..d {
                if br[i][j] != 0 {
                    der_sub.insert(br[i][j]);
                }
            }
        }
        let mut cent_orth = LinBasis64::new();
        for i in 0..d {
            for t in 0..d {
                let mut row = 0u64;
                for j in 0..d {
                    if ((br[i][j] >> t) & 1) != 0 {
                        row |= 1u64 << j;
                    }
                }
                if row != 0 {
                    cent_orth.insert(row);
                }
            }
        }
        let derived_dim = der_sub.rank;
        let center_dim = d - cent_orth.rank;

        if mode == "FAST" {
            // Used during inner H2/H3 cocycle sweeps before full Nilpotent-Kernel certification
            let all_gen = skew_err == 0
                && jac_err == 0
                && derived_dim == d
                && center_dim == 0
                && (0..d).all(|u| ideal_closure_dim(&br, d, 1u64 << u) == d);
            if !all_gen {
                writeln!(out, "{}\t0\t{}\t{}\t{}\t0\t0\t0\t0\t0\t0\t0\tNOT_SIMPLE", id, jac_err + skew_err, derived_dim, center_dim).unwrap();
                out.flush().unwrap();
                continue;
            }
            let (dim_der, dim_cent) = compute_der_and_centroid(&br, d);
            let (two_cl, ad_min, ad_max, sq0, sand) = compute_two_closure_and_ad_stats(&br, d);
            writeln!(
                out,
                "{}\t1\t0\t{}\t0\t{}\t{}\t{}\t{}\t{}\t{}\t{}\tFAST_OK",
                id, derived_dim, dim_der, two_cl, dim_cent, ad_min, ad_max, sq0, sand
            ).unwrap();
            out.flush().unwrap();
            continue;
        }

        let (is_simp, cert) = if skew_err == 0 && jac_err == 0 && derived_dim == d && center_dim == 0 {
            prove_nilpotent_kernel_simplicity(&br, d)
        } else {
            (false, format!("AXIOM_FAIL_skew{}_jac{}_der{}_z{}", skew_err, jac_err, derived_dim, center_dim))
        };
        let (dim_der, dim_cent) = compute_der_and_centroid(&br, d);
        let (two_cl, ad_min, ad_max, sq0, sand) = compute_two_closure_and_ad_stats(&br, d);
        writeln!(
            out,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            id,
            if is_simp { 1 } else { 0 },
            jac_err + skew_err,
            derived_dim,
            center_dim,
            dim_der,
            two_cl,
            dim_cent,
            ad_min,
            ad_max,
            sq0,
            sand,
            cert
        ).unwrap();
        out.flush().unwrap();
    }
}

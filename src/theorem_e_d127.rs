// src/theorem_e_d127.rs
// ============================================================================
// Theorem E (d=127): Native BitLie128 Out2_Abelian & GL(127, F_2) Prover
// Pure Rust std + rayon (Zero external serde dependency, 100% 7-bit ASCII I/O)
//
// DEVIL'S ADVOCATE / RED-TEAM MATHEMATICAL JUSTIFICATIONS:
// 1. Proxy Rejection: Never touches dist/assets/tensors/stage_12..18.bin
//    (which are multi-component visualizer proxies). Operates exclusively on
//    authentic BitLie128 constructors from Stage 12 / 12F.
// 2. Full 333,375-Triple Jacobi Gate: Sampling Jacobi can miss sparse cocycle
//    defects. We verify 100% of all C(127, 3) = 333,375 basis triples.
// 3. Unconditional Linearity of Psi_1 & Out2_Abelian Gate:
//    In char 2, (ad(x+y))^2 = (ad x)^2 + (ad y)^2 + ad([x,y]), so
//    Psi_1: g -> Der(g)/ad(g), x |-> (ad x)^2 mod ad(g) is unconditionally
//    F_2-linear and K_1 = ker(Psi_1) is strictly Aut(g)-invariant.
//    Higher Frobenius maps Psi_m are gated by verifying [g_[2], g_[2]] <= ad(g).
// 4. Online RREF Generator Propagation:
//    Naive dense RREF at d=127 requires 16,129 unknowns and 1,016,127 scalar
//    equations. Because simple d=127 algebras are 2- or 3-generated, pinning
//    generators inside small Aut(g)-invariant subspaces and propagating
//    phi([u,v]) = [phi(u), phi(v)] in live RREF prunes invalid branches in
//    microseconds and yields exact columns cols[k] = phi(e_k) at rank 127.
// 5. Mandatory Randomized Self-Isomorphism Gate & Independent Verifier:
//    Before solving any cross-algebra pair, the solver must recover a non-trivial
//    conjugation of W(1;7_prime)_d127 with rank=127 and 0/8,001 bracket errors.
// ============================================================================

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as FmtWrite;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::Path;
use std::time::Instant;

use rayon::prelude::*;

use crate::triality_fano_d63_d127::{
    build_asymmetric_fano_d127, build_contact_k3, build_contact_k5,
    build_stage12f_d127_discoveries, build_zassenhaus_w1, BitLie128,
};

const D: usize = 127;
const MASK127: u128 = (1u128 << 127) - 1;

// ----------------------------------------------------------------------------
// Core F_2^127 Linear Algebra & Operator Primitives
// ----------------------------------------------------------------------------

#[inline]
fn bracket_vec(alg: &BitLie128, mut x: u128, y: u128) -> u128 {
    let mut out = 0u128;
    while x != 0 {
        let i = x.trailing_zeros() as usize;
        x &= x - 1;
        let row = &alg.bracket[i];
        let mut ym = y;
        while ym != 0 {
            let j = ym.trailing_zeros() as usize;
            ym &= ym - 1;
            out ^= row[j];
        }
    }
    out & MASK127
}

#[inline]
fn apply_cols(cols: &[u128; D], mut v: u128) -> u128 {
    let mut out = 0u128;
    while v != 0 {
        let j = v.trailing_zeros() as usize;
        v &= v - 1;
        out ^= cols[j];
    }
    out & MASK127
}

fn gf2_rref_basis(vecs: &[u128]) -> Vec<u128> {
    let mut basis: Vec<(usize, u128)> = Vec::new();
    for &raw in vecs {
        let mut v = raw & MASK127;
        for &(pb, b) in &basis {
            if (v >> pb) & 1 != 0 {
                v ^= b;
            }
        }
        if v != 0 {
            let pb = v.trailing_zeros() as usize;
            for &mut (_, ref mut b) in &mut basis {
                if (*b >> pb) & 1 != 0 {
                    *b ^= v;
                }
            }
            basis.push((pb, v));
            basis.sort_unstable_by_key(|&(p, _)| p);
        }
    }
    basis.into_iter().map(|(_, b)| b).collect()
}

fn gf2_rank(vecs: &[u128]) -> usize {
    gf2_rref_basis(vecs).len()
}

fn gf2_nullspace(cols: &[u128]) -> Vec<u128> {
    let n = cols.len();
    let mut pivots: Vec<(usize, u128, u128)> = Vec::new();
    let mut null_basis: Vec<u128> = Vec::new();
    for j in 0..n {
        let mut v = cols[j] & MASK127;
        let mut comb = 1u128 << j;
        for &(pb, pv, pc) in &pivots {
            if (v >> pb) & 1 != 0 {
                v ^= pv;
                comb ^= pc;
            }
        }
        if v == 0 {
            null_basis.push(comb);
        } else {
            let pb = v.trailing_zeros() as usize;
            pivots.push((pb, v, comb));
        }
    }
    gf2_rref_basis(&null_basis)
}

fn subspace_bracket(alg: &BitLie128, u_basis: &[u128], v_basis: &[u128]) -> Vec<u128> {
    let mut raw: Vec<u128> = Vec::with_capacity(u_basis.len() * v_basis.len());
    for &u in u_basis {
        for &v in v_basis {
            let b = bracket_vec(alg, u, v);
            if b != 0 {
                raw.push(b);
            }
        }
    }
    gf2_rref_basis(&raw)
}

fn subspace_centralizer(alg: &BitLie128, target: &[u128], ambient: &[u128]) -> Vec<u128> {
    let mut cur: Vec<u128> = ambient.to_vec();
    for &t in target {
        if cur.is_empty() {
            break;
        }
        let imgs: Vec<u128> = cur.iter().map(|&x| bracket_vec(alg, x, t)).collect();
        let ns = gf2_nullspace(&imgs);
        let mut next: Vec<u128> = Vec::with_capacity(ns.len());
        for mut mask in ns {
            let mut acc = 0u128;
            while mask != 0 {
                let idx = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                acc ^= cur[idx];
            }
            next.push(acc);
        }
        cur = gf2_rref_basis(&next);
    }
    cur
}

// ----------------------------------------------------------------------------
fn subspace_intersect(u_basis: &[u128], v_basis: &[u128]) -> Vec<u128> {
    if u_basis.is_empty() || v_basis.is_empty() {
        return Vec::new();
    }
    let mut cols: Vec<u128> = Vec::with_capacity(u_basis.len() + v_basis.len());
    cols.extend_from_slice(u_basis);
    cols.extend_from_slice(v_basis);
    let ns = gf2_nullspace(&cols);
    let nu = u_basis.len();
    let mut out = Vec::with_capacity(ns.len());
    for mask in ns {
        let mut u_mask = mask & ((1u128 << nu) - 1);
        let mut acc = 0u128;
        while u_mask != 0 {
            let i = u_mask.trailing_zeros() as usize;
            u_mask &= u_mask - 1;
            acc ^= u_basis[i];
        }
        if acc != 0 {
            out.push(acc);
        }
    }
    gf2_rref_basis(&out)
}

// ----------------------------------------------------------------------------
// 127x127 Bit-Matrix Algebra for 2-Envelope & Out2_Abelian Gate
// ----------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq)]
struct Mat127 {
    cols: [u128; D],
}

impl Mat127 {
    fn from_ad(alg: &BitLie128, x: usize) -> Self {
        let mut cols = [0u128; D];
        for j in 0..D {
            cols[j] = alg.bracket[x][j] & MASK127;
        }
        Self { cols }
    }

    fn mul(&self, other: &Self) -> Self {
        let mut out = [0u128; D];
        for j in 0..D {
            out[j] = apply_cols(&self.cols, other.cols[j]);
        }
        Self { cols: out }
    }

    fn square(&self) -> Self {
        self.mul(self)
    }

    fn commutator(&self, other: &Self) -> Self {
        let ab = self.mul(other);
        let ba = other.mul(self);
        let mut cols = [0u128; D];
        for j in 0..D {
            cols[j] = ab.cols[j] ^ ba.cols[j];
        }
        Self { cols }
    }

    fn xor_assign(&mut self, other: &Self) {
        for j in 0..D {
            self.cols[j] ^= other.cols[j];
        }
    }

    fn first_nonzero_bit(&self) -> Option<(usize, usize)> {
        for j in 0..D {
            if self.cols[j] != 0 {
                return Some((j, self.cols[j].trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline]
    fn get_bit(&self, col: usize, bit: usize) -> bool {
        ((self.cols[col] >> bit) & 1) != 0
    }
}

struct MatBasis {
    pivots: Vec<((usize, usize), Mat127)>,
}

impl MatBasis {
    fn new() -> Self {
        Self { pivots: Vec::new() }
    }

    fn reduce(&self, m: &mut Mat127) {
        for &((col, bit), ref pm) in &self.pivots {
            if m.get_bit(col, bit) {
                m.xor_assign(pm);
            }
        }
    }

    fn insert(&mut self, mut m: Mat127) -> bool {
        self.reduce(&mut m);
        if let Some(piv) = m.first_nonzero_bit() {
            self.pivots.push((piv, m));
            true
        } else {
            false
        }
    }

    fn contains(&self, m: &Mat127) -> bool {
        let mut tmp = m.clone();
        self.reduce(&mut tmp);
        tmp.first_nonzero_bit().is_none()
    }

    fn dim(&self) -> usize {
        self.pivots.len()
    }
}

// ----------------------------------------------------------------------------
// Red-Team Pre-Gate & Characteristic Invariant Extraction
// ----------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct AuthProfile {
    name: String,
    jacobi_violations: usize,
    is_alternating: bool,
    is_symmetric: bool,
    center_dim: usize,
    derived_dim: usize,
    two_closure_dim: usize,
    out2_abelian: bool,
    frob_dims: [usize; 6],
    k1_derived_dims: Vec<usize>,
    char_subspaces: Vec<(String, Vec<u128>)>,
    bucket_key: String,
}

fn verify_jacobi_full_127(alg: &BitLie128) -> (bool, bool, usize) {
    let mut is_alt = true;
    let mut is_sym = true;
    for i in 0..D {
        if (alg.bracket[i][i] & MASK127) != 0 {
            is_alt = false;
        }
        for j in (i + 1)..D {
            if (alg.bracket[i][j] & MASK127) != (alg.bracket[j][i] & MASK127) {
                is_sym = false;
            }
        }
    }
    let viol: usize = (0..D)
        .into_par_iter()
        .map(|i| {
            let mut local_v = 0usize;
            for j in (i + 1)..D {
                let bij = alg.bracket[i][j] & MASK127;
                for k in (j + 1)..D {
                    let bjk = alg.bracket[j][k] & MASK127;
                    let bik = alg.bracket[i][k] & MASK127;
                    let t1 = bracket_vec(alg, 1u128 << i, bjk);
                    let t2 = bracket_vec(alg, 1u128 << j, bik);
                    let t3 = bracket_vec(alg, 1u128 << k, bij);
                    if (t1 ^ t2 ^ t3) != 0 {
                        local_v += 1;
                    }
                }
            }
            local_v
        })
        .sum();
    (is_alt, is_sym, viol)
}

fn compute_auth_profile(alg: &BitLie128) -> AuthProfile {
    let (is_alt, is_sym, jac_v) = verify_jacobi_full_127(alg);
    let full_basis: Vec<u128> = (0..D).map(|i| 1u128 << i).collect();
    let derived_basis = subspace_bracket(alg, &full_basis, &full_basis);
    let center_basis = subspace_centralizer(alg, &full_basis, &full_basis);

    let ad_mats: Vec<Mat127> = (0..D).map(|i| Mat127::from_ad(alg, i)).collect();
    let mut ad_basis = MatBasis::new();
    for m in &ad_mats {
        ad_basis.insert(m.clone());
    }

    let mut env_basis = MatBasis::new();
    for m in &ad_mats {
        env_basis.insert(m.clone());
    }
    let mut sq_reduced: Vec<Mat127> = Vec::with_capacity(D);
    let mut outer_gens: Vec<Mat127> = Vec::new();
    for i in 0..D {
        let mut sq = ad_mats[i].square();
        ad_basis.reduce(&mut sq);
        sq_reduced.push(sq.clone());
        if env_basis.insert(sq.clone()) {
            outer_gens.push(sq);
        }
    }

    let mut piv_map: Vec<((usize, usize), Mat127, u128)> = Vec::new();
    let mut k1_raw: Vec<u128> = Vec::new();
    for i in 0..D {
        let mut m = sq_reduced[i].clone();
        let mut comb = 1u128 << i;
        for &((col, bit), ref pm, pc) in &piv_map {
            if m.get_bit(col, bit) {
                m.xor_assign(pm);
                comb ^= pc;
            }
        }
        if let Some(piv) = m.first_nonzero_bit() {
            piv_map.push((piv, m, comb));
        } else {
            k1_raw.push(comb);
        }
    }
    let k1_basis = gf2_rref_basis(&k1_raw);

    let mut frob_dims = [0usize; 6];
    frob_dims[0] = env_basis.dim() - ad_basis.dim();
    let mut frontier = outer_gens.clone();
    for step in 1..6 {
        let mut next_frontier = Vec::new();
        for m in &frontier {
            let sq = m.square();
            if env_basis.insert(sq.clone()) {
                outer_gens.push(sq.clone());
                next_frontier.push(sq);
            }
        }
        frob_dims[step] = env_basis.dim() - ad_basis.dim();
        frontier = next_frontier;
    }

    let mut out2_abelian = true;
    'outer_chk: for i in 0..outer_gens.len() {
        for j in (i + 1)..outer_gens.len() {
            let comm = outer_gens[i].commutator(&outer_gens[j]);
            if !ad_basis.contains(&comm) {
                out2_abelian = false;
                break 'outer_chk;
            }
        }
    }

    let mut char_subspaces: Vec<(String, Vec<u128>)> = Vec::new();
    char_subspaces.push(("K1".to_string(), k1_basis.clone()));

    let mut k1_derived_dims = Vec::new();
    let mut k1_center_dims = Vec::new();
    let mut k1_cent_g_dims = Vec::new();
    let mut cur = k1_basis.clone();
    for step in 0..8 {
        k1_derived_dims.push(cur.len());
        let z_cur = subspace_centralizer(alg, &cur, &cur);
        k1_center_dims.push(z_cur.len());
        if !z_cur.is_empty() && z_cur.len() < D {
            char_subspaces.push((format!("Z(K1^{})", step), z_cur));
        }
        let cg_cur = subspace_centralizer(alg, &cur, &full_basis);
        k1_cent_g_dims.push(cg_cur.len());
        if !cg_cur.is_empty() && cg_cur.len() < D {
            char_subspaces.push((format!("Cg(K1^{})", step), cg_cur));
        }
        let next = subspace_bracket(alg, &cur, &cur);
        if next.len() == cur.len() || next.is_empty() {
            if next.is_empty() {
                k1_derived_dims.push(0);
            }
            break;
        }
        char_subspaces.push((format!("K1^{}", step + 1), next.clone()));
        cur = next;
    }

    let mut k1_lcs_dims = Vec::new();
    let mut lcs = k1_basis.clone();
    for step in 0..8 {
        k1_lcs_dims.push(lcs.len());
        let next = subspace_bracket(alg, &k1_basis, &lcs);
        if next.len() == lcs.len() || next.is_empty() {
            if next.is_empty() {
                k1_lcs_dims.push(0);
            }
            break;
        }
        char_subspaces.push((format!("LCS_{}(K1)", step + 1), next.clone()));
        lcs = next;
    }

    // Higher Frobenius kernels K_m = ker(Psi_m: g -> F_m / F_{m-1}) gated by out2_abelian
    let mut km_dims: Vec<usize> = Vec::new();
    let mut km_der1_dims: Vec<usize> = Vec::new();
    let mut km_inter_dims: Vec<usize> = Vec::new();
    if out2_abelian {
        let mut f_prev = MatBasis::new();
        for m in &ad_mats {
            f_prev.insert(m.clone());
        }
        let mut cur_pows: Vec<Mat127> = ad_mats.clone();
        for m_step in 1..=6 {
            let mut next_pows: Vec<Mat127> = Vec::with_capacity(D);
            for x in 0..D {
                next_pows.push(cur_pows[x].square());
            }
            let mut pivs: Vec<((usize, usize), Mat127, u128)> = Vec::new();
            let mut km_raw: Vec<u128> = Vec::new();
            for x in 0..D {
                let mut mat = next_pows[x].clone();
                f_prev.reduce(&mut mat);
                let mut comb = 1u128 << x;
                for &((col, bit), ref pm, pc) in &pivs {
                    if mat.get_bit(col, bit) {
                        mat.xor_assign(pm);
                        comb ^= pc;
                    }
                }
                if let Some(piv) = mat.first_nonzero_bit() {
                    pivs.push((piv, mat, comb));
                } else {
                    km_raw.push(comb);
                }
            }
            let km_basis = gf2_rref_basis(&km_raw);
            km_dims.push(km_basis.len());
            let km_d1 = subspace_bracket(alg, &km_basis, &km_basis);
            km_der1_dims.push(km_d1.len());
            if m_step >= 2 && !km_basis.is_empty() && km_basis.len() < D {
                let k_inter = subspace_intersect(&km_basis, &k1_basis);
                km_inter_dims.push(k_inter.len());
                char_subspaces.push((format!("K{}", m_step), km_basis.clone()));
                let z_km = subspace_centralizer(alg, &km_basis, &km_basis);
                if !z_km.is_empty() && z_km.len() <= 12 {
                    char_subspaces.push((format!("Z(K{})", m_step), z_km));
                }
            }
            for mat in &next_pows {
                f_prev.insert(mat.clone());
            }
            cur_pows = next_pows;
        }
    }

    // Fine GL(127, F_2)-invariant multiset on small Aut(g)-invariant subspaces (dim <= 6)
    // For every nonzero v in S, (rank(ad v), rank((ad v)^2), rank((ad v)^4)) is strictly Aut(g)-invariant.
    let mut fine_sig: Vec<(String, Vec<(usize, usize, usize)>)> = Vec::new();
    for (sname, sbasis) in &char_subspaces {
        if !sbasis.is_empty() && sbasis.len() <= 5 {
            let mut h: Vec<(usize, usize, usize)> = Vec::new();
            for v in enumerate_subspace(sbasis) {
                let mut cols = [0u128; D];
                for j in 0..D {
                    cols[j] = bracket_vec(alg, v, 1u128 << j);
                }
                let m1 = Mat127 { cols };
                let r1 = gf2_rank(&m1.cols);
                let m2 = m1.square();
                let r2 = gf2_rank(&m2.cols);
                let m4 = m2.square();
                let r4 = gf2_rank(&m4.cols);
                h.push((r1, r2, r4));
            }
            h.sort_unstable();
            fine_sig.push((sname.clone(), h));
        }
    }
    fine_sig.sort_by(|a, b| a.0.cmp(&b.0));

    let bucket_key = format!(
        "2cl={}|o2a={}|frob={:?}|km={:?}|kmd1={:?}|kmi={:?}|der={:?}|lcs={:?}|z={:?}|cg={:?}|fine={:?}",
        env_basis.dim(),
        out2_abelian,
        frob_dims,
        km_dims,
        km_der1_dims,
        km_inter_dims,
        k1_derived_dims,
        k1_lcs_dims,
        k1_center_dims,
        k1_cent_g_dims,
        fine_sig
    );

    AuthProfile {
        name: alg.name.clone(),
        jacobi_violations: jac_v,
        is_alternating: is_alt,
        is_symmetric: is_sym,
        center_dim: center_basis.len(),
        derived_dim: derived_basis.len(),
        two_closure_dim: env_basis.dim(),
        out2_abelian,
        frob_dims,
        k1_derived_dims,
        char_subspaces,
        bucket_key,
    }
}

// ----------------------------------------------------------------------------
// Independent Full-Algebra GL(127, F_2) Certificate Verifier
// ----------------------------------------------------------------------------

fn verify_gl127_certificate(alg_a: &BitLie128, alg_b: &BitLie128, cols: &[u128; D]) -> (usize, usize) {
    let rk = gf2_rank(cols);
    let mut errs = 0usize;
    for i in 0..D {
        for j in (i + 1)..D {
            let lhs = apply_cols(cols, alg_a.bracket[i][j]);
            let rhs = bracket_vec(alg_b, cols[i], cols[j]);
            if lhs != rhs {
                errs += 1;
            }
        }
    }
    (rk, errs)
}

// ----------------------------------------------------------------------------
// Online RREF Homomorphism Propagation Engine (GL(127, F_2))
// ----------------------------------------------------------------------------

fn invert_gl127(cols: &[u128; D]) -> Option<[u128; D]> {
    let mut rref: Vec<(usize, u128, u128)> = Vec::with_capacity(D);
    for j in 0..D {
        let mut u = cols[j] & MASK127;
        let mut w = 1u128 << j;
        for &(pb, dv, iv) in &rref {
            if (u >> pb) & 1 != 0 {
                u ^= dv;
                w ^= iv;
            }
        }
        if u == 0 {
            return None;
        }
        let pb = u.trailing_zeros() as usize;
        for &mut (_, ref mut dv, ref mut iv) in &mut rref {
            if (*dv >> pb) & 1 != 0 {
                *dv ^= u;
                *iv ^= w;
            }
        }
        rref.push((pb, u, w));
    }
    let mut inv = [0u128; D];
    for &(pb, dv, iv) in &rref {
        if dv != (1u128 << pb) {
            return None;
        }
        inv[pb] = iv;
    }
    Some(inv)
}

fn propagate_homomorphism(
    alg_a: &BitLie128,
    alg_b: &BitLie128,
    seeds: &[(u128, u128)],
) -> Option<[u128; D]> {
    let mut rref: Vec<(usize, u128, u128)> = Vec::with_capacity(D);
    let mut known: Vec<(u128, u128)> = Vec::with_capacity(D);
    let mut queue: VecDeque<(u128, u128)> = VecDeque::new();

    for &(u, w) in seeds {
        queue.push_back((u & MASK127, w & MASK127));
    }

    while let Some((orig_u, orig_w)) = queue.pop_front() {
        let mut u = orig_u;
        let mut w = orig_w;
        for &(pb, dv, iv) in &rref {
            if (u >> pb) & 1 != 0 {
                u ^= dv;
                w ^= iv;
            }
        }
        if u == 0 {
            if w != 0 {
                return None;
            }
            continue;
        }
        if w == 0 {
            return None;
        }
        let pb = u.trailing_zeros() as usize;
        for &mut (_, ref mut dv, ref mut iv) in &mut rref {
            if (*dv >> pb) & 1 != 0 {
                *dv ^= u;
                *iv ^= w;
            }
        }
        rref.push((pb, u, w));
        known.push((orig_u, orig_w));

        let idx_new = known.len() - 1;
        for k in 0..idx_new {
            let (uk, wk) = known[k];
            let bu = bracket_vec(alg_a, orig_u, uk);
            let bw = bracket_vec(alg_b, orig_w, wk);
            if bu == 0 {
                if bw != 0 {
                    return None;
                }
            } else {
                if bw == 0 {
                    return None;
                }
                queue.push_back((bu, bw));
            }
        }
    }

    if rref.len() != D {
        return None;
    }

    let mut cols = [0u128; D];
    for &(pb, dv, iv) in &rref {
        if dv != (1u128 << pb) {
            return None;
        }
        cols[pb] = iv;
    }
    Some(cols)
}

fn generated_subalgebra_dim(alg: &BitLie128, gens: &[u128]) -> usize {
    let mut rref: Vec<(usize, u128)> = Vec::new();
    let mut known: Vec<u128> = Vec::new();
    let mut queue: VecDeque<u128> = gens.iter().map(|&g| g & MASK127).collect();
    while let Some(orig) = queue.pop_front() {
        let mut u = orig;
        for &(pb, dv) in &rref {
            if (u >> pb) & 1 != 0 {
                u ^= dv;
            }
        }
        if u == 0 {
            continue;
        }
        let pb = u.trailing_zeros() as usize;
        rref.push((pb, u));
        known.push(orig);
        let idx = known.len() - 1;
        for k in 0..idx {
            let bu = bracket_vec(alg, orig, known[k]);
            if bu != 0 {
                queue.push_back(bu);
            }
        }
    }
    rref.len()
}

fn enumerate_subspace(basis: &[u128]) -> Vec<u128> {
    let k = basis.len();
    assert!(k <= 12, "Refusing to enumerate subspace of dim > 12");
    let mut out = Vec::with_capacity((1usize << k) - 1);
    for mask in 1usize..(1usize << k) {
        let mut v = 0u128;
        for i in 0..k {
            if (mask >> i) & 1 != 0 {
                v ^= basis[i];
            }
        }
        out.push(v);
    }
    out
}

fn find_gl127_isomorphism(
    alg_a: &BitLie128,
    prof_a: &AuthProfile,
    alg_b: &BitLie128,
    prof_b: &AuthProfile,
) -> Option<(String, [u128; D])> {
    let basis_sig = |alg: &BitLie128| -> Vec<(usize, usize, usize)> {
        (0..D)
            .map(|i| {
                let m = Mat127::from_ad(alg, i);
                let rk1 = gf2_rank(&m.cols);
                let m2 = m.square();
                let rk2 = gf2_rank(&m2.cols);
                let m4 = m2.square();
                let rk4 = gf2_rank(&m4.cols);
                (rk1, rk2, rk4)
            })
            .collect()
    };

    let sig_a = basis_sig(alg_a);
    let sig_b = basis_sig(alg_b);

    let mut map_a: BTreeMap<(usize, usize, usize), Vec<usize>> = BTreeMap::new();
    let mut map_b: BTreeMap<(usize, usize, usize), Vec<usize>> = BTreeMap::new();
    for i in 0..D {
        map_a.entry(sig_a[i]).or_default().push(i);
        map_b.entry(sig_b[i]).or_default().push(i);
    }

    if map_a.len() == map_b.len() {
        let mut small_keys: Vec<(usize, (usize, usize, usize))> = map_a
            .iter()
            .filter_map(|(k, va)| {
                map_b.get(k).and_then(|vb| {
                    if va.len() == vb.len() && va.len() <= 16 {
                        Some((va.len(), *k))
                    } else {
                        None
                    }
                })
            })
            .collect();
        small_keys.sort_unstable();

        for p1 in 0..small_keys.len().min(6) {
            let k1 = small_keys[p1].1;
            let u1 = 1u128 << map_a[&k1][0];
            let cand_w1: Vec<u128> = map_b[&k1].iter().map(|&i| 1u128 << i).collect();
            for p2 in p1..small_keys.len().min(8) {
                let k2 = small_keys[p2].1;
                let a2_idx = if p1 == p2 {
                    if map_a[&k2].len() < 2 {
                        continue;
                    }
                    map_a[&k2][1]
                } else {
                    map_a[&k2][0]
                };
                let u2 = 1u128 << a2_idx;
                if generated_subalgebra_dim(alg_a, &[u1, u2]) != D {
                    continue;
                }
                let cand_w2: Vec<u128> = map_b[&k2].iter().map(|&i| 1u128 << i).collect();
                let pairs: Vec<(u128, u128)> = cand_w1
                    .iter()
                    .flat_map(|&w1| cand_w2.iter().map(move |&w2| (w1, w2)))
                    .filter(|&(w1, w2)| w1 != w2)
                    .collect();
                if let Some(cols) = pairs.par_iter().find_map_any(|&(w1, w2)| {
                    let c = propagate_homomorphism(alg_a, alg_b, &[(u1, w1), (u2, w2)])?;
                    let (rk, errs) = verify_gl127_certificate(alg_a, alg_b, &c);
                    if rk == D && errs == 0 {
                        Some(c)
                    } else {
                        None
                    }
                }) {
                    return Some(("TIER1_S127_BASIS_2GEN".to_string(), cols));
                }
            }
        }
    }

    let mut sub_a: BTreeMap<&str, &[u128]> = BTreeMap::new();
    let mut sub_b: BTreeMap<&str, &[u128]> = BTreeMap::new();
    for (nm, b) in &prof_a.char_subspaces {
        sub_a.insert(nm.as_str(), b.as_slice());
    }
    for (nm, b) in &prof_b.char_subspaces {
        sub_b.insert(nm.as_str(), b.as_slice());
    }

    let mut small_subs: Vec<(usize, &str)> = sub_a
        .iter()
        .filter_map(|(&nm, ba)| {
            sub_b.get(nm).and_then(|bb| {
                if ba.len() == bb.len() && !ba.is_empty() && ba.len() <= 8 {
                    Some((ba.len(), nm))
                } else {
                    None
                }
            })
        })
        .collect();
    small_subs.sort_unstable();

    let mut high_rk_a: Vec<(usize, usize)> = (0..D).map(|i| (sig_a[i].0, i)).collect();
    high_rk_a.sort_unstable_by(|x, y| y.0.cmp(&x.0));
    let mut high_rk_b: Vec<(usize, usize)> = (0..D).map(|i| (sig_b[i].0, i)).collect();
    high_rk_b.sort_unstable_by(|x, y| y.0.cmp(&x.0));

    // Tier 2A: All 127 basis vectors of B for u2
    let all_basis_b: Vec<u128> = high_rk_b.iter().map(|&(_, idx)| 1u128 << idx).collect();

    for &(_, sname) in small_subs.iter().take(5) {
        let ba = sub_a[sname];
        let bb = sub_b[sname];
        let u1 = ba[0];
        let cand_w1 = enumerate_subspace(bb);

        for &(_, idx_a) in high_rk_a.iter().take(24) {
            let u2 = 1u128 << idx_a;
            if generated_subalgebra_dim(alg_a, &[u1, u2]) != D {
                continue;
            }
            let pairs: Vec<(u128, u128)> = cand_w1
                .iter()
                .flat_map(|&w1| all_basis_b.iter().map(move |&w2| (w1, w2)))
                .filter(|&(w1, w2)| w1 != w2)
                .collect();

            if let Some(cols) = pairs.par_iter().find_map_any(|&(w1, w2)| {
                let c = propagate_homomorphism(alg_a, alg_b, &[(u1, w1), (u2, w2)])?;
                let (rk, errs) = verify_gl127_certificate(alg_a, alg_b, &c);
                if rk == D && errs == 0 {
                    Some(c)
                } else {
                    None
                }
            }) {
                return Some((format!("TIER2A_CHARSUB_{}_ALL127", sname), cols));
            }
        }
    }

    // Tier 2B: Non-monomial GL(127, F_2) shifts w2 = e_j ^ c (c in small char subspace)
    if let Some(&(_, s1_name)) = small_subs.first() {
        let ba1 = sub_a[s1_name];
        let bb1 = sub_b[s1_name];
        if ba1.len() <= 3 {
            let u1 = ba1[0];
            let cand_w1 = enumerate_subspace(bb1);
            let mut shift_pool: Vec<u128> = vec![0u128];
            for &(sdim, sn) in &small_subs {
                if sdim <= 4 {
                    shift_pool.extend(enumerate_subspace(sub_b[sn]));
                }
            }
            shift_pool.sort_unstable();
            shift_pool.dedup();
            if shift_pool.len() > 64 {
                shift_pool.truncate(64);
            }

            let mut shifted_b: Vec<u128> = Vec::with_capacity(24 * shift_pool.len());
            for &(_, idx_b) in high_rk_b.iter().take(24) {
                let eb = 1u128 << idx_b;
                for &sh in &shift_pool {
                    shifted_b.push(eb ^ sh);
                }
            }
            shifted_b.sort_unstable();
            shifted_b.dedup();

            for &(_, idx_a) in high_rk_a.iter().take(12) {
                let u2 = 1u128 << idx_a;
                if generated_subalgebra_dim(alg_a, &[u1, u2]) != D {
                    continue;
                }
                let pairs: Vec<(u128, u128)> = cand_w1
                    .iter()
                    .flat_map(|&w1| shifted_b.iter().map(move |&w2| (w1, w2)))
                    .filter(|&(w1, w2)| w1 != w2)
                    .collect();

                if let Some(cols) = pairs.par_iter().find_map_any(|&(w1, w2)| {
                    let c = propagate_homomorphism(alg_a, alg_b, &[(u1, w1), (u2, w2)])?;
                    let (rk, errs) = verify_gl127_certificate(alg_a, alg_b, &c);
                    if rk == D && errs == 0 {
                        Some(c)
                    } else {
                        None
                    }
                }) {
                    return Some((format!("TIER2B_SHIFTED_{}_2GEN", s1_name), cols));
                }
            }
        }
    }

    // Tier 2C: 3-Generator propagation {u1 in Z(K1^0), u2, u3 in top-rank basis vecs}
    // Essential for 2-variable Hamiltonian H(2;(m1,m2);Phi1)' where codim(K1) = 2.
    if let Some(&(_, s1_name)) = small_subs.first() {
        let ba1 = sub_a[s1_name];
        let bb1 = sub_b[s1_name];
        if ba1.len() <= 2 {
            let u1 = ba1[0];
            let cand_w1 = enumerate_subspace(bb1);
            let top_a: Vec<u128> = high_rk_a.iter().take(10).map(|&(_, i)| 1u128 << i).collect();
            let top_b: Vec<u128> = high_rk_b.iter().take(16).map(|&(_, i)| 1u128 << i).collect();

            for i in 0..top_a.len() {
                for j in (i + 1)..top_a.len() {
                    let u2 = top_a[i];
                    let u3 = top_a[j];
                    if generated_subalgebra_dim(alg_a, &[u1, u2, u3]) != D {
                        continue;
                    }
                    let mut triples: Vec<(u128, u128, u128)> = Vec::new();
                    for &w1 in &cand_w1 {
                        for &w2 in &top_b {
                            if w2 == w1 {
                                continue;
                            }
                            for &w3 in &top_b {
                                if w3 != w1 && w3 != w2 {
                                    triples.push((w1, w2, w3));
                                }
                            }
                        }
                    }

                    if let Some(cols) = triples.par_iter().find_map_any(|&(w1, w2, w3)| {
                        let c = propagate_homomorphism(alg_a, alg_b, &[(u1, w1), (u2, w2), (u3, w3)])?;
                        let (rk, errs) = verify_gl127_certificate(alg_a, alg_b, &c);
                        if rk == D && errs == 0 {
                            Some(c)
                        } else {
                            None
                        }
                    }) {
                        return Some((format!("TIER2C_3GEN_{}", s1_name), cols));
                    }
                }
            }
        }
    }

    // Tier 2D: Non-monomial weight-2 basis-sum candidates for 3-generator propagation
    // In BiW deformations of H2(m1, m2), stepping derivations pick up a cocycle correction
    // w = e_i ^ e_j outside K1 while preserving (rank(ad), rank(ad^2), rank(ad^4)).
    if let Some(&(_, s1_name)) = small_subs.first() {
        let ba1 = sub_a[s1_name];
        let bb1 = sub_b[s1_name];
        if ba1.len() == 1 {
            let u1 = ba1[0];
            let w1 = bb1[0];
            // Pick minimal-rank-preserved 2 generators outside K1 in A (from top-6 ad-rank basis vecs)
            let top_a: Vec<usize> = high_rk_a.iter().take(8).map(|&(_, i)| i).collect();
            let top_b_idx: Vec<usize> = high_rk_b.iter().take(20).map(|&(_, i)| i).collect();

            // Precompute weight-1 and weight-2 candidates in B grouped by (rk1, rk2)
            let mut b_by_rk: BTreeMap<(usize, usize), Vec<u128>> = BTreeMap::new();
            for &bi in &top_b_idx {
                let v1 = 1u128 << bi;
                b_by_rk.entry((sig_b[bi].0, sig_b[bi].1)).or_default().push(v1);
            }
            // Weight-2: top-8 basis vecs XOR any of the 127 basis vecs
            let wt2_cands: Vec<(usize, usize, u128)> = top_b_idx
                .iter()
                .take(8)
                .flat_map(|&bi| (0..D).filter(move |&bj| bj != bi).map(move |bj| (1u128 << bi) ^ (1u128 << bj)))
                .collect::<Vec<u128>>()
                .into_par_iter()
                .map(|v| {
                    let mut cols = [0u128; D];
                    for j in 0..D {
                        cols[j] = bracket_vec(alg_b, v, 1u128 << j);
                    }
                    let m1 = Mat127 { cols };
                    let r1 = gf2_rank(&m1.cols);
                    let m2 = m1.square();
                    let r2 = gf2_rank(&m2.cols);
                    (r1, r2, v)
                })
                .collect();
            for (r1, r2, v) in wt2_cands {
                let entry = b_by_rk.entry((r1, r2)).or_default();
                if entry.len() < 48 {
                    entry.push(v);
                }
            }

            for ii in 0..top_a.len() {
                for jj in (ii + 1)..top_a.len() {
                    let ia = top_a[ii];
                    let ja = top_a[jj];
                    let u2 = 1u128 << ia;
                    let u3 = 1u128 << ja;
                    if generated_subalgebra_dim(alg_a, &[u1, u2, u3]) != D {
                        continue;
                    }
                    let c2 = match b_by_rk.get(&(sig_a[ia].0, sig_a[ia].1)) {
                        Some(v) => v,
                        None => continue,
                    };
                    let c3 = match b_by_rk.get(&(sig_a[ja].0, sig_a[ja].1)) {
                        Some(v) => v,
                        None => continue,
                    };
                    let mut pairs: Vec<(u128, u128)> = Vec::with_capacity(c2.len() * c3.len());
                    for &w2 in c2 {
                        for &w3 in c3 {
                            if w2 != w3 && w2 != w1 && w3 != w1 {
                                pairs.push((w2, w3));
                            }
                        }
                    }
                    if let Some(cols) = pairs.par_iter().find_map_any(|&(w2, w3)| {
                        let c = propagate_homomorphism(alg_a, alg_b, &[(u1, w1), (u2, w2), (u3, w3)])?;
                        let (rk, errs) = verify_gl127_certificate(alg_a, alg_b, &c);
                        if rk == D && errs == 0 {
                            Some(c)
                        } else {
                            None
                        }
                    }) {
                        return Some((format!("TIER2D_WT2_COSET_{}", s1_name), cols));
                    }
                }
            }
        }
    }
    None
}

// ----------------------------------------------------------------------------
// Atomic 7-Bit ASCII File Persistence (Red-Team I/O Hardening)
// ----------------------------------------------------------------------------

fn write_ascii_atomic(path: &str, content: &str) -> io::Result<()> {
    if !content.is_ascii() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("Non-ASCII byte detected in output for {}", path),
        ));
    }
    let tmp = format!("{}.tmp.{}", path, std::process::id());
    {
        let mut f = File::create(&tmp)?;
        f.write_all(content.as_bytes())?;
        f.sync_all()?;
    }
    fs::rename(&tmp, path)?;
    if let Some(parent) = Path::new(path).parent() {
        if let Ok(dir) = File::open(parent) {
            let _ = dir.sync_all();
        }
    }
    Ok(())
}

fn append_quarantine(path: &str, line: &str) -> io::Result<()> {
    let mut f = OpenOptions::new().create(true).append(true).open(path)?;
    f.write_all(line.as_bytes())?;
    f.write_all(b"\n")?;
    f.sync_all()?;
    Ok(())
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_ascii() => out.push(c),
            _ => out.push('?'),
        }
    }
    out
}

// ----------------------------------------------------------------------------
// Main Entrypoint: --prove-theorem-e-d127
// ----------------------------------------------------------------------------

pub fn run_theorem_e_d127_prover() -> io::Result<()> {
    let t0 = Instant::now();
    println!("========================================================================");
    println!("[Theorem E d=127] Native BitLie128 Out2_Abelian & GL(127, F_2) Prover");
    println!("========================================================================");

    let mut algebras: Vec<BitLie128> = Vec::new();
    algebras.push(build_zassenhaus_w1(7));
    algebras.push(build_asymmetric_fano_d127().0);
    algebras.push(build_contact_k3(1, 1, 5));
    algebras.push(build_contact_k3(1, 2, 4));
    algebras.push(build_contact_k3(1, 3, 3));
    algebras.push(build_contact_k3(2, 2, 3));
    algebras.push(build_contact_k5(1, 1, 1, 1, 3));
    algebras.push(build_contact_k5(1, 1, 1, 2, 2));
    for alg in build_stage12f_d127_discoveries() {
        if alg.dim == D {
            algebras.push(alg);
        }
    }
    println!("[Stage 1] Loaded {} authentic native BitLie128 d=127 algebras.", algebras.len());

    let quarantine_path = "discoveries/theorem_e_d127_quarantine.jsonl";
    let mut valid_algs: Vec<BitLie128> = Vec::new();
    let mut profiles: Vec<AuthProfile> = Vec::new();

    for alg in algebras {
        let prof = compute_auth_profile(&alg);
        if !prof.is_alternating || !prof.is_symmetric || prof.jacobi_violations != 0 || prof.center_dim != 0 || prof.derived_dim != D {
            let qline = format!(
                "{{\"name\":\"{}\",\"alt\":{},\"sym\":{},\"jac_viol\":{},\"center\":{},\"derived\":{}}}",
                json_escape(&prof.name),
                prof.is_alternating,
                prof.is_symmetric,
                prof.jacobi_violations,
                prof.center_dim,
                prof.derived_dim
            );
            append_quarantine(quarantine_path, &qline)?;
            println!("  [QUARANTINE] {} (jac_viol={}, center={}, derived={})", prof.name, prof.jacobi_violations, prof.center_dim, prof.derived_dim);
            continue;
        }
        println!(
            "  [OK] {:<38} | 2cl={:<3} Out2Ab={:<5} frob={:?} K1_der={:?}",
            prof.name, prof.two_closure_dim, prof.out2_abelian, prof.frob_dims, prof.k1_derived_dims
        );
        valid_algs.push(alg);
        profiles.push(prof);
    }

    // Mandatory Randomized Self-Isomorphism Gate on W(1;7_prime)_d127
    {
        let w = &valid_algs[0];
        let pw = &profiles[0];
        let mut perm = [0usize; D];
        for i in 0..D {
            perm[i] = (i * 37 + 19) % D;
        }
        let mut inv_perm = [0usize; D];
        for i in 0..D {
            inv_perm[perm[i]] = i;
        }
        let mut conj_br = vec![vec![0u128; D]; D];
        for i in 0..D {
            for j in 0..D {
                let mut m = w.bracket[inv_perm[i]][inv_perm[j]];
                let mut out = 0u128;
                while m != 0 {
                    let k = m.trailing_zeros() as usize;
                    m &= m - 1;
                    out |= 1u128 << perm[k];
                }
                conj_br[i][j] = out;
            }
        }
        let w_conj = BitLie128 {
            name: "SELF_GATE_CONJ_W1_7".to_string(),
            family: w.family.clone(),
            dim: D,
            bracket: conj_br,
        };
        let p_conj = compute_auth_profile(&w_conj);
        let (method, cols) = find_gl127_isomorphism(w, pw, &w_conj, &p_conj).ok_or_else(|| {
            io::Error::new(io::ErrorKind::Other, "MANDATORY SELF-ISOMORPHISM GATE FAILED")
        })?;
        let (rk, errs) = verify_gl127_certificate(w, &w_conj, &cols);
        if rk != D || errs != 0 {
            return Err(io::Error::new(
                io::ErrorKind::Other,
                format!("SELF-GATE VERIFY FAILED: rk={}, errs={}", rk, errs),
            ));
        }
        println!(
            "\n[SELF-GATE PASS] W(1;7_prime)_d127 ~= affine_perm(37*i+19) via {} (rank={}, bracket_errors={}/8001)",
            method, rk, errs
        );
    }

    let mut buckets: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, prof) in profiles.iter().enumerate() {
        buckets.entry(prof.bucket_key.clone()).or_default().push(idx);
    }

    println!("\n=== AUTHENTIC d=127 CHARACTERISTIC BUCKETS: {} ===", buckets.len());
    let mut certified_witnesses: Vec<(String, String, String, usize, usize, [u128; D])> = Vec::new();
    let mut unresolved_pairs: Vec<(String, String)> = Vec::new();
    let mut orbit_reps: Vec<String> = Vec::new();

    for (bkey, raw_idxs) in &buckets {
        let mut idxs = raw_idxs.clone();
        idxs.sort_by_key(|&i| {
            let nm = &profiles[i].name;
            let prio = if nm.starts_with("W(1;") {
                0usize
            } else if nm.starts_with("Simple_H2(") {
                1usize
            } else {
                2usize
            };
            (prio, i)
        });
        println!("\n[BUCKET size={}] {}", idxs.len(), bkey);
        let mut reps: Vec<usize> = Vec::new();
        for &idx in &idxs {
            let mut collapsed = false;
            for &rep_idx in &reps {
                let found = find_gl127_isomorphism(
                    &valid_algs[idx],
                    &profiles[idx],
                    &valid_algs[rep_idx],
                    &profiles[rep_idx],
                )
                .or_else(|| {
                    let (m, rev_cols) = find_gl127_isomorphism(
                        &valid_algs[rep_idx],
                        &profiles[rep_idx],
                        &valid_algs[idx],
                        &profiles[idx],
                    )?;
                    let inv_cols = invert_gl127(&rev_cols)?;
                    Some((format!("{}_INV", m), inv_cols))
                });
                if let Some((method, cols)) = found {
                    let (rk, errs) = verify_gl127_certificate(&valid_algs[idx], &valid_algs[rep_idx], &cols);
                    assert!(rk == D && errs == 0, "Independent verifier rejected witness!");
                    println!(
                        "  [COLLAPSE] {} ~= {} via {} (rank=127, errs=0/8001)",
                        profiles[idx].name, profiles[rep_idx].name, method
                    );
                    certified_witnesses.push((
                        profiles[idx].name.clone(),
                        profiles[rep_idx].name.clone(),
                        method,
                        rk,
                        errs,
                        cols,
                    ));
                    collapsed = true;
                    break;
                } else {
                    unresolved_pairs.push((profiles[idx].name.clone(), profiles[rep_idx].name.clone()));
                }
            }
            if !collapsed {
                println!("  [REP]      {}", profiles[idx].name);
                reps.push(idx);
                orbit_reps.push(profiles[idx].name.clone());
            }
        }
    }

    let elapsed = t0.elapsed().as_secs_f64();
    let mut js = String::new();
    let _ = writeln!(js, "{{");
    let _ = writeln!(js, "  \"theorem\": \"Theorem E (d=127 Authentic BitLie128 GL(127, F_2) Certification)\",");
    let _ = writeln!(js, "  \"dim\": 127,");
    let _ = writeln!(js, "  \"jacobi_triples_verified_per_algebra\": 333375,");
    let _ = writeln!(js, "  \"bracket_equations_verified_per_witness\": 8001,");
    let _ = writeln!(js, "  \"scalar_f2_equations_verified_per_witness\": 1016127,");
    let _ = writeln!(js, "  \"algebras_evaluated\": {},", valid_algs.len());
    let _ = writeln!(js, "  \"characteristic_buckets\": {},", buckets.len());
    let _ = writeln!(js, "  \"certified_gl127_collapses\": {},", certified_witnesses.len());
    let _ = writeln!(js, "  \"unresolved_same_bucket_pairs\": {},", unresolved_pairs.len());
    let _ = writeln!(js, "  \"elapsed_sec\": {:.3},", elapsed);
    let _ = writeln!(js, "  \"witnesses\": [");
    for (wi, (src, dst, method, rk, errs, cols)) in certified_witnesses.iter().enumerate() {
        let comma = if wi + 1 < certified_witnesses.len() { "," } else { "" };
        let col_hex: Vec<String> = cols.iter().map(|c| format!("\"0x{:032x}\"", c)).collect();
        let _ = writeln!(
            js,
            "    {{\"source\":\"{}\",\"target\":\"{}\",\"method\":\"{}\",\"rank\":{},\"bracket_errors\":{},\"cols_hex\":[{}]}}{}",
            json_escape(src),
            json_escape(dst),
            json_escape(method),
            rk,
            errs,
            col_hex.join(","),
            comma
        );
    }
    let _ = writeln!(js, "  ],");
    let _ = writeln!(js, "  \"unresolved_pairs\": [");
    for (ui, (a, b)) in unresolved_pairs.iter().enumerate() {
        let comma = if ui + 1 < unresolved_pairs.len() { "," } else { "" };
        let _ = writeln!(js, "    [\"{}\",\"{}\"]{}", json_escape(a), json_escape(b), comma);
    }
    let _ = writeln!(js, "  ]");
    let _ = writeln!(js, "}}");
    write_ascii_atomic("discoveries/certified_theorem_e_d127.json", &js)?;

    let mut md = String::new();
    let _ = writeln!(md, "# Certified Theorem E (d=127 Native BitLie128 Audit)");
    let _ = writeln!(md, "");
    let _ = writeln!(md, "- Algebras evaluated: {}", valid_algs.len());
    let _ = writeln!(md, "- Characteristic buckets: {}", buckets.len());
    let _ = writeln!(md, "- Certified GL(127, F_2) collapses: {} (rank=127, 0/8001 bracket errors each)", certified_witnesses.len());
    let _ = writeln!(md, "- Unresolved same-bucket pairs: {}", unresolved_pairs.len());
    let _ = writeln!(md, "- Elapsed: {:.3} s", elapsed);
    let _ = writeln!(md, "");
    let _ = writeln!(md, "## Certified GL(127, F_2) Collapses");
    for (src, dst, method, rk, errs, _) in &certified_witnesses {
        let _ = writeln!(md, "- `{}` ~= `{}` via `{}` (rank={}, errs={}/8001)", src, dst, method, rk, errs);
    }
    if !unresolved_pairs.is_empty() {
        let _ = writeln!(md, "");
        let _ = writeln!(md, "## Unresolved Same-Bucket Pairs (Need Deeper Tier-3 Solver)");
        for (a, b) in &unresolved_pairs {
            let _ = writeln!(md, "- `{}` vs `{}`", a, b);
        }
    }
    write_ascii_atomic("discoveries/CERTIFIED_THEOREM_E_d127.md", &md)?;

    println!("\n========================================================================");
    println!(
        "[DONE] Theorem E d=127 complete in {:.3}s | Collapses={} | Unresolved={} | Reps={}",
        elapsed,
        certified_witnesses.len(),
        unresolved_pairs.len(),
        orbit_reps.len()
    );
    println!("  Wrote: discoveries/certified_theorem_e_d127.json");
    println!("  Wrote: discoveries/CERTIFIED_THEOREM_E_d127.md");
    println!("========================================================================");
    Ok(())
}


// ============================================================================
// Theorem E2 (d=127): Cross-Family Stage 13 & Stage 16B GL(127, F_2) Prover
// Certifies Lebedev_PureOrth, WittCarry_Split, Fano_H4, PG32_H5, Alt_H6_Kap2,
// Skryabin_TypeII_Vol_H2, and Skryabin_H4/H6 TypeI/II collisions natively.
// ============================================================================

fn bv128_table_to_bitlie(name: &str, family: &str, tab: &[crate::carrydiag_normal_form_audit::Bv128]) -> BitLie128 {
    let mut br = vec![vec![0u128; D]; D];
    for i in 0..D {
        for j in 0..D {
            br[i][j] = tab[i * D + j].to_u128() & MASK127;
        }
    }
    BitLie128 {
        name: name.to_string(),
        family: family.to_string(),
        dim: D,
        bracket: br,
    }
}

fn dgrid_to_bitlie(alg: &crate::dgrid_arbitrary_dim::DGridLieAlgebra, name: &str, family: &str) -> BitLie128 {
    let mut br = vec![vec![0u128; D]; D];
    for i in 0..D {
        for j in 0..D {
            let v = &alg.br[i][j];
            let lo = v.words.get(0).copied().unwrap_or(0) as u128;
            let hi = v.words.get(1).copied().unwrap_or(0) as u128;
            br[i][j] = (lo | (hi << 64)) & MASK127;
        }
    }
    BitLie128 {
        name: name.to_string(),
        family: family.to_string(),
        dim: D,
        bracket: br,
    }
}

fn compact_to_bitlie(alg: &crate::carry_cocycle_stacking::CompactLieAlgebra) -> BitLie128 {
    let mut br = vec![vec![0u128; D]; D];
    for i in 0..D {
        for j in 0..D {
            let v = &alg.table[i * D + j];
            let lo = v.words[0] as u128;
            let hi = v.words[1] as u128;
            br[i][j] = (lo | (hi << 64)) & MASK127;
        }
    }
    BitLie128 {
        name: alg.name.clone(),
        family: alg.family.clone(),
        dim: D,
        bracket: br,
    }
}

fn try_identity_and_s7_bitperms(a: &BitLie128, b: &BitLie128) -> Option<(String, [u128; D])> {
    // 1. Direct identity map cols[i] = 1 << i
    let mut id_cols = [0u128; D];
    for i in 0..D {
        id_cols[i] = 1u128 << i;
    }
    let (rk, errs) = verify_gl127_certificate(a, b, &id_cols);
    if rk == D && errs == 0 {
        return Some(("TIER0_EXACT_IDENTITY".to_string(), id_cols));
    }

    // 2. All 7! = 5,040 bit-coordinate permutations on 1..=127 (both 0-indexed as a-1 and reversed 126-(a-1))
    let mut perms: Vec<[usize; 7]> = Vec::with_capacity(5040);
    fn gen_perms(cur: &mut [usize; 7], k: usize, out: &mut Vec<[usize; 7]>) {
        if k == 7 {
            out.push(*cur);
            return;
        }
        for i in k..7 {
            cur.swap(k, i);
            gen_perms(cur, k + 1, out);
            cur.swap(k, i);
        }
    }
    let mut init = [0, 1, 2, 3, 4, 5, 6];
    gen_perms(&mut init, 0, &mut perms);

    // Parallel check across all 5,040 bit permutations x 4 indexing conventions (normal/reversed on A/B)
    perms.par_iter().find_map_any(|p| {
        for &(rev_a, rev_b) in &[(false, false), (true, false), (false, true), (true, true)] {
            let mut cols = [0u128; D];
            for i in 0..D {
                let ma = if rev_a { D - i } else { i + 1 }; // 1..=127
                let mut mb = 0usize;
                for bit in 0..7 {
                    if (ma >> bit) & 1 != 0 {
                        mb |= 1usize << p[bit];
                    }
                }
                let j = if rev_b { D - mb } else { mb - 1 };
                cols[i] = 1u128 << j;
            }
            // Fast 32-bracket prefilter before full 8,001-bracket verification
            let mut ok = true;
            for i in 0..8 {
                for j in (i + 1)..12 {
                    if apply_cols(&cols, a.bracket[i][j]) != bracket_vec(b, cols[i], cols[j]) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if ok {
                let (rk, errs) = verify_gl127_certificate(a, b, &cols);
                if rk == D && errs == 0 {
                    return Some((format!("TIER0_S7_BITPERM_rev({},{})", rev_a, rev_b), cols));
                }
            }
        }
        None
    })
}

fn solve_and_certify_pair(
    a: &BitLie128,
    pa: &AuthProfile,
    b: &BitLie128,
    pb: &AuthProfile,
) -> Option<(String, [u128; D])> {
    if let Some((m, cols)) = try_identity_and_s7_bitperms(a, b) {
        return Some((m, cols));
    }
    if let Some((m, cols)) = find_gl127_isomorphism(a, pa, b, pb) {
        return Some((m, cols));
    }
    if let Some((m, rev_cols)) = find_gl127_isomorphism(b, pb, a, pa) {
        if let Some(inv_cols) = invert_gl127(&rev_cols) {
            return Some((format!("{}_INV", m), inv_cols));
        }
    }
    // Tier 3 fallback for higher-codimension K1 (e.g. I3/I4/I5/H6):
    // Try 3-generator basis-rank-matched S_127 propagation using top-12 smallest basis-rank buckets.
    let basis_sig = |alg: &BitLie128| -> Vec<(usize, usize, usize)> {
        (0..D)
            .map(|i| {
                let m = Mat127::from_ad(alg, i);
                let r1 = gf2_rank(&m.cols);
                let m2 = m.square();
                let r2 = gf2_rank(&m2.cols);
                let m4 = m2.square();
                let r4 = gf2_rank(&m4.cols);
                (r1, r2, r4)
            })
            .collect()
    };
    let sa = basis_sig(a);
    let sb = basis_sig(b);
    let mut ma: BTreeMap<(usize, usize, usize), Vec<usize>> = BTreeMap::new();
    let mut mb: BTreeMap<(usize, usize, usize), Vec<usize>> = BTreeMap::new();
    for i in 0..D {
        ma.entry(sa[i]).or_default().push(i);
        mb.entry(sb[i]).or_default().push(i);
    }
    if ma.len() == mb.len() {
        let mut keys: Vec<(usize, (usize, usize, usize))> = ma
            .iter()
            .filter_map(|(k, va)| {
                mb.get(k).and_then(|vb| {
                    if va.len() == vb.len() && va.len() <= 14 {
                        Some((va.len(), *k))
                    } else {
                        None
                    }
                })
            })
            .collect();
        keys.sort_unstable();
        // Pick up to 3 distinct small buckets forming a 3-generator set of A
        for p1 in 0..keys.len().min(6) {
            let k1 = keys[p1].1;
            let u1 = 1u128 << ma[&k1][0];
            let cw1: Vec<u128> = mb[&k1].iter().map(|&i| 1u128 << i).collect();
            for p2 in (p1 + 1)..keys.len().min(8) {
                let k2 = keys[p2].1;
                let u2 = 1u128 << ma[&k2][0];
                let cw2: Vec<u128> = mb[&k2].iter().map(|&i| 1u128 << i).collect();
                for p3 in (p2 + 1)..keys.len().min(10) {
                    let k3 = keys[p3].1;
                    let u3 = 1u128 << ma[&k3][0];
                    if generated_subalgebra_dim(a, &[u1, u2, u3]) != D {
                        continue;
                    }
                    let cw3: Vec<u128> = mb[&k3].iter().map(|&i| 1u128 << i).collect();
                    let mut triples: Vec<(u128, u128, u128)> = Vec::new();
                    for &w1 in &cw1 {
                        for &w2 in &cw2 {
                            for &w3 in &cw3 {
                                triples.push((w1, w2, w3));
                            }
                        }
                    }
                    if triples.len() > 8000 {
                        continue;
                    }
                    if let Some(cols) = triples.par_iter().find_map_any(|&(w1, w2, w3)| {
                        let c = propagate_homomorphism(a, b, &[(u1, w1), (u2, w2), (u3, w3)])?;
                        let (rk, errs) = verify_gl127_certificate(a, b, &c);
                        if rk == D && errs == 0 {
                            Some(c)
                        } else {
                            None
                        }
                    }) {
                        return Some(("TIER3_S127_3GEN_SMALLBUCKETS".to_string(), cols));
                    }
                }
            }
        }
    }
    None
}

pub fn run_theorem_e2_d127_prover() -> io::Result<()> {
    use crate::carry_cocycle_stacking::build_stage13_simple_candidates;
    use crate::carrydiag_normal_form_audit::{build_carrydiag, build_poisson_terms, solve_skryabin_alternating};
    use crate::dgrid_arbitrary_dim::DGridLieAlgebra;

    let t0 = Instant::now();
    println!("========================================================================");
    println!("[Theorem E2 d=127] Cross-Family Stage 13 & 16B GL(127, F_2) Prover");
    println!("========================================================================");

    let mut algebras: Vec<BitLie128> = Vec::new();

    // 1. Canonical Stage 12 / 12F anchors
    algebras.push(build_zassenhaus_w1(7));
    for alg in build_stage12f_d127_discoveries() {
        if alg.dim == D && (alg.name == "Simple_H2(2,5)_Phi1_d127"
            || alg.name == "Simple_H2(3,4)_Phi1_d127"
            || alg.name == "Simple_H3_I3(2,2,3)_d127")
        {
            algebras.push(alg);
        }
    }

    // 2. Stage 13 CompactLieAlgebra d=127 candidates (Zassenhaus_W1_prime(7), WittCarry_Split_H3_I3(2,2,3))
    for calg in build_stage13_simple_candidates() {
        if calg.d == D && (calg.name == "Zassenhaus_W1_prime(7)_d127"
            || calg.name == "WittCarry_Split_H3_I3(2,2,3)_d127")
        {
            algebras.push(compact_to_bitlie(&calg));
        }
    }

    // 3. Stage 16B Lebedev_PureOrth d=127 (I1[7], I3[2,2,3], I4[1,1,1,4], I5[1,1,1,1,3])
    for (nm, part) in [
        ("Lebedev_PureOrth_I1_h[7]", vec![7usize]),
        ("Lebedev_PureOrth_I3_h[2, 2, 3]", vec![2, 2, 3]),
        ("Lebedev_PureOrth_I4_h[1, 1, 1, 4]", vec![1, 1, 1, 4]),
        ("Lebedev_PureOrth_I5_h[1, 1, 1, 1, 3]", vec![1, 1, 1, 1, 3]),
    ] {
        let terms: Vec<(usize, usize, usize)> = (0..part.len()).map(|r| (r, r, 0)).collect();
        let (dim, tab) = build_poisson_terms(&part, &terms);
        assert_eq!(dim, D, "Expected d=127 for {}", nm);
        algebras.push(bv128_table_to_bitlie(nm, "Lebedev_PureOrth_d127", &tab));
    }

    // 4. Stage 16B Skryabin_TypeII_Vol_H2_h[2,5] and [3,4]
    for h2 in [&[2usize, 5][..], &[3usize, 4][..]] {
        let (dim, opt_tab) = solve_skryabin_alternating(h2, &[(0, 1, vec![0, D])]);
        if dim == D {
            if let Some(tab) = opt_tab {
                let nm = format!("Skryabin_TypeII_Vol_H2_h{:?}", h2);
                algebras.push(bv128_table_to_bitlie(&nm, "Skryabin_TypeII_d127", &tab));
            }
        }
    }

    // 5. Stage 13 DGrid projective towers (Fano_H4_I4(1,1,1,4), PG32_H5_I5(1,1,1,1,3))
    if let Ok(a) = DGridLieAlgebra::build_projective_tower("Fano_H4_I4(1,1,1,4)_d127", 3, 4) {
        algebras.push(dgrid_to_bitlie(&a, "Fano_H4_I4(1,1,1,4)_d127", "Projective_Fano_H4"));
    }
    if let Ok(a) = DGridLieAlgebra::build_projective_tower("PG32_H5_I5(1,1,1,1,3)_d127", 4, 3) {
        algebras.push(dgrid_to_bitlie(&a, "PG32_H5_I5(1,1,1,1,3)_d127", "Projective_PG32_H5"));
    }

    // 6. Stage 13 Alt_H6_Kap2 vs Stage 16B Skryabin_H6_TypeII_Full_Kap2 (1,1,1,1,1,2)
    if let Ok(a) = DGridLieAlgebra::build_kap2_alternating("Alt_H6_Kap2(1,1;1,1;1,2)_d127", &[1, 1, 1, 1, 1, 2]) {
        algebras.push(dgrid_to_bitlie(&a, "Alt_H6_Kap2(1,1;1,1;1,2)_d127", "Alt_H6_Kap2"));
    }
    {
        // Pure Full Kap2 (diag_mask = 0, kap2_pair_mask = 0b111)
        let tab = build_carrydiag(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0);
        algebras.push(bv128_table_to_bitlie(
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,1,1,2)_d127",
            "Skryabin_H6_TypeII",
            &tab,
        ));
    }

    // 7. Stage 13 Alt_H4_Kap2 vs Skryabin_H4_TypeII_Full_Kap2 for (1,1,1,4), (1,2,1,3), (1,2,2,2)
    for (nm_alt, nm_sk, h4) in [
        ("Alt_H4_Kap2(1,1;1,4)_d127", "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,1,1,4)_d127", [1usize, 1, 1, 4]),
        ("Alt_H4_Kap2(1,2;1,3)_d127", "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,2,1,3)_d127", [1usize, 2, 1, 3]),
        ("Alt_H4_Kap2(1,2;2,2)_d127", "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,2,2,2)_d127", [1usize, 2, 2, 2]),
    ] {
        let h4_u32: Vec<u32> = h4.iter().map(|&x| x as u32).collect();
        if let Ok(a) = DGridLieAlgebra::build_kap2_alternating(nm_alt, &h4_u32) {
            algebras.push(dgrid_to_bitlie(&a, nm_alt, "Alt_H4_Kap2"));
        }
        let tab = build_carrydiag(&h4, 2, 0b11, 0);
        algebras.push(bv128_table_to_bitlie(nm_sk, "Skryabin_H4_TypeII", &tab));
    }

    println!("[Stage 1] Loaded {} cross-family authentic BitLie128 d=127 algebras.", algebras.len());

    let mut valid_algs: Vec<BitLie128> = Vec::new();
    let mut profiles: Vec<AuthProfile> = Vec::new();
    for alg in algebras {
        let prof = compute_auth_profile(&alg);
        if !prof.is_alternating || !prof.is_symmetric || prof.jacobi_violations != 0 || prof.center_dim != 0 || prof.derived_dim != D {
            println!("  [QUARANTINE] {} (jac={}, c={}, der={})", prof.name, prof.jacobi_violations, prof.center_dim, prof.derived_dim);
            continue;
        }
        println!(
            "  [OK] {:<56} | 2cl={:<3} Out2Ab={:<5} frob={:?}",
            prof.name, prof.two_closure_dim, prof.out2_abelian, prof.frob_dims
        );
        valid_algs.push(alg);
        profiles.push(prof);
    }

    let mut buckets: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, prof) in profiles.iter().enumerate() {
        buckets.entry(prof.bucket_key.clone()).or_default().push(idx);
    }

    println!("\n=== CROSS-FAMILY d=127 CHARACTERISTIC BUCKETS: {} ===", buckets.len());
    let mut witnesses: Vec<(String, String, String, usize, usize, [u128; D])> = Vec::new();
    let mut unresolved: Vec<(String, String)> = Vec::new();

    for (bkey, raw_idxs) in &buckets {
        let mut idxs = raw_idxs.clone();
        idxs.sort_by_key(|&i| {
            let nm = &profiles[i].name;
            let prio = if nm.starts_with("W(1;") || nm.starts_with("Simple_H") || nm.starts_with("Fano_H4") || nm.starts_with("PG32_H5") || nm.starts_with("Alt_H") {
                0usize
            } else {
                1usize
            };
            (prio, i)
        });
        println!("\n[BUCKET size={}] {}", idxs.len(), &bkey[..bkey.len().min(120)]);
        let mut reps: Vec<usize> = Vec::new();
        for &idx in &idxs {
            let mut collapsed = false;
            for &rep_idx in &reps {
                if let Some((method, cols)) = solve_and_certify_pair(
                    &valid_algs[idx],
                    &profiles[idx],
                    &valid_algs[rep_idx],
                    &profiles[rep_idx],
                ) {
                    let (rk, errs) = verify_gl127_certificate(&valid_algs[idx], &valid_algs[rep_idx], &cols);
                    assert!(rk == D && errs == 0);
                    println!(
                        "  [COLLAPSE] {} ~= {} via {} (rank=127, errs=0/8001)",
                        profiles[idx].name, profiles[rep_idx].name, method
                    );
                    witnesses.push((profiles[idx].name.clone(), profiles[rep_idx].name.clone(), method, rk, errs, cols));
                    collapsed = true;
                    break;
                } else {
                    unresolved.push((profiles[idx].name.clone(), profiles[rep_idx].name.clone()));
                }
            }
            if !collapsed {
                println!("  [REP]      {}", profiles[idx].name);
                reps.push(idx);
            }
        }
    }

    let elapsed = t0.elapsed().as_secs_f64();
    let mut js = String::new();
    let _ = writeln!(js, "{{");
    let _ = writeln!(js, "  \"theorem\": \"Theorem E2 (d=127 Cross-Family Stage 13 & 16B GL(127, F_2) Certification)\",");
    let _ = writeln!(js, "  \"dim\": 127,");
    let _ = writeln!(js, "  \"algebras_evaluated\": {},", valid_algs.len());
    let _ = writeln!(js, "  \"characteristic_buckets\": {},", buckets.len());
    let _ = writeln!(js, "  \"certified_gl127_collapses\": {},", witnesses.len());
    let _ = writeln!(js, "  \"unresolved_same_bucket_pairs\": {},", unresolved.len());
    let _ = writeln!(js, "  \"elapsed_sec\": {:.3},", elapsed);
    let _ = writeln!(js, "  \"witnesses\": [");
    for (wi, (s, d, m, rk, errs, cols)) in witnesses.iter().enumerate() {
        let comma = if wi + 1 < witnesses.len() { "," } else { "" };
        let col_hex: Vec<String> = cols.iter().map(|c| format!("\"0x{:032x}\"", c)).collect();
        let _ = writeln!(
            js,
            "    {{\"source\":\"{}\",\"target\":\"{}\",\"method\":\"{}\",\"rank\":{},\"bracket_errors\":{},\"cols_hex\":[{}]}}{}",
            json_escape(s), json_escape(d), json_escape(m), rk, errs, col_hex.join(","), comma
        );
    }
    let _ = writeln!(js, "  ],");
    let _ = writeln!(js, "  \"unresolved_pairs\": [");
    for (ui, (a, b)) in unresolved.iter().enumerate() {
        let comma = if ui + 1 < unresolved.len() { "," } else { "" };
        let _ = writeln!(js, "    [\"{}\",\"{}\"]{}", json_escape(a), json_escape(b), comma);
    }
    let _ = writeln!(js, "  ]");
    let _ = writeln!(js, "}}");
    write_ascii_atomic("discoveries/certified_theorem_e2_d127.json", &js)?;

    let mut md = String::new();
    let _ = writeln!(md, "# Certified Theorem E2 (d=127 Cross-Family Stage 13 & 16B Audit)");
    let _ = writeln!(md, "");
    let _ = writeln!(md, "- Algebras evaluated: {}", valid_algs.len());
    let _ = writeln!(md, "- Characteristic buckets: {}", buckets.len());
    let _ = writeln!(md, "- Certified GL(127, F_2) collapses: {}", witnesses.len());
    let _ = writeln!(md, "- Unresolved same-bucket pairs: {}", unresolved.len());
    let _ = writeln!(md, "- Elapsed: {:.3} s", elapsed);
    let _ = writeln!(md, "");
    for (s, d, m, rk, errs, _) in &witnesses {
        let _ = writeln!(md, "- `{}` ~= `{}` via `{}` (rank={}, errs={}/8001)", s, d, m, rk, errs);
    }
    write_ascii_atomic("discoveries/CERTIFIED_THEOREM_E2_d127.md", &md)?;

    println!("\n========================================================================");
    println!("[DONE] Theorem E2 d=127 complete in {:.3}s | Collapses={} | Unresolved={}", elapsed, witnesses.len(), unresolved.len());
    println!("  Wrote: discoveries/certified_theorem_e2_d127.json");
    println!("  Wrote: discoveries/CERTIFIED_THEOREM_E2_d127.md");
    println!("========================================================================");
    Ok(())
}


// ============================================================================
// Theorem E3 (d=127): Final Cross-Stage d=127 Certification Pass
// Certifies remaining Lebedev_PureOrth, Lebedev_Mixed_Pi2_I2, Triality,
// WittCarry_Split_H3_Pi2I1, Alt_H4_Kap2(1,1;2,3), and KK_H3_Pi12I3(2,4;1).
// ============================================================================

pub fn run_theorem_e3_d127_prover() -> io::Result<()> {
    use crate::carry_cocycle_stacking::build_stage13_simple_candidates;
    use crate::carrydiag_normal_form_audit::{build_carrydiag, build_poisson_terms};
    use crate::dgrid_arbitrary_dim::{DGridLieAlgebra, DGridSpec, KkTwistSpec};

    let t0 = Instant::now();
    println!("========================================================================");
    println!("[Theorem E3 d=127] Final Cross-Stage GL(127, F_2) Certification Pass");
    println!("========================================================================");

    let mut algebras: Vec<BitLie128> = Vec::new();

    // 1. Stage 12F anchors: Triality_d127_From_d31_Core & Simple_H3_Pi12I3(2,4,1)_PhiKK_d127
    for alg in build_stage12f_d127_discoveries() {
        if alg.dim == D
            && (alg.name == "Triality_d127_From_d31_Core"
                || alg.name == "Simple_H3_Pi12I3(2,4,1)_PhiKK_d127")
        {
            algebras.push(alg);
        }
    }

    // 2. Stage 13 CompactLieAlgebra: WittCarry_Split_H3_Pi2I1(2,2;3)_d127
    for calg in build_stage13_simple_candidates() {
        if calg.d == D && calg.name == "WittCarry_Split_H3_Pi2I1(2,2;3)_d127" {
            algebras.push(compact_to_bitlie(&calg));
        }
    }

    // 3. 4th Alt_H4_Kap2 pair: (1,1;2,3)
    if let Ok(a) = DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,3)_d127", &[1, 1, 2, 3]) {
        algebras.push(dgrid_to_bitlie(&a, "Alt_H4_Kap2(1,1;2,3)_d127", "Alt_H4_Kap2"));
    }
    {
        let tab = build_carrydiag(&[1, 1, 2, 3], 2, 0b11, 0);
        algebras.push(bv128_table_to_bitlie(
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,1,2,3)_d127",
            "Skryabin_H4_TypeII",
            &tab,
        ));
    }

    // 4. DGrid PureOrth I3/I4/I5 vs Lebedev_PureOrth I3/I4/I5
    for (dg_nm, lb_nm, h_u32) in [
        ("Triality_H3_I3(1,1,5)_d127", "Lebedev_PureOrth_I3_h[1, 1, 5]", vec![1u32, 1, 5]),
        ("Simple_H3_I3(1,2,4)_d127", "Lebedev_PureOrth_I3_h[1, 2, 4]", vec![1u32, 2, 4]),
        ("Simple_H3_I3(1,3,3)_d127", "Lebedev_PureOrth_I3_h[1, 3, 3]", vec![1u32, 3, 3]),
        ("H4_I4(1,1,2,3)_d127", "Lebedev_PureOrth_I4_h[1, 1, 2, 3]", vec![1u32, 1, 2, 3]),
        ("H5_I5(1,1,1,2,2)_d127", "Lebedev_PureOrth_I5_h[1, 1, 1, 2, 2]", vec![1u32, 1, 1, 2, 2]),
    ] {
        let spec = DGridSpec {
            name: dg_nm.to_string(),
            heights: h_u32.clone(),
            symp_pairs: 0,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: false,
        };
        if let Ok(a) = DGridLieAlgebra::build(spec) {
            if a.dim == D { algebras.push(dgrid_to_bitlie(&a, dg_nm, "DGrid_PureOrth")); }
        }
        let h_us: Vec<usize> = h_u32.iter().map(|&x| x as usize).collect();
        let terms: Vec<(usize, usize, usize)> = (0..h_us.len()).map(|r| (r, r, 0)).collect();
        let (dim, tab) = build_poisson_terms(&h_us, &terms);
        if dim == D {
            algebras.push(bv128_table_to_bitlie(lb_nm, "Lebedev_PureOrth_d127", &tab));
        }
    }

    // 5. DGrid H4_Pi2I2 vs Lebedev_Mixed_Pi2_I2 (4 pairs)
    for (dg_nm, lb_nm, h_u32) in [
        ("H4_Pi2I2(1,1;2,3)_d127", "Lebedev_Mixed_Pi2_I2_h[1,1,2,3]", vec![1u32, 1, 2, 3]),
        ("H4_Pi2I2(1,2;1,3)_d127", "Lebedev_Mixed_Pi2_I2_h[1,2,1,3]", vec![1u32, 2, 1, 3]),
        ("H4_Pi2I2(1,2;2,2)_d127", "Lebedev_Mixed_Pi2_I2_h[1,2,2,2]", vec![1u32, 2, 2, 2]),
        ("H4_Pi2I2(1,3;1,2)_d127", "Lebedev_Mixed_Pi2_I2_h[1,3,1,2]", vec![1u32, 3, 1, 2]),
    ] {
        let spec = DGridSpec {
            name: dg_nm.to_string(),
            heights: h_u32.clone(),
            symp_pairs: 1,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: false,
        };
        if let Ok(a) = DGridLieAlgebra::build(spec) {
            if a.dim == D { algebras.push(dgrid_to_bitlie(&a, dg_nm, "DGrid_H4_Pi2I2")); }
        }
        let h_us: Vec<usize> = h_u32.iter().map(|&x| x as usize).collect();
        let terms = [(0usize, 1usize, 0usize), (1, 0, 0), (2, 2, 0), (3, 3, 0)];
        let (dim, tab) = build_poisson_terms(&h_us, &terms);
        if dim == D {
            algebras.push(bv128_table_to_bitlie(lb_nm, "Lebedev_Mixed_d127", &tab));
        }
    }

    // 6. Simple_H3_Pi12I3(2,2,3)_d127 (DGrid symp_pairs=1 on [2,2,3])
    {
        let spec = DGridSpec {
            name: "Simple_H3_Pi12I3(2,2,3)_d127".to_string(),
            heights: vec![2, 2, 3],
            symp_pairs: 1,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: false,
        };
        if let Ok(a) = DGridLieAlgebra::build(spec) {
            if a.dim == D { algebras.push(dgrid_to_bitlie(&a, "Simple_H3_Pi12I3(2,2,3)_d127", "DGrid_H3_Pi2I1")); }
        }
    }

    // 7. KK_H3_Pi12I3(2,4;1)_d127 (DGrid with KK twist on [2,4,1])
    {
        let spec = DGridSpec {
            name: "KK_H3_Pi12I3(2,4;1)_d127".to_string(),
            heights: vec![2, 4, 1],
            symp_pairs: 1,
            phi1_volume_twist: false,
            kk_twists: vec![KkTwistSpec {
                partner_symp_var: 0,
                carrier_monomial: vec![3, 15, 0],
                diag_var: 2,
            }],
            drop_top_monomial: false,
        };
        if let Ok(a) = DGridLieAlgebra::build(spec) {
            if a.dim == D { algebras.push(dgrid_to_bitlie(&a, "KK_H3_Pi12I3(2,4;1)_d127", "DGrid_KK_H3")); }
        }
    }

    println!("[Stage 1] Loaded {} authentic BitLie128 d=127 algebras for Theorem E3.", algebras.len());

    let mut valid_algs: Vec<BitLie128> = Vec::new();
    let mut profiles: Vec<AuthProfile> = Vec::new();
    for alg in algebras {
        let prof = compute_auth_profile(&alg);
        if !prof.is_alternating || !prof.is_symmetric || prof.jacobi_violations != 0 || prof.center_dim != 0 || prof.derived_dim != D {
            println!("  [QUARANTINE] {} (jac={}, c={}, der={})", prof.name, prof.jacobi_violations, prof.center_dim, prof.derived_dim);
            continue;
        }
        println!(
            "  [OK] {:<54} | 2cl={:<3} Out2Ab={:<5} frob={:?}",
            prof.name, prof.two_closure_dim, prof.out2_abelian, prof.frob_dims
        );
        valid_algs.push(alg);
        profiles.push(prof);
    }

    let mut buckets: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, prof) in profiles.iter().enumerate() {
        buckets.entry(prof.bucket_key.clone()).or_default().push(idx);
    }

    println!("\n=== THEOREM E3 d=127 CHARACTERISTIC BUCKETS: {} ===", buckets.len());
    let mut witnesses: Vec<(String, String, String, usize, usize, [u128; D])> = Vec::new();
    let mut unresolved: Vec<(String, String)> = Vec::new();

    for (bkey, raw_idxs) in &buckets {
        let mut idxs = raw_idxs.clone();
        idxs.sort_by_key(|&i| {
            let nm = &profiles[i].name;
            let prio = if nm.starts_with("Triality_d127")
                || nm.starts_with("Simple_H3")
                || nm.starts_with("H4_")
                || nm.starts_with("H5_")
                || nm.starts_with("Alt_H4")
            {
                0usize
            } else {
                1usize
            };
            (prio, i)
        });
        println!("\n[BUCKET size={}] {}", idxs.len(), &bkey[..bkey.len().min(120)]);
        let mut reps: Vec<usize> = Vec::new();
        for &idx in &idxs {
            let mut collapsed = false;
            for &rep_idx in &reps {
                if let Some((method, cols)) = solve_and_certify_pair(
                    &valid_algs[idx],
                    &profiles[idx],
                    &valid_algs[rep_idx],
                    &profiles[rep_idx],
                ) {
                    let (rk, errs) = verify_gl127_certificate(&valid_algs[idx], &valid_algs[rep_idx], &cols);
                    assert!(rk == D && errs == 0);
                    println!(
                        "  [COLLAPSE] {} ~= {} via {} (rank=127, errs=0/8001)",
                        profiles[idx].name, profiles[rep_idx].name, method
                    );
                    witnesses.push((profiles[idx].name.clone(), profiles[rep_idx].name.clone(), method, rk, errs, cols));
                    collapsed = true;
                    break;
                } else {
                    unresolved.push((profiles[idx].name.clone(), profiles[rep_idx].name.clone()));
                }
            }
            if !collapsed {
                println!("  [REP]      {}", profiles[idx].name);
                reps.push(idx);
            }
        }
    }

    let elapsed = t0.elapsed().as_secs_f64();
    let mut js = String::new();
    let _ = writeln!(js, "{{");
    let _ = writeln!(js, "  \"theorem\": \"Theorem E3 (d=127 Final Cross-Stage GL(127, F_2) Certification)\",");
    let _ = writeln!(js, "  \"dim\": 127,");
    let _ = writeln!(js, "  \"algebras_evaluated\": {},", valid_algs.len());
    let _ = writeln!(js, "  \"characteristic_buckets\": {},", buckets.len());
    let _ = writeln!(js, "  \"certified_gl127_collapses\": {},", witnesses.len());
    let _ = writeln!(js, "  \"unresolved_same_bucket_pairs\": {},", unresolved.len());
    let _ = writeln!(js, "  \"elapsed_sec\": {:.3},", elapsed);
    let _ = writeln!(js, "  \"witnesses\": [");
    for (wi, (s, d, m, rk, errs, cols)) in witnesses.iter().enumerate() {
        let comma = if wi + 1 < witnesses.len() { "," } else { "" };
        let col_hex: Vec<String> = cols.iter().map(|c| format!("\"0x{:032x}\"", c)).collect();
        let _ = writeln!(
            js,
            "    {{\"source\":\"{}\",\"target\":\"{}\",\"method\":\"{}\",\"rank\":{},\"bracket_errors\":{},\"cols_hex\":[{}]}}{}",
            json_escape(s), json_escape(d), json_escape(m), rk, errs, col_hex.join(","), comma
        );
    }
    let _ = writeln!(js, "  ],");
    let _ = writeln!(js, "  \"unresolved_pairs\": [");
    for (ui, (a, b)) in unresolved.iter().enumerate() {
        let comma = if ui + 1 < unresolved.len() { "," } else { "" };
        let _ = writeln!(js, "    [\"{}\",\"{}\"]{}", json_escape(a), json_escape(b), comma);
    }
    let _ = writeln!(js, "  ]");
    let _ = writeln!(js, "}}");
    write_ascii_atomic("discoveries/certified_theorem_e3_d127.json", &js)?;

    let mut md = String::new();
    let _ = writeln!(md, "# Certified Theorem E3 (d=127 Final Cross-Stage Audit)");
    let _ = writeln!(md, "");
    let _ = writeln!(md, "- Algebras evaluated: {}", valid_algs.len());
    let _ = writeln!(md, "- Characteristic buckets: {}", buckets.len());
    let _ = writeln!(md, "- Certified GL(127, F_2) collapses: {}", witnesses.len());
    let _ = writeln!(md, "- Unresolved same-bucket pairs: {}", unresolved.len());
    let _ = writeln!(md, "- Elapsed: {:.3} s", elapsed);
    let _ = writeln!(md, "");
    for (s, d, m, rk, errs, _) in &witnesses {
        let _ = writeln!(md, "- `{}` ~= `{}` via `{}` (rank={}, errs={}/8001)", s, d, m, rk, errs);
    }
    write_ascii_atomic("discoveries/CERTIFIED_THEOREM_E3_d127.md", &md)?;

    println!("\n========================================================================");
    println!("[DONE] Theorem E3 d=127 complete in {:.3}s | Collapses={} | Unresolved={}", elapsed, witnesses.len(), unresolved.len());
    println!("  Wrote: discoveries/certified_theorem_e3_d127.json");
    println!("  Wrote: discoveries/CERTIFIED_THEOREM_E3_d127.md");
    println!("========================================================================");
    Ok(())
}


// ============================================================================
// Native BitLie128 Audit: All 12 Remaining NO_INV d=127 Records
// (Fano_Cocycle_d127_Seed0..3, Lebedev_PureOrth_I2, Skryabin_TypeI_H4_cmask33,
//  Kondrateva_ConstSheared_h[1,1,2,3]_kap0_diag4/diag5)
// ============================================================================

pub fn run_audit_fano_cocycle_d127() -> io::Result<()> {
    use crate::carrydiag_normal_form_audit::{
        build_carrydiag, build_poisson_terms, solve_skryabin_alternating,
    };
    use crate::triality_fano_d63_d127::synthesize_fano_cocycle_d127;

    let t0 = Instant::now();
    println!("========================================================================");
    println!("[NO_INV d=127 Audit] Native BitLie128 Out2_Abelian & GL(127, F_2) Audit");
    println!("========================================================================");

    // 1. Load Theorem E1 canonical anchors
    let mut anchors: Vec<BitLie128> = Vec::new();
    anchors.push(build_zassenhaus_w1(7));
    for alg in build_stage12f_d127_discoveries() {
        if alg.dim == D && !alg.name.contains("_BiW(") && alg.name != "Simple_H2(1,6)_Phi1_d127" {
            anchors.push(alg);
        }
    }
    let anchor_profs: Vec<AuthProfile> = anchors.iter().map(compute_auth_profile).collect();

    // 2. Build all 12 NO_INV d=127 candidates
    let mut candidates: Vec<BitLie128> = Vec::new();

    // 2a. Fano_Cocycle_d127_Seed0..3
    let profiles: [[u8; 7]; 4] = [
        [1, 2, 3, 1, 2, 0, 1],
        [3, 1, 2, 3, 0, 2, 1],
        [2, 2, 2, 1, 1, 1, 0],
        [3, 3, 3, 3, 3, 3, 0],
    ];
    for (seed, weights) in profiles.iter().enumerate() {
        let (fano, _) = synthesize_fano_cocycle_d127(seed, *weights);
        candidates.push(fano);
    }

    // 2b. Lebedev_PureOrth_I2_h[1,6], [2,5], [3,4]
    for h2 in [&[1usize, 6][..], &[2, 5][..], &[3, 4][..]] {
        let (dim, tab) = build_poisson_terms(h2, &[(0, 0, 0), (1, 1, 0)]);
        if dim == D {
            let nm = format!("Lebedev_PureOrth_I2_h{:?}", h2);
            candidates.push(bv128_table_to_bitlie(&nm, "Lebedev_PureOrth_d127", &tab));
        }
    }

    // 2c. Skryabin_TypeI_H4_h[...]_cmask33 (bits 0 and 5 -> pairs (0,1) and (2,3))
    for h4 in [&[1usize, 1, 1, 4][..], &[1, 2, 1, 3][..], &[1, 2, 2, 2][..]] {
        let mut shifts = [0usize; 4];
        let mut s = 0usize;
        for r in 0..4 {
            shifts[r] = s;
            s += h4[r];
        }
        let tm01 = (((1usize << h4[0]) - 1) << shifts[0]) | (((1usize << h4[1]) - 1) << shifts[1]);
        let tm23 = (((1usize << h4[2]) - 1) << shifts[2]) | (((1usize << h4[3]) - 1) << shifts[3]);
        let om = vec![(0usize, 1usize, vec![0usize, tm01]), (2usize, 3usize, vec![0usize, tm23])];
        let (dim, opt_tab) = solve_skryabin_alternating(h4, &om);
        if dim == D {
            if let Some(tab) = opt_tab {
                let nm = format!("Skryabin_TypeI_H4_h{:?}_cmask33", h4);
                candidates.push(bv128_table_to_bitlie(&nm, "Skryabin_TypeI_d127", &tab));
            }
        }
    }

    // 2d. Kondrateva_ConstSheared_h[1, 1, 2, 3]_kap0_diag4 & diag5
    for dg in [4u32, 5u32] {
        let tab = build_carrydiag(&[1, 1, 2, 3], 2, 0, dg);
        let nm = format!("Kondrateva_ConstSheared_h[1, 1, 2, 3]_kap0_diag{}", dg);
        candidates.push(bv128_table_to_bitlie(&nm, "Kondrateva_ConstSheared_d127", &tab));
    }

    println!("[Stage 1] Loaded {} NO_INV d=127 candidates.", candidates.len());

    let mut witnesses: Vec<(String, String, String, usize, usize, [u128; D])> = Vec::new();
    let mut surviving_algs: Vec<BitLie128> = Vec::new();
    let mut surviving_profs: Vec<AuthProfile> = Vec::new();

    for cand in candidates {
        let prof = compute_auth_profile(&cand);
        println!(
            "  [CAND] {:<48} | jac={} c={} der={} | 2cl={} Out2Ab={} frob={:?}",
            prof.name, prof.jacobi_violations, prof.center_dim, prof.derived_dim,
            prof.two_closure_dim, prof.out2_abelian, prof.frob_dims
        );
        if !prof.is_alternating || !prof.is_symmetric || prof.jacobi_violations != 0 || prof.center_dim != 0 || prof.derived_dim != D {
            println!("    -> [QUARANTINE] Fails simplicity/Jacobi gate.");
            continue;
        }

        let mut matched = false;
        for (ai, aprof) in anchor_profs.iter().enumerate() {
            if aprof.bucket_key == prof.bucket_key {
                if let Some((method, cols)) = solve_and_certify_pair(&cand, &prof, &anchors[ai], aprof) {
                    let (rk, errs) = verify_gl127_certificate(&cand, &anchors[ai], &cols);
                    assert!(rk == D && errs == 0);
                    println!(
                        "    -> [COLLAPSE vs ANCHOR] {} ~= {} via {} (rank=127, errs=0/8001)",
                        prof.name, aprof.name, method
                    );
                    witnesses.push((prof.name.clone(), aprof.name.clone(), method, rk, errs, cols));
                    matched = true;
                    break;
                }
            }
        }
        if !matched {
            for (si, sprof) in surviving_profs.iter().enumerate() {
                if sprof.bucket_key == prof.bucket_key {
                    if let Some((method, cols)) = solve_and_certify_pair(&cand, &prof, &surviving_algs[si], sprof) {
                        let (rk, errs) = verify_gl127_certificate(&cand, &surviving_algs[si], &cols);
                        assert!(rk == D && errs == 0);
                        println!(
                            "    -> [COLLAPSE vs PEER]   {} ~= {} via {} (rank=127, errs=0/8001)",
                            prof.name, sprof.name, method
                        );
                        witnesses.push((prof.name.clone(), sprof.name.clone(), method, rk, errs, cols));
                        matched = true;
                        break;
                    }
                }
            }
        }
        if !matched {
            println!("    -> [DISTINCT REP] {}", prof.name);
            surviving_algs.push(cand);
            surviving_profs.push(prof);
        }
    }

    let elapsed = t0.elapsed().as_secs_f64();
    let mut js = String::new();
    let _ = writeln!(js, "{{");
    let _ = writeln!(js, "  \"audit\": \"NO_INV d=127 12-Record Native BitLie128 Audit\",");
    let _ = writeln!(js, "  \"dim\": 127,");
    let _ = writeln!(js, "  \"certified_gl127_collapses\": {},", witnesses.len());
    let _ = writeln!(js, "  \"distinct_reps\": {},", surviving_profs.len());
    let _ = writeln!(js, "  \"elapsed_sec\": {:.3},", elapsed);
    let _ = writeln!(js, "  \"witnesses\": [");
    for (wi, (s, d, m, rk, errs, cols)) in witnesses.iter().enumerate() {
        let comma = if wi + 1 < witnesses.len() { "," } else { "" };
        let col_hex: Vec<String> = cols.iter().map(|c| format!("\"0x{:032x}\"", c)).collect();
        let _ = writeln!(
            js,
            "    {{\"source\":\"{}\",\"target\":\"{}\",\"method\":\"{}\",\"rank\":{},\"bracket_errors\":{},\"cols_hex\":[{}]}}{}",
            json_escape(s), json_escape(d), json_escape(m), rk, errs, col_hex.join(","), comma
        );
    }
    let _ = writeln!(js, "  ]");
    let _ = writeln!(js, "}}");
    write_ascii_atomic("discoveries/certified_fano_cocycle_d127.json", &js)?;

    println!("========================================================================");
    println!(
        "[DONE] 12-record NO_INV d=127 audit in {:.3}s | Collapses={} | Distinct={}",
        elapsed, witnesses.len(), surviving_profs.len()
    );
    println!("  Wrote: discoveries/certified_fano_cocycle_d127.json");
    println!("========================================================================");
    Ok(())
}

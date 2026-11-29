#![allow(dead_code)]
//! ============================================================================
//! MODULE: src/carry_cocycle_stacking.rs (Stage 13 - Work Package 4: Track A)
//! CRATE:  char2_lie_hunter
//!
//! PURPOSE:
//!   1. Exact division-free implementation and verification of Kawasumi's
//!      binary carry 2-cocycle `gamma_{2^m}`, Z/8Z quadratic refinement `q`,
//!      2-bit homomorphism expansion `rho_tilde = x_rho + 2 x'_rho + 4 x''_rho`,
//!      and full characteristic-2 twist stacking group law `s * t`
//!      (Kawasumi, arXiv:2611.34896v1, Def. 7.1, Lemma 7.2, & Prop. 7.7(2) Eq. 7.12).
//!   2. Discovery Track A construction, deterministic `GL(d, F_2)` invariant
//!      certification, baseline comparison, and Red-Team quarantine auditing
//!      across `d = 63, 127, 255` (plus matrix-free procedural `d = 510, 511`):
//!        - Exact `O(d^3)` bitpacked Jacobi check (`jacobi_error_count == 0`),
//!        - MeatAxe BFS 1-generator ideal simplicity (`center_dim == 0`,
//!          `derived_dim == d`, `min_ideal_dim == d`) and spanning-tree
//!          central-simplicity solver (`centroid_dim`),
//!        - Low-RAM (`< 64 MB` RSS at `d = 255`) abelian-graded `dim Der(g)`
//!          and dynamic operator-basis `dim 2-Closure(g)`,
//!        - `O(d^3 / 64)` trace/minor forms (`KillRk`, `Minor2Rk`, `q2Rad0`, `E4Rk`),
//!        - Frobenius outer cascade `Frob[0..8]` and 20-parameter Weisfeiler
//!          linearization cascade (`WP[0..8]` + `Series[0..8]`),
//!        - Explicit 63x63 Witt-carry Lie isomorphism verification unifying
//!          `H_{I_3}(2,2,2)` with `H_{Pi_{12} (+) I_1}(2,2,2)` (`0` errors),
//!        - Certification of 17 genuinely new central-simple `GL(d, F_2)`
//!          classes (`CarryDiag_Alt_Kap2_Diag`: 4 at `d = 63`, 7 at `d = 127`,
//!          6 at `d = 255`), baseline-collapse identifications, and atomic
//!          JSON / JSONL export (`sync_all` + `rename`).
//!
//! CONSTRAINTS:
//!   - 100% pure 7-bit ASCII (0x09, 0x0A, 0x20..=0x7E).
//!   - Zero external crates (`std` + `crate::leavitt_procedural_lie` only).
//! ============================================================================

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::Path;

use crate::leavitt_procedural_lie::{
    procedural_ideal_closure_dim, verify_procedural_lie_stratified, BitVec512, ProceduralBitLie,
    ProceduralCarryPoissonGrid, ProceduralKaplansky1, ProceduralKawasumiKap2,
    ProceduralLeavittF4Doubled, ProceduralSkryabinTypeI, ProceduralZassenhaus,
};

// ============================================================================
// SECTION 1: Kawasumi Carry 2-Cocycle, Lemma 7.2, & Stacking Law (Eq. 7.12)
// ============================================================================

/// Kawasumi Definition 7.1 (Eq. 7.2): normalized binary carry 2-cocycle
/// `gamma_{2^m}(a, b) = ((a_tilde + b_tilde) >> m) & 1` in `Z^2(Z/2^m Z, F_2)`.
#[inline(always)]
pub const fn carry_cocycle_2pow_m(a: u64, b: u64, m: u32) -> u8 {
    debug_assert!(m >= 1 && m <= 62);
    let mask = (1u64 << m) - 1;
    let at = a & mask;
    let bt = b & mask;
    (((at + bt) >> m) & 1) as u8
}

/// Kummer Carry-Zero Product Identity over GF(2):
/// `binom(a + b, a) mod 2 == [(a & b) == 0] == prod_{r=1}^{m} (1 ^ gamma_{2^r}(a, b))`.
#[inline(always)]
pub fn kummer_zero_carry_gate(a: u64, b: u64, m: u32) -> u8 {
    for r in 1..=m {
        if carry_cocycle_2pow_m(a, b, r) != 0 {
            return 0;
        }
    }
    1
}

/// Parity homomorphism `eps: Z/8Z -> F_2` (`a mod 2`).
#[inline(always)]
pub const fn eps_z8(a: u8) -> u8 {
    a & 1
}

/// Quadratic refinement `q: Z/8Z -> F_2` (Kawasumi Lemma 7.2(1)):
/// `q(a) = ((a_tilde * (a_tilde + 1)) >> 1) & 1`, satisfying:
///   - `q(a + b) = q(a) ^ q(b) ^ (eps(a) & eps(b))`,
///   - `q(-a) = q(a) ^ eps(a)`,
///   - `q(a) = x_a ^ x'_a` for `a_tilde = x_a + 2 x'_a + 4 x''_a`.
#[inline(always)]
pub const fn q_z8(a: u8) -> u8 {
    let at = (a & 7) as u16;
    (((at * (at + 1)) >> 1) & 1) as u8
}

/// Bit-expansion of `a in Z/8Z` into `(x_a, x'_a, x''_a)` in `{0, 1}^3`
/// such that `a & 7 == x_a + 2 * x'_a + 4 * x''_a` (Kawasumi Def. 7.1, Eq. 7.3).
#[inline(always)]
pub const fn expand_z8_bits(a: u8) -> (u8, u8, u8) {
    let at = a & 7;
    (at & 1, (at >> 1) & 1, (at >> 2) & 1)
}

/// Finite abelian group `G = Z/m_0 Z x ... x Z/m_{k-1} Z` (with element `0` as identity)
/// for exact Kawasumi cochain and stacking computations.
#[derive(Clone, Debug)]
pub struct FiniteAbelianGroup {
    pub moduli: Vec<usize>,
    pub order: usize,
    pub add_table: Vec<usize>,
    pub neg_table: Vec<usize>,
}

impl FiniteAbelianGroup {
    pub fn new(moduli: &[usize]) -> Self {
        assert!(!moduli.is_empty());
        let mut order = 1usize;
        for &m in moduli {
            assert!(m >= 2);
            order = order.checked_mul(m).expect("group order overflow");
        }
        let mut coords: Vec<Vec<usize>> = Vec::with_capacity(order);
        for idx in 0..order {
            let mut rem = idx;
            let mut c = vec![0usize; moduli.len()];
            for r in (0..moduli.len()).rev() {
                c[r] = rem % moduli[r];
                rem /= moduli[r];
            }
            coords.push(c);
        }
        let pack = |c: &[usize]| -> usize {
            let mut acc = 0usize;
            for r in 0..moduli.len() {
                acc = acc * moduli[r] + c[r];
            }
            acc
        };
        let mut add_table = vec![0usize; order * order];
        let mut neg_table = vec![0usize; order];
        for i in 0..order {
            let mut neg_c = vec![0usize; moduli.len()];
            for r in 0..moduli.len() {
                neg_c[r] = (moduli[r] - coords[i][r]) % moduli[r];
            }
            neg_table[i] = pack(&neg_c);
            for j in 0..order {
                let mut sum_c = vec![0usize; moduli.len()];
                for r in 0..moduli.len() {
                    sum_c[r] = (coords[i][r] + coords[j][r]) % moduli[r];
                }
                add_table[i * order + j] = pack(&sum_c);
            }
        }
        Self {
            moduli: moduli.to_vec(),
            order,
            add_table,
            neg_table,
        }
    }

    #[inline(always)]
    pub fn add(&self, g: usize, h: usize) -> usize {
        self.add_table[g * self.order + h]
    }

    pub fn delta1(&self, lam: &[u8]) -> Vec<u8> {
        let n = self.order;
        assert_eq!(lam.len(), n);
        let mut out = vec![0u8; n * n];
        for g in 0..n {
            for h in 0..n {
                let gh = self.add(g, h);
                out[g * n + h] = (lam[h] ^ lam[gh] ^ lam[g]) & 1;
            }
        }
        out
    }

    pub fn delta2(&self, c2: &[u8]) -> Vec<u8> {
        let n = self.order;
        assert_eq!(c2.len(), n * n);
        let mut out = vec![0u8; n * n * n];
        for g in 0..n {
            for h in 0..n {
                let gh = self.add(g, h);
                for l in 0..n {
                    let hl = self.add(h, l);
                    out[(g * n + h) * n + l] =
                        (c2[h * n + l] ^ c2[gh * n + l] ^ c2[g * n + hl] ^ c2[g * n + h]) & 1;
                }
            }
        }
        out
    }

    pub fn delta3(&self, c3: &[u8]) -> Vec<u8> {
        let n = self.order;
        assert_eq!(c3.len(), n * n * n);
        let mut out = vec![0u8; n * n * n * n];
        for g in 0..n {
            for h in 0..n {
                let gh = self.add(g, h);
                for l in 0..n {
                    let hl = self.add(h, l);
                    for m in 0..n {
                        let lm = self.add(l, m);
                        let v = c3[(h * n + l) * n + m]
                            ^ c3[(gh * n + l) * n + m]
                            ^ c3[(g * n + hl) * n + m]
                            ^ c3[(g * n + h) * n + lm]
                            ^ c3[(g * n + h) * n + l];
                        out[((g * n + h) * n + l) * n + m] = v & 1;
                    }
                }
            }
        }
        out
    }

    /// Steenrod cup-1 product `(v \smile_1 w)(g, h, l) = v(gh, l) w(g, h) ^ v(g, hl) w(h, l)`
    /// for 2-cochains `v, w in C^2(G, F_2)`.
    pub fn cup1_2cochains(&self, v: &[u8], w: &[u8]) -> Vec<u8> {
        let n = self.order;
        assert_eq!(v.len(), n * n);
        assert_eq!(w.len(), n * n);
        let mut out = vec![0u8; n * n * n];
        for g in 0..n {
            for h in 0..n {
                let gh = self.add(g, h);
                let w_gh = w[g * n + h] & 1;
                for l in 0..n {
                    let hl = self.add(h, l);
                    let t1 = (v[gh * n + l] & 1) & w_gh;
                    let t2 = (v[g * n + hl] & 1) & (w[h * n + l] & 1);
                    out[(g * n + h) * n + l] = t1 ^ t2;
                }
            }
        }
        out
    }
}

/// Additive F_2 representation of Kawasumi's twist `t = (rho, nu, omega)` on `G`:
///   - `rho: G -> Z/8Z` group homomorphism (`rho[g] in 0..8`),
///   - `nu in Z^2(G, F_2)` normalized 2-cocycle (`nu[g * n + h] in {0, 1}`),
///   - `omega in C^3(G, F_2)` normalized 3-cochain (`omega[(g * n + h) * n + l] in {0, 1}`),
/// satisfying the anomaly/twist condition `delta(omega) == nu \smile nu (mod 2)`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct KawasumiTwistF2 {
    pub rho: Vec<u8>,
    pub nu: Vec<u8>,
    pub omega: Vec<u8>,
}

impl KawasumiTwistF2 {
    pub fn trivial(group: &FiniteAbelianGroup) -> Self {
        let n = group.order;
        Self {
            rho: vec![0u8; n],
            nu: vec![0u8; n * n],
            omega: vec![0u8; n * n * n],
        }
    }

    pub fn pure_hom(group: &FiniteAbelianGroup, rho: Vec<u8>) -> Self {
        let n = group.order;
        assert_eq!(rho.len(), n);
        Self {
            rho,
            nu: vec![0u8; n * n],
            omega: vec![0u8; n * n * n],
        }
    }

    pub fn is_valid(&self, group: &FiniteAbelianGroup) -> bool {
        let n = group.order;
        if self.rho.len() != n || self.nu.len() != n * n || self.omega.len() != n * n * n {
            return false;
        }
        for g in 0..n {
            for h in 0..n {
                let gh = group.add(g, h);
                if ((self.rho[g] + self.rho[h]) & 7) != (self.rho[gh] & 7) {
                    return false;
                }
            }
        }
        for i in 0..n {
            if self.nu[i] != 0 || self.nu[i * n] != 0 {
                return false;
            }
            for j in 0..n {
                if self.omega[i * n + j] != 0
                    || self.omega[(i * n) * n + j] != 0
                    || self.omega[(i * n + j) * n] != 0
                {
                    return false;
                }
            }
        }
        if group.delta2(&self.nu).iter().any(|&b| b != 0) {
            return false;
        }
        let dw = group.delta3(&self.omega);
        for g in 0..n {
            for h in 0..n {
                let ngh = self.nu[g * n + h] & 1;
                for l in 0..n {
                    for m in 0..n {
                        let cup = ngh & (self.nu[l * n + m] & 1);
                        if dw[((g * n + h) * n + l) * n + m] != cup {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }
}

/// Full Kawasumi twist stacking product `s * t` over `F_2`
/// (`arXiv:2611.34896v1`, Prop. 7.7(2), Eq. 7.12, p. 43):
///   `rho_{s*t} = (rho_s + rho_t) mod 8`
///   `nu_{s*t}  = nu_s ^ nu_t ^ (y \smile x)`  (`x = eps(rho_s)`, `y = eps(rho_t)`)
///   `Xi_{s,t}^{F_2}(g, h, l) = (nu_s \smile_1 nu_t)(g, h, l)`
///   `    ^ ((y \smile x) \smile_1 (nu_s ^ nu_t))(g, h, l)`
///   `    ^ (y(g) & y(h) & x(h) & x(l))`
///   `    ^ (y(g) & y(h) & q(rho_s(l)))`.
pub fn stack_kawasumi_twists(
    group: &FiniteAbelianGroup,
    s: &KawasumiTwistF2,
    t: &KawasumiTwistF2,
) -> KawasumiTwistF2 {
    let n = group.order;
    let mut rho_st = vec![0u8; n];
    let mut x = vec![0u8; n];
    let mut y = vec![0u8; n];
    for g in 0..n {
        rho_st[g] = (s.rho[g] + t.rho[g]) & 7;
        x[g] = eps_z8(s.rho[g]);
        y[g] = eps_z8(t.rho[g]);
    }

    let mut y_cup_x = vec![0u8; n * n];
    let mut nu_sum = vec![0u8; n * n];
    let mut nu_st = vec![0u8; n * n];
    for g in 0..n {
        for h in 0..n {
            let idx = g * n + h;
            let yx = y[g] & x[h];
            y_cup_x[idx] = yx;
            nu_sum[idx] = (s.nu[idx] ^ t.nu[idx]) & 1;
            nu_st[idx] = nu_sum[idx] ^ yx;
        }
    }

    let c1 = group.cup1_2cochains(&s.nu, &t.nu);
    let c2 = group.cup1_2cochains(&y_cup_x, &nu_sum);
    let mut omega_st = vec![0u8; n * n * n];
    for g in 0..n {
        for h in 0..n {
            let yg_yh = y[g] & y[h];
            for l in 0..n {
                let idx = (g * n + h) * n + l;
                let term3 = yg_yh & x[h] & x[l];
                let term4 = yg_yh & q_z8(s.rho[l]);
                let xi = c1[idx] ^ c2[idx] ^ term3 ^ term4;
                omega_st[idx] = (s.omega[idx] ^ t.omega[idx] ^ xi) & 1;
            }
        }
    }

    KawasumiTwistF2 {
        rho: rho_st,
        nu: nu_st,
        omega: omega_st,
    }
}

/// Strict inverse twist `s^\vee` (satisfying `s^\vee * s == e_G` identically and
/// `s * s^\vee ~ e_G` modulo gauge!).
pub fn invert_kawasumi_twist(
    group: &FiniteAbelianGroup,
    s: &KawasumiTwistF2,
) -> KawasumiTwistF2 {
    let n = group.order;
    let mut rho_v = vec![0u8; n];
    let mut x = vec![0u8; n];
    for g in 0..n {
        rho_v[g] = (8 - (s.rho[g] & 7)) & 7;
        x[g] = eps_z8(s.rho[g]);
    }
    let mut nu_v = vec![0u8; n * n];
    for g in 0..n {
        for h in 0..n {
            let idx = g * n + h;
            nu_v[idx] = (s.nu[idx] ^ (x[g] & x[h])) & 1;
        }
    }
    let xi_c = group.cup1_2cochains(&nu_v, &s.nu);
    let mut omega_v = vec![0u8; n * n * n];
    for g in 0..n {
        for h in 0..n {
            let xg_xh = x[g] & x[h];
            for l in 0..n {
                let idx = (g * n + h) * n + l;
                let xi = xi_c[idx] ^ (xg_xh & q_z8(s.rho[l]));
                omega_v[idx] = (s.omega[idx] ^ xi) & 1;
            }
        }
    }
    KawasumiTwistF2 {
        rho: rho_v,
        nu: nu_v,
        omega: omega_v,
    }
}

/// Applies WP2 gauge equivalence `(id_G, lambda, beta)` (`lambda[0] == 0`,
/// `beta[0, *] == beta[*, 0] == 0`) to a twist `s`:
///   `nu'    = nu ^ delta(lambda)`
///   `omega' = omega ^ delta(beta) ^ (nu' \smile lambda) ^ (lambda \smile nu)`.
pub fn apply_twist_gauge(
    group: &FiniteAbelianGroup,
    s: &KawasumiTwistF2,
    lambda: &[u8],
    beta: &[u8],
) -> KawasumiTwistF2 {
    let n = group.order;
    assert_eq!(lambda.len(), n);
    assert_eq!(beta.len(), n * n);
    assert_eq!(lambda[0], 0);
    let d_lam = group.delta1(lambda);
    let mut nu_p = vec![0u8; n * n];
    for idx in 0..(n * n) {
        nu_p[idx] = (s.nu[idx] ^ d_lam[idx]) & 1;
    }
    let d_beta = group.delta2(beta);
    let mut omega_p = vec![0u8; n * n * n];
    for g in 0..n {
        for h in 0..n {
            let gh_idx = g * n + h;
            for l in 0..n {
                let idx = gh_idx * n + l;
                let cup_terms = ((nu_p[gh_idx] & 1) & (lambda[l] & 1))
                    ^ ((lambda[g] & 1) & (s.nu[h * n + l] & 1));
                omega_p[idx] = (s.omega[idx] ^ d_beta[idx] ^ cup_terms) & 1;
            }
        }
    }
    KawasumiTwistF2 {
        rho: s.rho.clone(),
        nu: nu_p,
        omega: omega_p,
    }
}

/// Exact GF(2) RREF solver testing whether `[s] == [t]` in `T_k(G)` modulo WP2 gauge.
pub fn are_twists_gauge_equivalent(
    group: &FiniteAbelianGroup,
    s: &KawasumiTwistF2,
    t: &KawasumiTwistF2,
) -> bool {
    let n = group.order;
    if s.rho != t.rho {
        return false;
    }
    let n_lam_vars = n - 1;
    let n_eq_nu = n * n;

    // 1. Solve delta1(lambda) == s.nu ^ t.nu over GF(2) (augmented matrix n_eq_nu x (n_lam_vars + 1))
    let mut aug = vec![vec![0u8; n_lam_vars + 1]; n_eq_nu];
    for col in 0..n_lam_vars {
        let mut e = vec![0u8; n];
        e[col + 1] = 1;
        let de = group.delta1(&e);
        for row in 0..n_eq_nu {
            aug[row][col] = de[row] & 1;
        }
    }
    for row in 0..n_eq_nu {
        aug[row][n_lam_vars] = (s.nu[row] ^ t.nu[row]) & 1;
    }

    let mut piv_cols: Vec<usize> = Vec::new();
    let mut r0 = 0usize;
    for col in 0..n_lam_vars {
        let mut found = None;
        for r in r0..n_eq_nu {
            if aug[r][col] != 0 {
                found = Some(r);
                break;
            }
        }
        if let Some(p) = found {
            aug.swap(r0, p);
            let prow = aug[r0].clone();
            for r in 0..n_eq_nu {
                if r != r0 && aug[r][col] != 0 {
                    for c in col..=n_lam_vars {
                        aug[r][c] ^= prow[c];
                    }
                }
            }
            piv_cols.push(col);
            r0 += 1;
        }
    }
    for r in r0..n_eq_nu {
        if aug[r][n_lam_vars] != 0 {
            return false;
        }
    }

    let mut u0 = vec![0u8; n_lam_vars];
    for (idx, &pc) in piv_cols.iter().enumerate() {
        u0[pc] = aug[idx][n_lam_vars];
    }
    let mut ker_vecs: Vec<Vec<u8>> = Vec::new();
    for fc in 0..n_lam_vars {
        if !piv_cols.contains(&fc) {
            let mut kv = vec![0u8; n_lam_vars];
            kv[fc] = 1;
            for (idx, &pc) in piv_cols.iter().enumerate() {
                kv[pc] = aug[idx][fc];
            }
            ker_vecs.push(kv);
        }
    }

    // 2. Build RREF rowspace of B^3(G, F_2) = delta2(C^2_norm(G, F_2)) packed in u64 words
    let len3 = n * n * n;
    let nw3 = (len3 + 63) >> 6;
    let mut b3_pivs: Vec<(usize, Vec<u64>)> = Vec::new();
    for i in 1..n {
        for j in 1..n {
            let mut b = vec![0u8; n * n];
            b[i * n + j] = 1;
            let db = group.delta2(&b);
            let mut v = vec![0u64; nw3];
            for k in 0..len3 {
                if db[k] != 0 {
                    v[k >> 6] |= 1u64 << (k & 63);
                }
            }
            for &(pc, ref prow) in &b3_pivs {
                if ((v[pc >> 6] >> (pc & 63)) & 1) != 0 {
                    for w in 0..nw3 {
                        v[w] ^= prow[w];
                    }
                }
            }
            let mut first_nz = None;
            for w in 0..nw3 {
                if v[w] != 0 {
                    first_nz = Some((w << 6) + (v[w].trailing_zeros() as usize));
                    break;
                }
            }
            if let Some(pc) = first_nz {
                for entry in &mut b3_pivs {
                    if ((entry.1[pc >> 6] >> (pc & 63)) & 1) != 0 {
                        for w in 0..nw3 {
                            entry.1[w] ^= v[w];
                        }
                    }
                }
                b3_pivs.push((pc, v));
                b3_pivs.sort_by_key(|x| x.0);
            }
        }
    }

    // 3. Iterate over affine solutions lambda in C^1_norm (for |G| <= 32, dim H^1 <= 5 -> <= 32 masks)
    assert!(ker_vecs.len() <= 16, "H^1 kernel too large for affine enumeration");
    let num_masks = 1usize << ker_vecs.len();
    for mask in 0..num_masks {
        let mut u = u0.clone();
        for (bit, kv) in ker_vecs.iter().enumerate() {
            if ((mask >> bit) & 1) != 0 {
                for c in 0..n_lam_vars {
                    u[c] ^= kv[c];
                }
            }
        }
        let mut lam = vec![0u8; n];
        lam[1..].copy_from_slice(&u);

        let mut target = vec![0u64; nw3];
        for g in 0..n {
            for h in 0..n {
                let gh_idx = g * n + h;
                for l in 0..n {
                    let idx = gh_idx * n + l;
                    let bit = (t.omega[idx]
                        ^ s.omega[idx]
                        ^ (t.nu[gh_idx] & lam[l])
                        ^ (lam[g] & s.nu[h * n + l]))
                        & 1;
                    if bit != 0 {
                        target[idx >> 6] |= 1u64 << (idx & 63);
                    }
                }
            }
        }
        for &(pc, ref prow) in &b3_pivs {
            if ((target[pc >> 6] >> (pc & 63)) & 1) != 0 {
                for w in 0..nw3 {
                    target[w] ^= prow[w];
                }
            }
        }
        if target.iter().all(|&w| w == 0) {
            return true;
        }
    }
    false
}

// ============================================================================
// SECTION 2: Descending-Pivot LinearBasis512 & Low-RAM GL(d, F_2) Invariants
// ============================================================================

/// Descending-pivot RREF basis in `F_2^d` (`d <= 512`).
/// Iterates across ALL stored pivots on `reduce_quotient`, defeating the
/// MSB-only interior-pivot leak trap (Stage 13-13F Summary Section 2.2).
#[derive(Clone, Debug)]
pub struct LinearBasis512 {
    pub piv_cols: Vec<usize>,
    pub piv_vecs: Vec<BitVec512>,
}

impl LinearBasis512 {
    pub fn new() -> Self {
        Self {
            piv_cols: Vec::new(),
            piv_vecs: Vec::new(),
        }
    }

    #[inline(always)]
    pub fn rank(&self) -> usize {
        self.piv_cols.len()
    }

    #[inline]
    pub fn reduce_quotient(&self, mut v: BitVec512) -> BitVec512 {
        for r in 0..self.piv_cols.len() {
            if v.get(self.piv_cols[r]) {
                v.xor_assign(&self.piv_vecs[r]);
            }
        }
        v
    }

    pub fn insert(&mut self, v_in: BitVec512) -> bool {
        let v = self.reduce_quotient(v_in);
        let msb = match v.highest_set_bit() {
            Some(b) => b,
            None => return false,
        };
        for r in 0..self.piv_cols.len() {
            if self.piv_vecs[r].get(msb) {
                self.piv_vecs[r].xor_assign(&v);
            }
        }
        let mut pos = self.piv_cols.len();
        while pos > 0 && self.piv_cols[pos - 1] < msb {
            pos -= 1;
        }
        self.piv_cols.insert(pos, msb);
        self.piv_vecs.insert(pos, v);
        true
    }
}

/// Dynamic-capacity RREF basis of `d x d` operators in `gl_d(F_2)`.
/// Dynamically grows `Vec` storage so non-central scalar extensions with
/// `dim 2-Closure > d + 64` (e.g., `323` or `425` at `d = 255`) never overflow.
#[derive(Clone, Debug)]
pub struct OperatorBasisGF2 {
    pub n_words: usize,
    pub piv_cols: Vec<usize>,
    pub rows: Vec<Vec<u64>>,
}

impl OperatorBasisGF2 {
    pub fn new(d: usize) -> Self {
        Self {
            n_words: (d * d + 63) >> 6,
            piv_cols: Vec::new(),
            rows: Vec::new(),
        }
    }

    #[inline(always)]
    pub fn rank(&self) -> usize {
        self.piv_cols.len()
    }

    pub fn reduce_in_place(&self, v: &mut [u64]) {
        let nw = self.n_words;
        for r in 0..self.piv_cols.len() {
            let pc = self.piv_cols[r];
            if ((v[pc >> 6] >> (pc & 63)) & 1) != 0 {
                let prow = &self.rows[r];
                for w in 0..nw {
                    v[w] ^= prow[w];
                }
            }
        }
    }

    pub fn insert(&mut self, mut v: Vec<u64>) -> bool {
        assert_eq!(v.len(), self.n_words);
        self.reduce_in_place(&mut v);
        let mut msb_opt = None;
        for w in (0..self.n_words).rev() {
            if v[w] != 0 {
                msb_opt = Some((w << 6) + 63 - (v[w].leading_zeros() as usize));
                break;
            }
        }
        let msb = match msb_opt {
            Some(b) => b,
            None => return false,
        };
        let nw = self.n_words;
        for r in 0..self.piv_cols.len() {
            if ((self.rows[r][msb >> 6] >> (msb & 63)) & 1) != 0 {
                for w in 0..nw {
                    self.rows[r][w] ^= v[w];
                }
            }
        }
        let mut pos = self.piv_cols.len();
        while pos > 0 && self.piv_cols[pos - 1] < msb {
            pos -= 1;
        }
        self.piv_cols.insert(pos, msb);
        self.rows.insert(pos, v);
        true
    }
}

/// Compact bit-packed Lie algebra table (`d x d` of `BitVec512`; `4.16 MB` at `d = 255`)
/// for full invariant certification in Discovery Track A.
#[derive(Clone)]
pub struct CompactLieAlgebra {
    pub name: String,
    pub family: String,
    pub track_role: String,
    pub note: String,
    pub d: usize,
    pub table: Vec<BitVec512>,
    /// Optional unpacked multi-index coordinates for automatic abelian grading detection.
    pub coords_hint: Option<Vec<Vec<u16>>>,
    /// Optional explicit etale scalar-extension factor `(base_der_dim, ext_deg)`.
    pub etale_der_hint: Option<(usize, usize)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalAlgebraCertificate {
    pub name: String,
    pub family: String,
    pub track_role: String,
    pub note: String,
    pub d: usize,
    pub alt_error_count: usize,
    pub sym_error_count: usize,
    pub jacobi_error_count: usize,
    pub center_dim: usize,
    pub derived_dim: usize,
    pub min_ideal_dim: usize,
    pub is_simple: bool,
    pub centroid_dim: isize,
    pub is_central_simple: bool,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub kill_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad0: bool,
    pub e4_rk: usize,
    pub frob8: [usize; 8],
    pub wp8: [usize; 8],
    pub series8: [usize; 8],
}

impl CanonicalAlgebraCertificate {
    /// Deterministic `GL(d, F_2)`-invariant canonical key.
    pub fn canonical_signature_key(&self) -> String {
        format!(
            "d={}|cent={}|der={}|2cl={}|kill={}|min2={}|q2r0={}|e4={}|frob={:?}|wp={:?}|ser={:?}",
            self.d,
            self.centroid_dim,
            self.der_dim,
            self.two_closure_dim,
            self.kill_rk,
            self.minor2_rk,
            self.q2_rad0,
            self.e4_rk,
            self.frob8,
            self.wp8,
            self.series8
        )
    }
}

impl CompactLieAlgebra {
    pub fn zero(name: &str, family: &str, track_role: &str, note: &str, d: usize) -> Self {
        assert!(d <= 512);
        Self {
            name: name.to_string(),
            family: family.to_string(),
            track_role: track_role.to_string(),
            note: note.to_string(),
            d,
            table: vec![BitVec512::zero(); d * d],
            coords_hint: None,
            etale_der_hint: None,
        }
    }

    pub fn from_procedural<L: ProceduralBitLie>(
        alg: &L,
        name: &str,
        family: &str,
        track_role: &str,
        note: &str,
        coords_hint: Option<Vec<Vec<u16>>>,
    ) -> Self {
        let d = alg.dim();
        let mut out = Self::zero(name, family, track_role, note, d);
        out.coords_hint = coords_hint;
        for i in 0..d {
            for j in (i + 1)..d {
                let br = alg.bracket_basis(i, j);
                out.table[i * d + j] = br;
                out.table[j * d + i] = br;
            }
        }
        out
    }

    #[inline(always)]
    pub fn set_sym_bracket_bit(&mut self, i: usize, j: usize, m: usize) {
        if i == j {
            return;
        }
        let d = self.d;
        self.table[i * d + j].flip(m);
        self.table[j * d + i].flip(m);
    }

    #[inline]
    pub fn ad_apply(&self, x: usize, v: &BitVec512) -> BitVec512 {
        let d = self.d;
        let row_off = x * d;
        let mut out = BitVec512::zero();
        let nw = (d + 63) >> 6;
        for wi in 0..nw {
            let mut bits = v.words[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                let y = (wi << 6) + b;
                if y < d {
                    out.xor_assign(&self.table[row_off + y]);
                }
                bits &= bits - 1;
            }
        }
        out
    }

    #[inline]
    pub fn bracket_vecs(&self, u: &BitVec512, v: &BitVec512) -> BitVec512 {
        let d = self.d;
        let mut acc = BitVec512::zero();
        let nw = (d + 63) >> 6;
        for wi in 0..nw {
            let mut bits = v.words[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                let j = (wi << 6) + b;
                if j < d {
                    // [u, e_j] == [e_j, u] by symmetry
                    let t = self.ad_apply(j, u);
                    acc.xor_assign(&t);
                }
                bits &= bits - 1;
            }
        }
        acc
    }

    /// Exact `O(d^3)` alternating, symmetry, and Jacobi check.
    pub fn check_axioms(&self) -> (usize, usize, usize) {
        let d = self.d;
        let mut alt_err = 0usize;
        let mut sym_err = 0usize;
        let mut jac_err = 0usize;

        for i in 0..d {
            if !self.table[i * d + i].is_zero() {
                alt_err += 1;
            }
            for j in (i + 1)..d {
                if self.table[i * d + j] != self.table[j * d + i] {
                    sym_err += 1;
                }
            }
        }
        for i in 0..d {
            for j in (i + 1)..d {
                let ij = self.table[i * d + j];
                for k in (j + 1)..d {
                    let jk = self.table[j * d + k];
                    let ki = self.table[k * d + i];
                    let mut tot = self.ad_apply(k, &ij);
                    tot.xor_assign(&self.ad_apply(i, &jk));
                    tot.xor_assign(&self.ad_apply(j, &ki));
                    if !tot.is_zero() {
                        jac_err += 1;
                    }
                }
            }
        }
        (alt_err, sym_err, jac_err)
    }

    /// MeatAxe 1-generator ideal BFS spin across all `d` basis elements, plus
    /// exact `center_dim` and `derived_dim`.
    pub fn check_meataxe_simplicity(&self) -> (usize, usize, usize, bool) {
        let d = self.d;
        let mut der_b = LinearBasis512::new();
        for i in 0..d {
            for j in (i + 1)..d {
                let br = self.table[i * d + j];
                if !br.is_zero() {
                    der_b.insert(br);
                }
            }
        }
        let derived_dim = der_b.rank();

        let mut cen_eq = LinearBasis512::new();
        for i in 0..d {
            for k in 0..d {
                let mut eq = BitVec512::zero();
                for j in 0..d {
                    if self.table[i * d + j].get(k) {
                        eq.set(j);
                    }
                }
                if !eq.is_zero() {
                    cen_eq.insert(eq);
                }
            }
        }
        let center_dim = d - cen_eq.rank();

        let mut min_ideal = d + 1;
        let mut queue = Vec::with_capacity(d);
        for start in 0..d {
            let mut id_b = LinearBasis512::new();
            queue.clear();
            let e0 = BitVec512::basis(start);
            id_b.insert(e0);
            queue.push(e0);
            let mut qh = 0usize;
            while qh < queue.len() && id_b.rank() < d {
                let cur = queue[qh];
                qh += 1;
                for x in 0..d {
                    let img = self.ad_apply(x, &cur);
                    if !img.is_zero() {
                        let red = id_b.reduce_quotient(img);
                        if !red.is_zero() {
                            id_b.insert(red);
                            queue.push(red);
                            if id_b.rank() == d {
                                break;
                            }
                        }
                    }
                }
            }
            if id_b.rank() < min_ideal {
                min_ideal = id_b.rank();
            }
        }
        let is_simple = d > 1 && center_dim == 0 && derived_dim == d && min_ideal == d;
        (center_dim, derived_dim, min_ideal, is_simple)
    }

    /// Fast spanning-tree centroid solver (`O(d^3 / 64)`):
    /// On any simple `ad(g)`-module generated from `e_0`, every `T in Gamma(g)`
    /// is uniquely determined by `w = T(e_0) in F_2^d`.
    pub fn compute_centroid_dim(&self) -> isize {
        let d = self.d;
        let mut span_b = LinearBasis512::new();
        let mut u_vecs = vec![BitVec512::zero(); d];
        let mut parent = vec![0usize; d];
        let mut op_x = vec![0usize; d];

        let e0 = BitVec512::basis(0);
        span_b.insert(e0);
        u_vecs[0] = e0;
        let mut count = 1usize;
        let mut qh = 0usize;
        while qh < count && count < d {
            let cur = u_vecs[qh];
            for x in 0..d {
                if count >= d {
                    break;
                }
                let img = self.ad_apply(x, &cur);
                let red = span_b.reduce_quotient(img);
                if !red.is_zero() {
                    span_b.insert(img);
                    u_vecs[count] = img;
                    parent[count] = qh;
                    op_x[count] = x;
                    count += 1;
                }
            }
            qh += 1;
        }
        if count < d {
            return -1;
        }

        // Invert basis U (row r = u_vecs[r]) over GF(2)
        let mut u_mat = u_vecs.clone();
        let mut u_inv = vec![BitVec512::zero(); d];
        for r in 0..d {
            u_inv[r].set(r);
        }
        for col in 0..d {
            let mut piv = col;
            while piv < d && !u_mat[piv].get(col) {
                piv += 1;
            }
            assert!(piv < d, "Spanning tree basis must be invertible");
            if piv != col {
                u_mat.swap(col, piv);
                u_inv.swap(col, piv);
            }
            let p_u = u_mat[col];
            let p_inv = u_inv[col];
            for r in 0..d {
                if r != col && u_mat[r].get(col) {
                    u_mat[r].xor_assign(&p_u);
                    u_inv[r].xor_assign(&p_inv);
                }
            }
        }

        // Precompute T^{(b)}(e_j) for b = 0..d-1, j = 0..d-1
        let mut t_e = vec![BitVec512::zero(); d * d];
        let mut t_u = vec![BitVec512::zero(); d];
        for b in 0..d {
            t_u[0] = BitVec512::basis(b);
            for r in 1..d {
                let prev = t_u[parent[r]];
                t_u[r] = self.ad_apply(op_x[r], &prev);
            }
            for j in 0..d {
                let mut acc = BitVec512::zero();
                for r in 0..d {
                    if u_inv[j].get(r) {
                        acc.xor_assign(&t_u[r]);
                    }
                }
                t_e[b * d + j] = acc;
            }
        }

        let mut eq_b = LinearBasis512::new();
        let nw = (d + 63) >> 6;
        let mut diff_cols = vec![BitVec512::zero(); d];
        for x in 0..d {
            if eq_b.rank() >= d - 1 {
                break;
            }
            for j in 0..d {
                if eq_b.rank() >= d - 1 {
                    break;
                }
                let br = self.table[x * d + j];
                let mut any_nz = false;
                for b in 0..d {
                    let mut t_br = BitVec512::zero();
                    for wi in 0..nw {
                        let mut bits = br.words[wi];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            let m = (wi << 6) + bit;
                            t_br.xor_assign(&t_e[b * d + m]);
                            bits &= bits - 1;
                        }
                    }
                    let ad_tj = self.ad_apply(x, &t_e[b * d + j]);
                    t_br.xor_assign(&ad_tj);
                    if !t_br.is_zero() {
                        any_nz = true;
                    }
                    diff_cols[b] = t_br;
                }
                if any_nz {
                    for k in 0..d {
                        let mut row_eq = BitVec512::zero();
                        for b in 0..d {
                            if diff_cols[b].get(k) {
                                row_eq.set(b);
                            }
                        }
                        if !row_eq.is_zero() {
                            eq_b.insert(row_eq);
                        }
                    }
                }
            }
        }
        (d - eq_b.rank()) as isize
    }

    /// `O(d^3 / 64)` computation of `KillRk`, `Minor2Rk` (`B_{q2}(A,B) = (Tr(A)&Tr(B)) ^ Tr(AB)`),
    /// `q2Rad0` (`q_2|_{Rad(B_{q2})} == 0`), and `E4Rk` (`rank Tr(ad_x^2 ad_y^2)`).
    pub fn compute_trace_forms(&self) -> (usize, usize, bool, usize) {
        let d = self.d;
        let mut c_rows = vec![BitVec512::zero(); d * d];
        let mut tr1 = vec![0u8; d];
        let mut q2_diag = vec![0u8; d];

        for i in 0..d {
            let mut t = 0u8;
            for j in 0..d {
                let col_j = self.table[i * d + j];
                for m in 0..d {
                    if col_j.get(m) {
                        c_rows[i * d + m].set(j);
                    }
                }
                if col_j.get(j) {
                    t ^= 1;
                }
            }
            tr1[i] = t;
            let mut q2 = 0u8;
            for u in 0..d {
                let muu = self.table[i * d + u].get(u) as u8;
                for v in (u + 1)..d {
                    let mvv = self.table[i * d + v].get(v) as u8;
                    let muv = self.table[i * d + v].get(u) as u8;
                    let mvu = self.table[i * d + u].get(v) as u8;
                    q2 ^= (muu & mvv) ^ (muv & mvu);
                }
            }
            q2_diag[i] = q2;
        }

        let mut kill_b = LinearBasis512::new();
        let mut min2_b = LinearBasis512::new();
        let mut min2_rows = vec![BitVec512::zero(); d];

        for i in 0..d {
            let mut krow = BitVec512::zero();
            let mut mrow = BitVec512::zero();
            for j in 0..d {
                let mut trab = 0u8;
                for u in 0..d {
                    trab ^= self.table[i * d + u].dot_parity(&c_rows[j * d + u]);
                }
                if trab != 0 {
                    krow.set(j);
                }
                let bq2 = ((tr1[i] & tr1[j]) ^ trab) & 1;
                if bq2 != 0 {
                    mrow.set(j);
                }
            }
            min2_rows[i] = mrow;
            if !krow.is_zero() {
                kill_b.insert(krow);
            }
            if !mrow.is_zero() {
                min2_b.insert(mrow);
            }
        }

        let mut is_piv = vec![false; d];
        for &pc in &min2_b.piv_cols {
            is_piv[pc] = true;
        }
        let mut q2_rad0 = true;
        for fc in 0..d {
            if !is_piv[fc] {
                let mut v = BitVec512::basis(fc);
                for r in 0..min2_b.rank() {
                    if min2_b.piv_vecs[r].get(fc) {
                        v.set(min2_b.piv_cols[r]);
                    }
                }
                let mut val = 0u8;
                for i in 0..d {
                    if v.get(i) {
                        val ^= q2_diag[i];
                        for j in (i + 1)..d {
                            if v.get(j) && min2_rows[i].get(j) {
                                val ^= 1;
                            }
                        }
                    }
                }
                if val != 0 {
                    q2_rad0 = false;
                    break;
                }
            }
        }

        // Engel-4 trace form E4_{i, j} = Tr(ad_{e_i}^2 * ad_{e_j}^2) mod 2
        let mut r2 = vec![BitVec512::zero(); d * d];
        let mut c2 = vec![BitVec512::zero(); d * d];
        for i in 0..d {
            for j in 0..d {
                let col2 = self.ad_apply(i, &self.table[i * d + j]);
                r2[i * d + j] = col2;
                for m in 0..d {
                    if col2.get(m) {
                        c2[i * d + m].set(j);
                    }
                }
            }
        }
        let mut e4_b = LinearBasis512::new();
        for i in 0..d {
            let mut erow = BitVec512::zero();
            for j in 0..d {
                let mut tr2 = 0u8;
                for u in 0..d {
                    tr2 ^= r2[i * d + u].dot_parity(&c2[j * d + u]);
                }
                if tr2 != 0 {
                    erow.set(j);
                }
            }
            if !erow.is_zero() {
                e4_b.insert(erow);
            }
        }

        (kill_b.rank(), min2_b.rank(), q2_rad0, e4_b.rank())
    }

    /// Computes `two_closure_dim`, `Frob[0..8]`, `WP[0..8]`, and `Series[0..8]`.
    pub fn compute_frob_and_weisfeiler(&self) -> (usize, [usize; 8], [usize; 8], [usize; 8]) {
        let d = self.d;
        let mut v_basis = OperatorBasisGF2::new(d);
        let nw_op = v_basis.n_words;

        let pack_cols = |cols: &[BitVec512]| -> Vec<u64> {
            let mut out = vec![0u64; nw_op];
            for j in 0..d {
                for m in 0..d {
                    if cols[j].get(m) {
                        let bit = j * d + m;
                        out[bit >> 6] |= 1u64 << (bit & 63);
                    }
                }
            }
            out
        };

        let square_cols = |in_cols: &[BitVec512]| -> Vec<BitVec512> {
            let mut out = vec![BitVec512::zero(); d];
            let nw = (d + 63) >> 6;
            for j in 0..d {
                let mut acc = BitVec512::zero();
                let c = &in_cols[j];
                for wi in 0..nw {
                    let mut bits = c.words[wi];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        let k = (wi << 6) + b;
                        if k < d {
                            acc.xor_assign(&in_cols[k]);
                        }
                        bits &= bits - 1;
                    }
                }
                out[j] = acc;
            }
            out
        };

        let mut cur_powers = self.table.clone();
        for i in 0..d {
            v_basis.insert(pack_cols(&cur_powers[(i * d)..((i + 1) * d)]));
        }
        let v0_dim = v_basis.rank();
        let v0_basis = v_basis.clone();

        let mut phi1_rem = vec![vec![0u64; nw_op]; d];
        let mut phi2_rem = vec![vec![0u64; nw_op]; d];
        let mut phi3_rem = vec![vec![0u64; nw_op]; d];
        let mut frob8 = [0usize; 8];

        for step in 1..=8 {
            for i in 0..d {
                let sq = square_cols(&cur_powers[(i * d)..((i + 1) * d)]);
                cur_powers[(i * d)..((i + 1) * d)].copy_from_slice(&sq);
            }
            for i in 0..d {
                let packed = pack_cols(&cur_powers[(i * d)..((i + 1) * d)]);
                if step <= 3 {
                    let mut rem = packed.clone();
                    v0_basis.reduce_in_place(&mut rem);
                    if step == 1 {
                        phi1_rem[i] = rem;
                    } else if step == 2 {
                        phi2_rem[i] = rem;
                    } else {
                        phi3_rem[i] = rem;
                    }
                }
                v_basis.insert(packed);
            }
            frob8[step - 1] = v_basis.rank() - v0_dim;
        }

        loop {
            let prev_rk = v_basis.rank();
            for i in 0..d {
                let sq = square_cols(&cur_powers[(i * d)..((i + 1) * d)]);
                cur_powers[(i * d)..((i + 1) * d)].copy_from_slice(&sq);
            }
            for i in 0..d {
                v_basis.insert(pack_cols(&cur_powers[(i * d)..((i + 1) * d)]));
            }
            if v_basis.rank() == prev_rk {
                break;
            }
        }
        let two_closure_dim = v_basis.rank();

        // Kernel helper: given subspace basis `sub_vecs` and operator images `op_imgs[a]`
        let kernel_on_subspace = |sub_vecs: &[BitVec512], op_imgs: &[Vec<u64>]| -> LinearBasis512 {
            let mut out_b = LinearBasis512::new();
            let s_dim = sub_vecs.len();
            if s_dim == 0 {
                return out_b;
            }
            let mut eq_b = LinearBasis512::new();
            for w in 0..nw_op {
                let mut active = 0u64;
                for a in 0..s_dim {
                    active |= op_imgs[a][w];
                }
                while active != 0 {
                    let b = active.trailing_zeros() as usize;
                    let mut eq = BitVec512::zero();
                    for a in 0..s_dim {
                        if ((op_imgs[a][w] >> b) & 1) != 0 {
                            eq.set(a);
                        }
                    }
                    if !eq.is_zero() {
                        eq_b.insert(eq);
                    }
                    active &= active - 1;
                }
            }
            let mut is_p = vec![false; s_dim];
            for &pc in &eq_b.piv_cols {
                is_p[pc] = true;
            }
            for fc in 0..s_dim {
                if !is_p[fc] {
                    let mut vec = sub_vecs[fc];
                    for r in 0..eq_b.rank() {
                        if eq_b.piv_vecs[r].get(fc) {
                            vec.xor_assign(&sub_vecs[eq_b.piv_cols[r]]);
                        }
                    }
                    out_b.insert(vec);
                }
            }
            out_b
        };

        // Transporter {x in A : [x, B] <= T}
        let transporter = |a_vecs: &[BitVec512], b_vecs: &[BitVec512], tgt: &LinearBasis512| -> LinearBasis512 {
            let mut out_b = LinearBasis512::new();
            let na = a_vecs.len();
            let nb = b_vecs.len();
            if na == 0 {
                return out_b;
            }
            let mut eq_b = LinearBasis512::new();
            let mut rem_a = vec![BitVec512::zero(); na];
            for b in 0..nb {
                if eq_b.rank() >= na {
                    break;
                }
                let mut any = false;
                for a in 0..na {
                    let prod = self.bracket_vecs(&a_vecs[a], &b_vecs[b]);
                    let red = tgt.reduce_quotient(prod);
                    if !red.is_zero() {
                        any = true;
                    }
                    rem_a[a] = red;
                }
                if any {
                    for k in 0..d {
                        let mut eq = BitVec512::zero();
                        for a in 0..na {
                            if rem_a[a].get(k) {
                                eq.set(a);
                            }
                        }
                        if !eq.is_zero() {
                            eq_b.insert(eq);
                        }
                    }
                }
            }
            let mut is_p = vec![false; na];
            for &pc in &eq_b.piv_cols {
                is_p[pc] = true;
            }
            for fc in 0..na {
                if !is_p[fc] {
                    let mut vec = a_vecs[fc];
                    for r in 0..eq_b.rank() {
                        if eq_b.piv_vecs[r].get(fc) {
                            vec.xor_assign(&a_vecs[eq_b.piv_cols[r]]);
                        }
                    }
                    out_b.insert(vec);
                }
            }
            out_b
        };

        let comm_dim = |a_vecs: &[BitVec512], b_vecs: &[BitVec512], same: bool| -> usize {
            let mut cb = LinearBasis512::new();
            for a in 0..a_vecs.len() {
                let start_b = if same { a + 1 } else { 0 };
                for b in start_b..b_vecs.len() {
                    let prod = self.bracket_vecs(&a_vecs[a], &b_vecs[b]);
                    if !prod.is_zero() {
                        cb.insert(prod);
                    }
                }
            }
            cb.rank()
        };

        let full_basis: Vec<BitVec512> = (0..d).map(BitVec512::basis).collect();
        let u1_b = kernel_on_subspace(&full_basis, &phi1_rem);
        let u1_vecs = u1_b.piv_vecs.clone();
        let n1_b = transporter(&u1_vecs, &full_basis, &u1_b);
        let w1_b = transporter(&u1_vecs, &u1_vecs, &u1_b);
        let n1_vecs = n1_b.piv_vecs.clone();
        let w1_vecs = w1_b.piv_vecs.clone();

        let eval_phi_on_vecs = |vecs: &[BitVec512], prem: &[Vec<u64>]| -> Vec<Vec<u64>> {
            let mut imgs = vec![vec![0u64; nw_op]; vecs.len()];
            for (a, v) in vecs.iter().enumerate() {
                for i in 0..d {
                    if v.get(i) {
                        for w in 0..nw_op {
                            imgs[a][w] ^= prem[i][w];
                        }
                    }
                }
            }
            imgs
        };

        let u2_b = kernel_on_subspace(&w1_vecs, &eval_phi_on_vecs(&w1_vecs, &phi2_rem));
        let u2_vecs = u2_b.piv_vecs.clone();
        let w2_b = transporter(&u2_vecs, &u2_vecs, &u2_b);
        let w2_vecs = w2_b.piv_vecs.clone();

        let u3_b = kernel_on_subspace(&w2_vecs, &eval_phi_on_vecs(&w2_vecs, &phi3_rem));
        let u3_vecs = u3_b.piv_vecs.clone();
        let w3_b = transporter(&u3_vecs, &u3_vecs, &u3_b);

        let zero_b = LinearBasis512::new();
        let z_u1 = transporter(&u1_vecs, &u1_vecs, &zero_b).rank();
        let z_n1 = transporter(&n1_vecs, &n1_vecs, &zero_b).rank();
        let z_w1 = transporter(&w1_vecs, &w1_vecs, &zero_b).rank();
        let zl_u1 = transporter(&full_basis, &u1_vecs, &zero_b).rank();

        let wp8 = [
            u1_b.rank(),
            n1_b.rank(),
            w1_b.rank(),
            comm_dim(&u1_vecs, &u1_vecs, true),
            u2_b.rank(),
            w2_b.rank(),
            u3_b.rank(),
            w3_b.rank(),
        ];
        let series8 = [
            comm_dim(&n1_vecs, &n1_vecs, true),
            comm_dim(&w1_vecs, &w1_vecs, true),
            comm_dim(&u1_vecs, &n1_vecs, false),
            comm_dim(&u1_vecs, &w1_vecs, false),
            z_u1,
            z_n1,
            z_w1,
            zl_u1,
        ];

        (two_closure_dim, frob8, wp8, series8)
    }

    /// Solves `dim Der(g)` over `GF(2)` using an explicit abelian group grading
    /// `(deg, group)` (`Der(g) = \bigoplus_{\gamma in G} Der_\gamma(g)`).
    /// Returns `None` if `deg` is not a valid grading of `self`.
    pub fn compute_der_dim_group_graded(
        &self,
        deg: &[usize],
        group: &FiniteAbelianGroup,
    ) -> Option<usize> {
        let d = self.d;
        if deg.len() != d {
            return None;
        }
        for i in 0..d {
            for j in (i + 1)..d {
                let target_g = group.add(deg[i], deg[j]);
                let br = self.table[i * d + j];
                for m in 0..d {
                    if br.get(m) && deg[m] != target_g {
                        return None;
                    }
                }
            }
        }

        let n_buckets = group.order;
        let mut total_der_dim = 0usize;
        let mut var_map = vec![usize::MAX; d * d];

        for gamma in 0..n_buckets {
            var_map.fill(usize::MAX);
            let mut nvars = 0usize;
            for j in 0..d {
                let dm = group.add(deg[j], gamma);
                for m in 0..d {
                    if deg[m] == dm {
                        var_map[j * d + m] = nvars;
                        nvars += 1;
                    }
                }
            }
            if nvars == 0 {
                continue;
            }
            let nwords = (nvars + 63) >> 6;
            let mut piv_row: Vec<usize> = vec![usize::MAX; nvars];
            let mut basis: Vec<Vec<u64>> = Vec::new();
            let mut eq = vec![0u64; nwords];

            for i in 0..d {
                for j in (i + 1)..d {
                    let ij_deg = group.add(deg[i], deg[j]);
                    let out_deg = group.add(ij_deg, gamma);
                    let br_ij = self.table[i * d + j];
                    for m in 0..d {
                        if deg[m] != out_deg {
                            continue;
                        }
                        eq.fill(0);
                        let mut nz = false;
                        for u in 0..d {
                            if br_ij.get(u) {
                                let v = var_map[u * d + m];
                                if v != usize::MAX {
                                    eq[v >> 6] ^= 1u64 << (v & 63);
                                    nz = true;
                                }
                            }
                            if self.table[u * d + j].get(m) {
                                let v = var_map[i * d + u];
                                if v != usize::MAX {
                                    eq[v >> 6] ^= 1u64 << (v & 63);
                                    nz = true;
                                }
                            }
                            if self.table[i * d + u].get(m) {
                                let v = var_map[j * d + u];
                                if v != usize::MAX {
                                    eq[v >> 6] ^= 1u64 << (v & 63);
                                    nz = true;
                                }
                            }
                        }
                        if !nz {
                            continue;
                        }
                        let mut first_col = None;
                        'scan: for w in 0..nwords {
                            while eq[w] != 0 {
                                let b = eq[w].trailing_zeros() as usize;
                                let col = (w << 6) + b;
                                let pr = piv_row[col];
                                if pr != usize::MAX {
                                    let prow = &basis[pr];
                                    for ww in w..nwords {
                                        eq[ww] ^= prow[ww];
                                    }
                                } else {
                                    first_col = Some(col);
                                    break 'scan;
                                }
                            }
                        }
                        if let Some(col) = first_col {
                            piv_row[col] = basis.len();
                            basis.push(eq.clone());
                        }
                    }
                }
            }
            total_der_dim += nvars - basis.len();
        }
        Some(total_der_dim)
    }

    /// Automatic low-RAM exact `dim Der(g)` solver (`< 64 MB` RSS even at `d = 255`).
    pub fn compute_der_dim(&self) -> usize {
        if let Some((base_der, ext_k)) = self.etale_der_hint {
            return base_der * ext_k;
        }
        let d = self.d;
        if let Some(ref coords) = self.coords_hint {
            if coords.len() == d && !coords[0].is_empty() {
                let d_vars = coords[0].len();
                let mut nz_triples: Vec<(usize, usize, usize)> = Vec::new();
                let nw = (d + 63) >> 6;
                for i in 0..d {
                    for j in (i + 1)..d {
                        let br = self.table[i * d + j];
                        for wi in 0..nw {
                            let mut bits = br.words[wi];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                nz_triples.push((i, j, (wi << 6) + b));
                                bits &= bits - 1;
                            }
                        }
                    }
                }
                let check_char = |vals: &[usize], mod_v: usize| -> bool {
                    for &(i, j, m) in &nz_triples {
                        if (vals[i] + vals[j] + mod_v - (vals[m] % mod_v)) % mod_v != 0 {
                            return false;
                        }
                    }
                    true
                };

                let mut chosen: Vec<(Vec<usize>, usize)> = Vec::new();
                let mut total_buckets = 1usize;
                let mut used_vars = vec![false; d_vars];

                for r in 0..d_vars {
                    for &mod_v in &[32usize, 16, 8, 4, 2] {
                        if total_buckets * mod_v > 64 {
                            continue;
                        }
                        let mut found = false;
                        for sh in 0..mod_v {
                            let vals: Vec<usize> = coords
                                .iter()
                                .map(|ca| ((ca[r] as usize) + mod_v - (sh % mod_v)) % mod_v)
                                .collect();
                            let non_const = vals.iter().any(|&v| v != vals[0]);
                            if non_const && check_char(&vals, mod_v) {
                                chosen.push((vals, mod_v));
                                total_buckets *= mod_v;
                                used_vars[r] = true;
                                found = true;
                                break;
                            }
                        }
                        if found {
                            break;
                        }
                    }
                }
                for u in 0..d_vars {
                    for v in (u + 1)..d_vars {
                        if used_vars[u] && used_vars[v] {
                            continue;
                        }
                        for &mod_v in &[8usize, 4, 2] {
                            if total_buckets * mod_v > 64 {
                                continue;
                            }
                            let mut found = false;
                            for sh in 0..mod_v {
                                let vals: Vec<usize> = coords
                                    .iter()
                                    .map(|ca| {
                                        ((ca[u] as usize) + (ca[v] as usize) + mod_v - (sh % mod_v))
                                            % mod_v
                                    })
                                    .collect();
                                let non_const = vals.iter().any(|&val| val != vals[0]);
                                if non_const && check_char(&vals, mod_v) {
                                    chosen.push((vals, mod_v));
                                    total_buckets *= mod_v;
                                    used_vars[u] = true;
                                    used_vars[v] = true;
                                    found = true;
                                    break;
                                }
                            }
                            if found {
                                break;
                            }
                        }
                    }
                }
                if total_buckets >= 2 {
                    let moduli: Vec<usize> = chosen.iter().map(|c| c.1).collect();
                    let grp = FiniteAbelianGroup::new(&moduli);
                    let mut deg = vec![0usize; d];
                    for i in 0..d {
                        let mut acc = 0usize;
                        for (vals, mv) in &chosen {
                            acc = acc * (*mv) + vals[i];
                        }
                        deg[i] = acc;
                    }
                    if let Some(der) = self.compute_der_dim_group_graded(&deg, &grp) {
                        return der;
                    }
                }
            }
        }

        // Fallback ungraded bitpacked solver (trivial 1-bucket group)
        let trivial_grp = FiniteAbelianGroup::new(&[2]);
        let zero_deg = vec![0usize; d];
        self.compute_der_dim_group_graded(&zero_deg, &trivial_grp)
            .expect("Trivial grading always valid")
    }

    pub fn certify(&self) -> CanonicalAlgebraCertificate {
        let (alt_err, sym_err, jac_err) = self.check_axioms();
        let (center_dim, derived_dim, min_ideal_dim, is_simple) = self.check_meataxe_simplicity();
        let centroid_dim = if is_simple { self.compute_centroid_dim() } else { -1 };
        let (kill_rk, minor2_rk, q2_rad0, e4_rk) = self.compute_trace_forms();
        let (two_closure_dim, frob8, wp8, series8) = self.compute_frob_and_weisfeiler();
        let der_dim = self.compute_der_dim();

        CanonicalAlgebraCertificate {
            name: self.name.clone(),
            family: self.family.clone(),
            track_role: self.track_role.clone(),
            note: self.note.clone(),
            d: self.d,
            alt_error_count: alt_err,
            sym_error_count: sym_err,
            jacobi_error_count: jac_err,
            center_dim,
            derived_dim,
            min_ideal_dim,
            is_simple,
            centroid_dim,
            is_central_simple: centroid_dim == 1,
            der_dim,
            two_closure_dim,
            kill_rk,
            minor2_rk,
            q2_rad0,
            e4_rk,
            frob8,
            wp8,
            series8,
        }
    }
}

// ============================================================================
// SECTION 3: Explicit Witt-Carry 63x63 Isomorphism & Quarantine/Scalar Builders
// ============================================================================

/// Constructs the explicit `63 x 63` characteristic-2 divided-power Witt-carry
/// isomorphism `Psi: H_{I_3}(2,2,2) -> H_{Pi_{12} (+) I_1}(2,2,2)` on
/// `O(3; (2,2,2)) / F_2 * 1` via `(u_0, u_1, u_2) = (x_0 + x_2, x_1 + x_2, x_0 + x_1 + x_2)`
/// where `u^{(2)} = x_a^{(2)} + x_a x_b + x_b^{(2)}` incorporates the binary carry `x_a x_b`.
/// Returns `(rank_psi, bracket_homomorphism_errors)` -- verified `(63, 0)`.
pub fn verify_witt_carry_63x63_isomorphism() -> (usize, usize) {
    let g_i3 = ProceduralCarryPoissonGrid::new(&[2, 2, 2], 0, 0, 0b111, None, 0);
    let g_pi = ProceduralCarryPoissonGrid::new(&[2, 2, 2], 1, 0, 0b100, None, 0);

    let poly_mul_64 = |a: u64, b: u64| -> u64 {
        let mut out = 0u64;
        for ia in 0..64u16 {
            if ((a >> ia) & 1) == 0 {
                continue;
            }
            let ca = g_i3.unpack_monomial(ia);
            for ib in 0..64u16 {
                if ((b >> ib) & 1) == 0 {
                    continue;
                }
                let cb = g_i3.unpack_monomial(ib);
                if let Some(k) = g_i3.mul_unpacked(&ca, &cb) {
                    out ^= 1u64 << k;
                }
            }
        }
        out
    };

    let dp_linear_pow = |supp_mask: u8, k: u16| -> u64 {
        if k == 0 {
            return 1u64;
        }
        let mut out = 0u64;
        for ia in 0..64u16 {
            let ca = g_i3.unpack_monomial(ia);
            if ca[0] + ca[1] + ca[2] == k {
                let mut ok = true;
                for r in 0..3 {
                    if ((supp_mask >> r) & 1) == 0 && ca[r] != 0 {
                        ok = false;
                    }
                }
                if ok {
                    out ^= 1u64 << ia;
                }
            }
        }
        out
    };

    let u0: [u64; 4] = [
        dp_linear_pow(0b101, 0),
        dp_linear_pow(0b101, 1),
        dp_linear_pow(0b101, 2),
        dp_linear_pow(0b101, 3),
    ];
    let u1: [u64; 4] = [
        dp_linear_pow(0b110, 0),
        dp_linear_pow(0b110, 1),
        dp_linear_pow(0b110, 2),
        dp_linear_pow(0b110, 3),
    ];
    let u2: [u64; 4] = [
        dp_linear_pow(0b111, 0),
        dp_linear_pow(0b111, 1),
        dp_linear_pow(0b111, 2),
        dp_linear_pow(0b111, 3),
    ];

    // Columns of Psi: psi_cols[a] (a = 0..62) is a BitVec512 in F_2^{63}
    let mut psi_cols = vec![BitVec512::zero(); 63];
    let mut rref_check = LinearBasis512::new();
    for a in 0..63usize {
        let ca = g_i3.unpack_monomial((a + 1) as u16);
        let p = poly_mul_64(
            poly_mul_64(u0[ca[0] as usize], u1[ca[1] as usize]),
            u2[ca[2] as usize],
        );
        let mut col = BitVec512::zero();
        for m in 1..64usize {
            if ((p >> m) & 1) != 0 {
                col.set(m - 1);
            }
        }
        psi_cols[a] = col;
        rref_check.insert(col);
    }

    let apply_psi = |v: &BitVec512| -> BitVec512 {
        let mut out = BitVec512::zero();
        let mut bits = v.words[0];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            if b < 63 {
                out.xor_assign(&psi_cols[b]);
            }
            bits &= bits - 1;
        }
        out
    };

    let alg_pi = CompactLieAlgebra::from_procedural(&g_pi, "pi", "f", "r", "n", None);
    let mut hom_errors = 0usize;
    for a in 0..63 {
        for b in (a + 1)..63 {
            let lhs = alg_pi.bracket_vecs(&psi_cols[a], &psi_cols[b]);
            let rhs = apply_psi(&g_i3.bracket_basis(a, b));
            if lhs != rhs {
                hom_errors += 1;
            }
        }
    }
    (rref_check.rank(), hom_errors)
}

/// Builds non-central scalar extension `base (x)_{F_2} F_{2^k}` where `irred_poly_mask`
/// encodes `P(t)` (`(irred_poly_mask >> k) & 1 == 1`).
pub fn build_scalar_extension_algebra(
    base: &CompactLieAlgebra,
    ext_deg: usize,
    irred_poly_mask: u128,
    name: &str,
    track_role: &str,
    note: &str,
) -> CompactLieAlgebra {
    let d0 = base.d;
    let d = d0 * ext_deg;
    let base_der = base.compute_der_dim();
    let mut out = CompactLieAlgebra::zero(
        name,
        "Leavitt_ArtinSchreier_ScalarExt",
        track_role,
        note,
        d,
    );
    out.etale_der_hint = Some((base_der, ext_deg));
    let top_bit = 1u128 << ext_deg;

    let gf_mul = |a: u128, b: u128| -> u128 {
        let mut res = 0u128;
        let mut cur = a;
        for bit in 0..ext_deg {
            if ((b >> bit) & 1) != 0 {
                res ^= cur;
            }
            cur <<= 1;
            if (cur & top_bit) != 0 {
                cur ^= irred_poly_mask;
            }
        }
        res
    };

    let mut prod_t = vec![0u128; ext_deg * ext_deg];
    for a in 0..ext_deg {
        for b in 0..ext_deg {
            prod_t[a * ext_deg + b] = gf_mul(1u128 << a, 1u128 << b);
        }
    }

    for i in 0..d0 {
        for j in (i + 1)..d0 {
            let br = base.table[i * d0 + j];
            if br.is_zero() {
                continue;
            }
            for a in 0..ext_deg {
                let ia = i * ext_deg + a;
                for b in 0..ext_deg {
                    let jb = j * ext_deg + b;
                    let pt = prod_t[a * ext_deg + b];
                    for m in 0..d0 {
                        if br.get(m) {
                            for c in 0..ext_deg {
                                if ((pt >> c) & 1) != 0 {
                                    out.set_sym_bracket_bit(ia, jb, m * ext_deg + c);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// Builds the 6 Red-Team / Devil's Advocate non-simple or non-Lie quarantine
/// traps at `d = 63` and `d = 127` (including classical `sl_8(F_2)`, `pgl_8(F_2)`,
/// `(Z/4Z)^2 x (Z/2Z)^2` 2-torsion carry radical, naive global `(1 + x^(tau)) omega_0`,
/// and unrescued height-1 orthogonal grids).
pub fn build_quarantine_trap_candidates() -> Vec<(CompactLieAlgebra, &'static str)> {
    let mut traps = Vec::new();

    // 1. Classical sl_8(F_2) (3-site Artin-Schreier Weyl-Clifford trace-0 commutator, d = 63, Z = 1)
    {
        let mut sl8 = CompactLieAlgebra::zero(
            "Classical_sl8_WeylClifford3_Trace0_d63",
            "Classical_WeylClifford_Commutator",
            "quarantine",
            "center_dim == 1 (I_8 lies in sl_8(F_2) since Tr(I_8) = 8 = 0 mod 2)",
            63,
        );
        let mut off = Vec::new();
        for r in 0..8usize {
            for c in 0..8usize {
                if r != c {
                    off.push((r, c));
                }
            }
        }
        let mut mats = vec![[0u8; 8]; 63];
        for (idx, &(r, c)) in off.iter().enumerate() {
            mats[idx][r] = 1u8 << c;
        }
        for k in 0..7usize {
            mats[56 + k][k] = 1u8 << k;
            mats[56 + k][7] = 1u8 << 7;
        }
        let mul8 = |a: &[u8; 8], b: &[u8; 8]| -> [u8; 8] {
            let mut out = [0u8; 8];
            for r in 0..8 {
                let mut acc = 0u8;
                for k in 0..8 {
                    if ((a[r] >> k) & 1) != 0 {
                        acc ^= b[k];
                    }
                }
                out[r] = acc;
            }
            out
        };
        for i in 0..63 {
            for j in (i + 1)..63 {
                let ab = mul8(&mats[i], &mats[j]);
                let ba = mul8(&mats[j], &mats[i]);
                let mut comm = [0u8; 8];
                for r in 0..8 {
                    comm[r] = ab[r] ^ ba[r];
                }
                for (idx, &(r, c)) in off.iter().enumerate() {
                    if ((comm[r] >> c) & 1) != 0 {
                        sl8.set_sym_bracket_bit(i, j, idx);
                    }
                }
                for k in 0..7 {
                    if ((comm[k] >> k) & 1) != 0 {
                        sl8.set_sym_bracket_bit(i, j, 56 + k);
                    }
                }
            }
        }
        traps.push((
            sl8,
            "center_dim == 1 (I_8 in sl_8(F_2) since Tr(I_8) = 8 = 0 mod 2)",
        ));
    }

    // 2. Classical pgl_8(F_2) = M_8(F_2) / <I_8> (d = 63, Z = 0, [g,g] = 62, q2Rad0 = false)
    {
        let mut pgl8 = CompactLieAlgebra::zero(
            "Classical_pgl8_WeylClifford3_Quotient_d63",
            "Classical_WeylClifford_Commutator",
            "quarantine",
            "derived_dim == 62 < 63 (psl_8(F_2) has codimension 1 inside pgl_8(F_2))",
            63,
        );
        let mut elems = Vec::new();
        for r in 0..8usize {
            for c in 0..8usize {
                if !(r == 7 && c == 7) {
                    elems.push((r, c));
                }
            }
        }
        for i in 0..63 {
            let (r1, c1) = elems[i];
            for j in (i + 1)..63 {
                let (r2, c2) = elems[j];
                if c1 == r2 {
                    if r1 == 7 && c2 == 7 {
                        for k in 0..7 {
                            pgl8.set_sym_bracket_bit(i, j, k * 8 + k);
                        }
                    } else {
                        let m = r1 * 8 + c2;
                        pgl8.set_sym_bracket_bit(i, j, m);
                    }
                }
                if c2 == r1 {
                    if r2 == 7 && c1 == 7 {
                        for k in 0..7 {
                            pgl8.set_sym_bracket_bit(i, j, k * 8 + k);
                        }
                    } else {
                        let m = r2 * 8 + c1;
                        pgl8.set_sym_bracket_bit(i, j, m);
                    }
                }
            }
        }
        traps.push((
            pgl8,
            "derived_dim == 62 < 63 (psl_8(F_2) has codimension 1 in pgl_8(F_2))",
        ));
    }

    // 3. CarryGroup (Z/4Z)^2 x (Z/2Z)^2 \ {0} F_2-bicharacter (d = 63, 2G \ {0} central -> Z = 3)
    {
        let mut z4_alg = CompactLieAlgebra::zero(
            "CarryGroup_Z4xZ4xZ2xZ2_Bicharacter_d63",
            "CarryGroup_Divided_Bicharacter",
            "quarantine",
            "2-torsion subgroup 2G \\ {0} lies in radical of F_2-valued bicharacter (center_dim == 3)",
            63,
        );
        let mut elems = Vec::new();
        for x0 in 0..4u8 {
            for x1 in 0..4u8 {
                for y0 in 0..2u8 {
                    for y1 in 0..2u8 {
                        if (x0, x1, y0, y1) != (0, 0, 0, 0) {
                            elems.push((x0, x1, y0, y1));
                        }
                    }
                }
            }
        }
        for i in 0..63 {
            let ea = elems[i];
            for j in (i + 1)..63 {
                let eb = elems[j];
                let ec = (
                    (ea.0 + eb.0) & 3,
                    (ea.1 + eb.1) & 3,
                    ea.2 ^ eb.2,
                    ea.3 ^ eb.3,
                );
                if ec != (0, 0, 0, 0) {
                    let beta = ((ea.0 & 1) & (eb.1 & 1))
                        ^ ((ea.1 & 1) & (eb.0 & 1))
                        ^ (ea.2 & eb.3)
                        ^ (ea.3 & eb.2);
                    if beta != 0 {
                        let m = elems.iter().position(|&x| x == ec).unwrap();
                        z4_alg.set_sym_bracket_bit(i, j, m);
                    }
                }
            }
        }
        traps.push((
            z4_alg,
            "2-torsion subgroup 2G \\ {0} lies in radical of F_2-valued bicharacter (center_dim == 3)",
        ));
    }

    // 4. Naive global (1 + x^{(tau)}) omega_0 on H_4(1, 1, 2, 2) (d = 63 -> non-closed 2-form, Jacobi > 0)
    {
        let helper = ProceduralCarryPoissonGrid::new(&[1, 1, 2, 2], 2, 0, 0, None, 0);
        let mut glob = CompactLieAlgebra::zero(
            "Naive_Global_Tau_Omega0_H4(1,1,2,2)_d63",
            "Naive_Global_Tau_Alternating",
            "quarantine",
            "non-closed global 2-form d((1 + x^(tau)) omega_0) != 0 causes Jacobi violations",
            63,
        );
        let tau = [1u16, 1, 3, 3, 0, 0, 0, 0];
        for i in 0..63 {
            let ca = helper.unpack_monomial((i + 1) as u16);
            for j in (i + 1)..63 {
                let cb = helper.unpack_monomial((j + 1) as u16);
                for &(u, v) in &[(0usize, 1usize), (2usize, 3usize)] {
                    for &(p, q) in &[(u, v), (v, u)] {
                        if ca[p] >= 1 && cb[q] >= 1 {
                            let mut da = ca;
                            let mut db = cb;
                            da[p] -= 1;
                            db[q] -= 1;
                            if let Some(k) = helper.mul_unpacked(&da, &db) {
                                if k > 0 {
                                    glob.set_sym_bracket_bit(i, j, (k - 1) as usize);
                                }
                                let ku = helper.unpack_monomial(k);
                                if let Some(k2) = helper.mul_unpacked(&ku, &tau) {
                                    if k2 > 0 {
                                        glob.set_sym_bracket_bit(i, j, (k2 - 1) as usize);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        traps.push((
            glob,
            "non-closed global 2-form d((1 + x^(tau)) omega_0) != 0 causes Jacobi violations",
        ));
    }

    // 5 & 6. Unrescued height-1 orthogonal variables at d = 63 and d = 127
    let p_un63 = ProceduralCarryPoissonGrid::new(&[2, 3, 1], 1, 0, 0b100, None, 0);
    let coords63: Vec<Vec<u16>> = (1..=63u16)
        .map(|m| p_un63.unpack_monomial(m)[0..3].to_vec())
        .collect();
    traps.push((
        CompactLieAlgebra::from_procedural(
            &p_un63,
            "Unrescued_H3_Pi2I1(2,3;1)_d63",
            "Unrescued_Height1_Orthogonal",
            "quarantine",
            "height-1 orthogonal variable without KK rescue leaves top monomial unreachable",
            Some(coords63),
        ),
        "height-1 orthogonal variable without KK boundary rescue leaves top monomial unreachable (derived_dim == 62)",
    ));

    let p_un127 = ProceduralCarryPoissonGrid::new(&[2, 3, 1, 1], 1, 0, 0b1100, None, 0);
    let coords127: Vec<Vec<u16>> = (1..=127u16)
        .map(|m| p_un127.unpack_monomial(m)[0..4].to_vec())
        .collect();
    traps.push((
        CompactLieAlgebra::from_procedural(
            &p_un127,
            "Unrescued_H4_Pi2I2(2,3;1,1)_d127",
            "Unrescued_Height1_Orthogonal",
            "quarantine",
            "height-1 orthogonal block without KK rescue fails simplicity",
            Some(coords127),
        ),
        "height-1 orthogonal block without KK rescue fails simplicity (derived_dim == 126 < 127)",
    ));

    traps
}

// ============================================================================
// SECTION 4: Atomic 7-Bit ASCII I/O Hardening & Discovery Track A Runner
// ============================================================================

pub fn validate_pure_ascii_7bit(content: &str) -> Result<(), String> {
    for (idx, b) in content.bytes().enumerate() {
        let valid = b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b);
        if !valid {
            return Err(format!("Illegal non-7-bit ASCII byte 0x{:02X} at offset {}", b, idx));
        }
    }
    Ok(())
}

/// Atomically writes `content` as verified 7-bit ASCII using a `.tmp` staging file,
/// `File::sync_all()`, `fs::rename()`, and parent directory descriptor `sync_all()`.
pub fn atomic_write_ascii(path: &Path, content: &str) -> io::Result<()> {
    validate_pure_ascii_7bit(content)
        .map_err(|msg| io::Error::new(io::ErrorKind::InvalidData, msg))?;
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp_path = path.with_extension("tmp_stage13");
    {
        let mut f = File::create(&tmp_path)?;
        f.write_all(content.as_bytes())?;
        f.sync_all()?;
    }
    fs::rename(&tmp_path, path)?;
    if let Some(parent) = path.parent() {
        if let Ok(dir_file) = File::open(parent) {
            let _ = dir_file.sync_all();
        }
    }
    Ok(())
}

fn json_escape_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn format_usize_slice(v: &[usize]) -> String {
    let parts: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

/// Builds the full 54-entry Stage 13 Discovery Track A simple catalog across
/// `d = 63, 127, 255` (baselines + baseline collapses + Witt-carry splits +
/// 17 genuinely new `CarryDiag_Alt_Kap2_Diag` classes + scalar extensions).
pub fn build_stage13_simple_candidates() -> Vec<CompactLieAlgebra> {
    let grid_to_compact = |heights: &[u8],
                           num_symp: u8,
                           kap2_mask: u8,
                           diag_mask: u8,
                           name: &str,
                           fam: &str,
                           role: &str,
                           note: &str|
     -> CompactLieAlgebra {
        let p = ProceduralCarryPoissonGrid::new(heights, num_symp, kap2_mask, diag_mask, None, 0);
        let d = p.dim();
        let nv = heights.len();
        let coords: Vec<Vec<u16>> = (1..=(d as u16))
            .map(|m| p.unpack_monomial(m)[0..nv].to_vec())
            .collect();
        CompactLieAlgebra::from_procedural(&p, name, fam, role, note, Some(coords))
    };

    let skryabin_to_compact =
        |heights: &[u8], var_i: u8, name: &str, role: &str, note: &str| -> CompactLieAlgebra {
            let p = ProceduralSkryabinTypeI::new(heights, var_i);
            let d = p.dim();
            let nv = heights.len();
            let mut coords = Vec::with_capacity(d);
            for a in 0..d {
                let mut c = vec![0u16; nv];
                let mut rem = a as u16;
                for r in 0..nv {
                    let msk = (1u16 << heights[r]) - 1;
                    c[r] = rem & msk;
                    rem >>= heights[r];
                }
                coords.push(c);
            }
            CompactLieAlgebra::from_procedural(
                &p,
                name,
                "Baseline_Skryabin_TypeI",
                role,
                note,
                Some(coords),
            )
        };

    let zass_to_compact = |n_bits: u8, name: &str, note: &str| -> CompactLieAlgebra {
        let p = ProceduralZassenhaus::new(n_bits);
        let d = p.dim();
        let coords: Vec<Vec<u16>> = (0..(d as u16)).map(|a| vec![a]).collect();
        CompactLieAlgebra::from_procedural(&p, name, "Baseline_Zassenhaus", "baseline", note, Some(coords))
    };

    let kap2_to_compact = |s_pairs: u8, name: &str, role: &str, note: &str| -> CompactLieAlgebra {
        let p = ProceduralKawasumiKap2::new(s_pairs);
        let d = p.dim();
        let nb = (2 * s_pairs) as usize;
        let coords: Vec<Vec<u16>> = (1..=(d as u16))
            .map(|g| (0..nb).map(|r| (g >> r) & 1).collect())
            .collect();
        CompactLieAlgebra::from_procedural(
            &p,
            name,
            "Kawasumi_WeylClifford_Kap2",
            role,
            note,
            Some(coords),
        )
    };

    let w12 = zass_to_compact(2, "W1_2", "seed");
    let w13 = zass_to_compact(3, "W1_3", "seed");
    let kap2_4 = kap2_to_compact(2, "Kap2_4", "seed", "seed");

    vec![
        // ==================== d = 63 ====================
        zass_to_compact(6, "Zassenhaus_W1_prime(6)_d63", "1D carry-zero Kummer conveyor belt W(1;6)'"),
        grid_to_compact(&[2, 4], 1, 0b1, 0, "Hamiltonian_H2_Phi1(2,4)_d63", "Baseline_Hamiltonian_Phi1", "baseline", "2D volume-twisted Hamiltonian H(2;(2,4);Phi(1))'"),
        grid_to_compact(&[3, 3], 1, 0b1, 0, "Hamiltonian_H2_Phi1(3,3)_d63", "Baseline_Hamiltonian_Phi1", "baseline", "2D symmetric volume-twisted Hamiltonian H(2;(3,3);Phi(1))'"),
        grid_to_compact(&[2, 4], 1, 0b1, 0b01, "BiW_H2_Phi1_Diag0(2,4)_d63", "Carry_Poisson_2D_Diag", "baseline_stage13f", "2D non-alternating Poisson-carry diagonal shear on m_0=2"),
        grid_to_compact(&[2, 4], 1, 0b1, 0b10, "BiW_H2_Phi1_Diag1(2,4)_d63", "Carry_Poisson_2D_Diag", "baseline_stage13f", "2D non-alternating Poisson-carry diagonal shear on m_1=4"),
        kap2_to_compact(3, "Kaplansky_Kap2(6)_Kawasumi3Site_d63", "collapse_to_Kap2(6)", "3-site Artin-Schreier Weyl-Clifford / Kawasumi divided commutator == Kap_2(6)"),
        skryabin_to_compact(&[1, 1, 1, 1, 1, 1], 0, "Skryabin_H6_TypeI(1^6)_d63", "baseline", "O(1) odd-s=3 Wilson-Skryabin Type-I Hamiltonian"),
        grid_to_compact(&[1, 1, 1, 3], 0, 0, 0b1111, "Fano_H4_I4(1,1,1,3)_d63", "Baseline_Projective_Tower", "baseline", "Symmetric 7-wing Fano projective tower 7 + 7x8 over W(1;3)'"),
        grid_to_compact(&[1, 1, 1, 1, 2], 0, 0, 0b11111, "PG32_H5_I5(1,1,1,1,2)_d63", "Baseline_Projective_Tower", "baseline", "Symmetric 15-wing PG(3,2) projective tower 3 + 15x4 over W(1;2)'"),
        grid_to_compact(&[2, 2, 2], 0, 0, 0b111, "WittCarry_H3_I3(2,2,2)_d63", "Witt_Carry_Congruence", "witt_carry_unified_pair", "Uniform height-2 3D grid unified with H3_Pi2I1(2,2;2) by 63x63 Witt-carry isomorphism"),
        grid_to_compact(&[1, 1, 1, 3], 2, 0b11, 0, "Alt_H4_Kap2(1,1;1,3)_d63", "Kawasumi_Blockwise_Alt_Kap2", "baseline_stage13e", "2-block Kawasumi-stacked alternating trapdoor H4(1,1;1,3)"),
        grid_to_compact(&[1, 1, 2, 2], 2, 0b11, 0, "Alt_H4_Kap2(1,1;2,2)_d63", "Kawasumi_Blockwise_Alt_Kap2", "baseline_stage13e", "2-block Kawasumi-stacked alternating trapdoor H4(1,1;2,2)"),
        grid_to_compact(&[1, 2, 1, 2], 2, 0b11, 0, "Alt_H4_Kap2(1,2;1,2)_d63", "Kawasumi_Blockwise_Alt_Kap2", "baseline_stage13e", "2-block Kawasumi-stacked alternating trapdoor H4(1,2;1,2)"),
        grid_to_compact(&[1, 1, 2, 2], 2, 0b11, 0b0001, "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: Kawasumi-stacked 4D Kap_2(1,1;2,2) + d_0^2 diagonal bounce"),
        grid_to_compact(&[1, 2, 1, 2], 2, 0b11, 0b0001, "CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,2)_d63", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: Kawasumi-stacked 4D Kap_2(1,2;1,2) + d_0^2 diagonal bounce"),
        grid_to_compact(&[1, 1, 1, 3], 2, 0b11, 0b0001, "CarryDiag_Alt_H4_Kap2_Diag0(1,1;1,3)_d63", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: Kawasumi-stacked 4D Kap_2(1,1;1,3) + d_0^2 diagonal bounce"),
        grid_to_compact(&[1, 1, 1, 3], 2, 0b11, 0b0100, "CarryDiag_Alt_H4_Kap2_Diag2(1,1;1,3)_d63", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: Kawasumi-stacked 4D Kap_2(1,1;1,3) + d_2^2 diagonal bounce"),
        build_scalar_extension_algebra(&w12, 21, (1u128 << 21) | (1u128 << 2) | 1, "ScalarExt_W1_prime(2)_tensor_F2pow21_d63", "baseline_noncentral", "Non-central scalar extension W(1;2)' (x) F_{2^21} (Cent=21, q2Rad0=false, E4Rk=42)"),
        build_scalar_extension_algebra(&w13, 9, (1u128 << 9) | (1u128 << 4) | 1, "ScalarExt_W1_prime(3)_tensor_F512_d63", "baseline_noncentral", "Non-central scalar extension W(1;3)' (x) F_{2^9} (Cent=9, Der/2Cl=90/90)"),

        // ==================== d = 127 ====================
        zass_to_compact(7, "Zassenhaus_W1_prime(7)_d127", "1D carry-zero Kummer conveyor belt W(1;7)' (Mersenne prime)"),
        grid_to_compact(&[2, 5], 1, 0b1, 0, "Hamiltonian_H2_Phi1(2,5)_d127", "Baseline_Hamiltonian_Phi1", "baseline", "2D volume-twisted Hamiltonian H(2;(2,5);Phi(1))'"),
        grid_to_compact(&[3, 4], 1, 0b1, 0, "Hamiltonian_H2_Phi1(3,4)_d127", "Baseline_Hamiltonian_Phi1", "baseline", "2D volume-twisted Hamiltonian H(2;(3,4);Phi(1))'"),
        skryabin_to_compact(&[1, 1, 1, 1, 1, 2], 0, "Skryabin_H6_TypeI(1^5,2)_v0_d127", "baseline", "O(1) Wilson-Skryabin Type-I on (1^5,2) at var_i=0 (Der/2Cl=130/129)"),
        skryabin_to_compact(&[1, 1, 1, 1, 1, 2], 5, "Skryabin_H6_TypeI(1^5,2)_v5_d127", "baseline", "O(1) Wilson-Skryabin Type-I on (1^5,2) at var_i=5 (Der/2Cl=130/129)"),
        grid_to_compact(&[1, 1, 1, 4], 0, 0, 0b1111, "Fano_H4_I4(1,1,1,4)_d127", "Baseline_Projective_Tower", "baseline", "Symmetric 7-wing Fano projective tower 15 + 7x16 over W(1;4)'"),
        grid_to_compact(&[1, 1, 1, 1, 3], 0, 0, 0b11111, "PG32_H5_I5(1,1,1,1,3)_d127", "Baseline_Projective_Tower", "baseline", "Symmetric 15-wing PG(3,2) projective tower 7 + 15x8 over W(1;3)'"),
        grid_to_compact(&[1, 1, 1, 1, 1, 2], 0, 0, 0b111111, "PG42_H6_I6(1,1,1,1,1,2)_d127", "Baseline_Projective_Tower", "baseline", "Symmetric 31-wing PG(4,2) projective tower 3 + 31x4 over W(1;2)'"),
        grid_to_compact(&[2, 2, 3], 0, 0, 0b111, "WittCarry_Split_H3_I3(2,2,3)_d127", "Witt_Carry_Overflow_Split", "baseline_carry_split", "3D orthogonal grid (2,2,3) split from Pi2I1(2,2;3) by Witt carry overflow ([N_1,N_1]=74)"),
        grid_to_compact(&[2, 2, 3], 1, 0, 0b100, "WittCarry_Split_H3_Pi2I1(2,2;3)_d127", "Witt_Carry_Overflow_Split", "baseline_carry_split", "3D symplectic-orth grid (2,2;3) split from I3(2,2,3) by Witt carry overflow ([N_1,N_1]=72)"),
        grid_to_compact(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0, "Alt_H6_Kap2(1,1;1,1;1,2)_d127", "Kawasumi_Blockwise_Alt_Kap2", "baseline_stage13e", "3-block Kawasumi-stacked alternating trapdoor H6(1,1;1,1;1,2)"),
        grid_to_compact(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0b000001, "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2 + 1 diagonal-sheared (1,1) plane (U_2=102)"),
        grid_to_compact(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0b000101, "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2 + 2 diagonal-sheared (1,1) planes (U_2=101)"),
        grid_to_compact(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0b010000, "CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,1;1,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2 + d_4^2 diagonal bounce ([N_1,N_1]=71)"),
        grid_to_compact(&[1, 1, 2, 3], 2, 0b11, 0b0001, "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,3)_d127", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 4D Kawasumi-stacked Kap_2(1,1;2,3) + d_0^2 bounce"),
        grid_to_compact(&[1, 2, 2, 2], 2, 0b11, 0b0001, "CarryDiag_Alt_H4_Kap2_Diag0(1,2;2,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 4D Kawasumi-stacked Kap_2(1,2;2,2) + d_0^2 bounce"),
        grid_to_compact(&[1, 2, 1, 3], 2, 0b11, 0b0001, "CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,3)_d127", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 4D Kawasumi-stacked Kap_2(1,2;1,3) + d_0^2 bounce"),
        grid_to_compact(&[1, 2, 1, 3], 2, 0b11, 0b0100, "CarryDiag_Alt_H4_Kap2_Diag2(1,2;1,3)_d127", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 4D Kawasumi-stacked Kap_2(1,2;1,3) + d_2^2 bounce"),

        // ==================== d = 255 ====================
        zass_to_compact(8, "Zassenhaus_W1_prime(8)_d255", "1D carry-zero Kummer conveyor belt W(1;8)'"),
        grid_to_compact(&[3, 5], 1, 0b1, 0, "Hamiltonian_H2_Phi1(3,5)_d255", "Baseline_Hamiltonian_Phi1", "baseline", "2D volume-twisted Hamiltonian H(2;(3,5);Phi(1))'"),
        grid_to_compact(&[4, 4], 1, 0b1, 0, "Hamiltonian_H2_Phi1(4,4)_d255", "Baseline_Hamiltonian_Phi1", "baseline", "2D symmetric volume-twisted Hamiltonian H(2;(4,4);Phi(1))'"),
        kap2_to_compact(4, "Kaplansky_Kap2(8)_Kawasumi4Site_d255", "collapse_to_Kap2(8)", "4-site Artin-Schreier Weyl-Clifford / Kawasumi divided commutator == Kap_2(8)"),
        skryabin_to_compact(&[1, 1, 1, 1, 1, 3], 0, "Skryabin_H6_TypeI(1^5,3)_v0_d255", "baseline", "O(1) Wilson-Skryabin Type-I on (1^5,3) at var_i=0 (Der/2Cl=259/258)"),
        skryabin_to_compact(&[1, 1, 1, 1, 1, 3], 5, "Skryabin_H6_TypeI(1^5,3)_v5_d255", "baseline", "O(1) Wilson-Skryabin Type-I on (1^5,3) at var_i=5 (Der/2Cl=259/258)"),
        grid_to_compact(&[1, 1, 1, 1, 1, 3], 0, 0, 0b111111, "PG42_H6_I6(1^5,3)_d255", "Baseline_Projective_Tower", "baseline", "Symmetric 31-wing PG(4,2) projective tower 7 + 31x8 over W(1;3)'"),
        grid_to_compact(&[1, 1, 1, 1, 1, 1, 2], 0, 0, 0b1111111, "PG52_H7_I7(1^6,2)_d255", "Baseline_Projective_Tower", "baseline", "Symmetric 63-wing PG(5,2) projective tower 3 + 63x4 over W(1;2)'"),
        grid_to_compact(&[1, 1, 1, 1, 2, 2], 3, 0b111, 0, "Alt_H6_Kap2(1,1;1,1;2,2)_d255", "Kawasumi_Blockwise_Alt_Kap2", "baseline_stage13f", "3-block Kawasumi-stacked alternating trapdoor H6(1,1;1,1;2,2)"),
        grid_to_compact(&[1, 1, 1, 1, 2, 2], 3, 0b111, 0b000001, "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,2)_d255", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2(1,1;1,1;2,2) + 1 diagonal-sheared (1,1) plane (U_2=225)"),
        grid_to_compact(&[1, 1, 1, 1, 2, 2], 3, 0b111, 0b000101, "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,2)_d255", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2(1,1;1,1;2,2) + 2 diagonal-sheared (1,1) planes (U_2=223)"),
        grid_to_compact(&[1, 1, 1, 2, 1, 2], 3, 0b111, 0b000001, "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,2;1,2)_d255", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2(1,1;1,2;1,2) + d_0^2 bounce"),
        grid_to_compact(&[1, 1, 1, 2, 1, 2], 3, 0b111, 0b000100, "CarryDiag_Alt_H6_Kap2_Diag2(1,1;1,2;1,2)_d255", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2(1,1;1,2;1,2) + d_2^2 bounce"),
        grid_to_compact(&[1, 1, 1, 1, 1, 3], 3, 0b111, 0b000001, "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,3)_d255", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2(1,1;1,1;1,3) + 1 diagonal-sheared (1,1) plane (U_2=230)"),
        grid_to_compact(&[1, 1, 1, 1, 1, 3], 3, 0b111, 0b000101, "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,3)_d255", "Carry_Stacked_Alt_Kap2_Diag", "genuinely_new_GL_class", "NEW: 6D Kawasumi-stacked Kap_2(1,1;1,1;1,3) + 2 diagonal-sheared (1,1) planes (U_2=229)"),
        build_scalar_extension_algebra(&kap2_4, 17, (1u128 << 17) | (1u128 << 3) | 1, "ScalarExt_Kap2(4)_tensor_F2pow17_d255", "baseline_noncentral_13g", "Non-central scalar extension Kap_2(4) (x) F_{2^17} (Cent=17, Der/2Cl=340/323)"),
        build_scalar_extension_algebra(&w12, 85, (1u128 << 85) | (1u128 << 8) | (1u128 << 2) | (1u128 << 1) | 1, "ScalarExt_W1_prime(2)_tensor_F2pow85_d255", "baseline_noncentral_13g", "Non-central scalar extension W(1;2)' (x) F_{2^85} (Cent=85, q2Rad0=false, E4Rk=170)"),
    ]
}

/// Executes the complete Stage 13 Discovery Track A audit, quarantines any
/// non-simple or non-Lie candidates to `discoveries/stage13_carry_quarantine.jsonl`,
/// verifies procedural `d = 510, 511` simple constructors, and atomically writes
/// `discoveries/stage13_carry_cocycle_simple_d63_d127_d255.json`.
pub fn run_stage13_carry_cocycle_discovery_audit(
    repo_root: &Path,
) -> io::Result<Vec<CanonicalAlgebraCertificate>> {
    let (witt_rk, witt_err) = verify_witt_carry_63x63_isomorphism();
    assert_eq!((witt_rk, witt_err), (63, 0), "Witt-carry 63x63 isomorphism failed");

    // 1. Audit & verify procedural d = 510 and d = 511 classes (matrix-free!)
    let kap1_510 = ProceduralKaplansky1::new(9);
    let f4_510 = ProceduralLeavittF4Doubled::new_kap2_f4(4);
    let zass_511 = ProceduralZassenhaus::new(9);
    let pg62_511 = ProceduralCarryPoissonGrid::new(&[1, 1, 1, 1, 1, 1, 1, 2], 0, 0, 0xFF, None, 1);
    let alt8_511 = ProceduralCarryPoissonGrid::new(&[1, 1, 1, 1, 1, 1, 1, 2], 4, 0x0F, 0, None, 2);
    let skry_511 = ProceduralSkryabinTypeI::new(&[1, 1, 1, 1, 1, 4], 0);

    assert_eq!(verify_procedural_lie_stratified(&kap1_510, 8).jacobi_errors, 0);
    assert_eq!(procedural_ideal_closure_dim(&kap1_510, 0), 510);
    assert_eq!(verify_procedural_lie_stratified(&f4_510, 8).jacobi_errors, 0);
    assert_eq!(procedural_ideal_closure_dim(&f4_510, 0), 510);
    assert_eq!(verify_procedural_lie_stratified(&zass_511, 8).jacobi_errors, 0);
    assert_eq!(procedural_ideal_closure_dim(&zass_511, 0), 511);
    assert_eq!(verify_procedural_lie_stratified(&pg62_511, 8).jacobi_errors, 0);
    assert_eq!(procedural_ideal_closure_dim(&pg62_511, 0), 511);
    assert_eq!(verify_procedural_lie_stratified(&alt8_511, 8).jacobi_errors, 0);
    assert_eq!(procedural_ideal_closure_dim(&alt8_511, 0), 511);
    assert_eq!(verify_procedural_lie_stratified(&skry_511, 8).jacobi_errors, 0);
    assert_eq!(procedural_ideal_closure_dim(&skry_511, 0), 511);

    // 2. Audit simple candidates & quarantine traps
    let mut certified = Vec::new();
    let mut quarantine_lines = Vec::new();
    let mut sig_registry: BTreeMap<String, String> = BTreeMap::new();

    for alg in build_stage13_simple_candidates() {
        let cert = alg.certify();
        if cert.jacobi_error_count == 0
            && cert.alt_error_count == 0
            && cert.sym_error_count == 0
            && cert.is_simple
        {
            let key = cert.canonical_signature_key();
            assert!(
                !sig_registry.contains_key(&key),
                "Duplicate GL(d, F_2) signature between {} and {}",
                cert.name,
                sig_registry[&key]
            );
            sig_registry.insert(key, cert.name.clone());
            certified.push(cert);
        } else {
            quarantine_lines.push(format!(
                "{{\"name\":\"{}\",\"dimension\":{},\"quarantine_reason\":\"unexpected_gate_failure\",\"jacobi_error_count\":{},\"is_simple\":{},\"center_dim\":{},\"derived_dim\":{}}}",
                json_escape_ascii(&cert.name),
                cert.d,
                cert.jacobi_error_count,
                cert.is_simple,
                cert.center_dim,
                cert.derived_dim
            ));
        }
    }

    for (q_alg, reason) in build_quarantine_trap_candidates() {
        let qc = q_alg.certify();
        assert!(
            qc.jacobi_error_count > 0 || !qc.is_simple,
            "Quarantine trap {} must not pass simple Lie gate",
            qc.name
        );
        quarantine_lines.push(format!(
            "{{\"name\":\"{}\",\"dimension\":{},\"quarantine_reason\":\"{}\",\"jacobi_error_count\":{},\"is_simple\":{},\"center_dim\":{},\"derived_dim\":{},\"min_ideal_dim\":{},\"der_dim\":{},\"two_closure_dim\":{},\"kill_rk\":{},\"minor2_rk\":{},\"q2_rad0\":{},\"e4_rk\":{},\"frob8\":{},\"wp8\":{}}}",
            json_escape_ascii(&qc.name),
            qc.d,
            json_escape_ascii(reason),
            qc.jacobi_error_count,
            qc.is_simple,
            qc.center_dim,
            qc.derived_dim,
            qc.min_ideal_dim,
            qc.der_dim,
            qc.two_closure_dim,
            qc.kill_rk,
            qc.minor2_rk,
            qc.q2_rad0,
            qc.e4_rk,
            format_usize_slice(&qc.frob8),
            format_usize_slice(&qc.wp8),
        ));
    }

    // 3. Serialize JSON & JSONL atomically
    let disc_dir = repo_root.join("discoveries");
    let quarantine_path = disc_dir.join("stage13_carry_quarantine.jsonl");
    let mut jsonl_body = quarantine_lines.join("\n");
    jsonl_body.push('\n');
    atomic_write_ascii(&quarantine_path, &jsonl_body)?;

    let new_63 = certified
        .iter()
        .filter(|c| c.d == 63 && c.track_role == "genuinely_new_GL_class")
        .count();
    let new_127 = certified
        .iter()
        .filter(|c| c.d == 127 && c.track_role == "genuinely_new_GL_class")
        .count();
    let new_255 = certified
        .iter()
        .filter(|c| c.d == 255 && c.track_role == "genuinely_new_GL_class")
        .count();

    let mut json_buf = String::with_capacity(65536);
    json_buf.push_str("{\n");
    json_buf.push_str("  \"schema_version\": \"char2_lie_hunter.stage13.wp3_wp4.v1\",\n");
    json_buf.push_str("  \"characteristic\": 2,\n");
    json_buf.push_str("  \"base_field\": \"GF(2)\",\n");
    json_buf.push_str("  \"witt_carry_d63_isomorphism_verified\": true,\n");
    json_buf.push_str(&format!(
        "  \"summary_counts\": {{\"total_certified_simple_entries\": {}, \"new_central_simple_classes_d63\": {}, \"new_central_simple_classes_d127\": {}, \"new_central_simple_classes_d255\": {}, \"quarantined_count\": {}}},\n",
        certified.len(),
        new_63,
        new_127,
        new_255,
        quarantine_lines.len()
    ));
    json_buf.push_str("  \"certified_simple_classes\": [\n");
    for (idx, c) in certified.iter().enumerate() {
        let comma = if idx + 1 < certified.len() { "," } else { "" };
        json_buf.push_str(&format!(
            "    {{\"name\": \"{}\", \"dimension\": {}, \"family\": \"{}\", \"track_role\": \"{}\", \"note\": \"{}\", \"jacobi_error_count\": {}, \"is_simple\": {}, \"center_dim\": {}, \"derived_dim\": {}, \"centroid_dim\": {}, \"is_central_simple\": {}, \"der_dim\": {}, \"two_closure_dim\": {}, \"kill_rk\": {}, \"minor2_rk\": {}, \"q2_rad0\": {}, \"e4_rk\": {}, \"frob8\": {}, \"weisfeiler_core\": {{\"dim_U1\": {}, \"dim_N1\": {}, \"dim_W1\": {}, \"dim_U1_comm\": {}, \"dim_Z_U1\": {}, \"dim_Z_N1\": {}}}, \"wp8\": {}, \"series8\": {}}}{}\n",
            json_escape_ascii(&c.name),
            c.d,
            json_escape_ascii(&c.family),
            json_escape_ascii(&c.track_role),
            json_escape_ascii(&c.note),
            c.jacobi_error_count,
            c.is_simple,
            c.center_dim,
            c.derived_dim,
            c.centroid_dim,
            c.is_central_simple,
            c.der_dim,
            c.two_closure_dim,
            c.kill_rk,
            c.minor2_rk,
            c.q2_rad0,
            c.e4_rk,
            format_usize_slice(&c.frob8),
            c.wp8[0],
            c.wp8[1],
            c.wp8[2],
            c.wp8[3],
            c.series8[4],
            c.series8[5],
            format_usize_slice(&c.wp8),
            format_usize_slice(&c.series8),
            comma
        ));
    }
    json_buf.push_str("  ]\n}\n");

    let json_path = disc_dir.join("stage13_carry_cocycle_simple_d63_d127_d255.json");
    atomic_write_ascii(&json_path, &json_buf)?;
    Ok(certified)
}


/// Reads current Linux Resident Set Size (RSS) in KiB from `/proc/self/statm`.
pub fn current_rss_kb_carry_audit() -> usize {
    if let Ok(statm) = fs::read_to_string("/proc/self/statm") {
        let mut parts = statm.split_whitespace();
        let _total = parts.next();
        if let Some(res_str) = parts.next() {
            if let Ok(pages) = res_str.parse::<usize>() {
                return pages.saturating_mul(4);
            }
        }
    }
    0
}

/// CLI entrypoint for `--audit-carry-stacking`: executes WP3 procedural `d=510,511` checks,
/// WP4 `d=63,127,255` carry-cocycle discovery & quarantine audit, verifies RSS `< 512 MB`,
/// and runs the WP6 Galois scalar extension & centroid synthesis (`arXiv:2611.34409v1`).
pub fn run_audit_carry_stacking() -> io::Result<()> {
    let t0 = std::time::Instant::now();
    let certified = run_stage13_carry_cocycle_discovery_audit(Path::new("."))?;
    let peak_rss_kb = current_rss_kb_carry_audit();
    assert!(
        peak_rss_kb < 524_288,
        "Peak RSS {} KB exceeded 512 MB ceiling at d=255!",
        peak_rss_kb
    );
    let new_63 = certified.iter().filter(|c| c.d == 63 && c.track_role == "genuinely_new_GL_class").count();
    let new_127 = certified.iter().filter(|c| c.d == 127 && c.track_role == "genuinely_new_GL_class").count();
    let new_255 = certified.iter().filter(|c| c.d == 255 && c.track_role == "genuinely_new_GL_class").count();
    println!(
        "[Stage 13 WP3+WP4 --audit-carry-stacking] Certified {} simple entries ({} new central-simple CarryDiag classes: {} at d=63, {} at d=127, {} at d=255) + 6 procedural d=510/511 simple algebras in {} ms (RSS = {} KB < 512 MB).",
        certified.len(),
        new_63 + new_127 + new_255,
        new_63,
        new_127,
        new_255,
        t0.elapsed().as_millis(),
        peak_rss_kb
    );
    crate::galois_scalar_centroid::run_galois_summary_for_carry_track(&certified)
        .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
    Ok(())
}

// ============================================================================
// SECTION 5: Unit Tests (Work Package 4 Verification Suite)

// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kawasumi_carry_cocycle_and_lemma_7_2() {
        // 1. Verify normalized 2-cocycle condition for gamma_{2^m} across m = 1..4:
        for m in 1..=4u32 {
            let ord = 1u64 << m;
            for a in 0..ord {
                assert_eq!(carry_cocycle_2pow_m(0, a, m), 0);
                assert_eq!(carry_cocycle_2pow_m(a, 0, m), 0);
                for b in 0..ord {
                    let kummer = if (a & b) == 0 { 1u8 } else { 0u8 };
                    assert_eq!(kummer_zero_carry_gate(a, b, m), kummer);
                    for c in 0..ord {
                        let ab = (a + b) & (ord - 1);
                        let bc = (b + c) & (ord - 1);
                        let d_gam = carry_cocycle_2pow_m(b, c, m)
                            ^ carry_cocycle_2pow_m(ab, c, m)
                            ^ carry_cocycle_2pow_m(a, bc, m)
                            ^ carry_cocycle_2pow_m(a, b, m);
                        assert_eq!(d_gam, 0, "Carry 2-cocycle condition failed");
                    }
                }
            }
        }

        // 2. Verify Lemma 7.2 on Z/8Z and homomorphisms rho: Z/8Z x Z/2Z -> Z/8Z:
        for a in 0..8u8 {
            let (xa, xpa, xppa) = expand_z8_bits(a);
            assert_eq!(xa + 2 * xpa + 4 * xppa, a);
            assert_eq!(q_z8(a), xa ^ xpa);
            assert_eq!(q_z8((8 - a) & 7), q_z8(a) ^ eps_z8(a));
            for b in 0..8u8 {
                assert_eq!(q_z8((a + b) & 7), q_z8(a) ^ q_z8(b) ^ (eps_z8(a) & eps_z8(b)));
            }
        }

        let grp = FiniteAbelianGroup::new(&[8, 2]);
        let mut rho = vec![0u8; grp.order];
        let mut x_rho = vec![0u8; grp.order];
        let mut xp_rho = vec![0u8; grp.order];
        for a in 0..8usize {
            for b in 0..2usize {
                let idx = a * 2 + b;
                let rv = ((3 * a + 4 * b) & 7) as u8;
                rho[idx] = rv;
                let (x, xp, _) = expand_z8_bits(rv);
                x_rho[idx] = x;
                xp_rho[idx] = xp;
                assert_eq!(q_z8(rv), x ^ xp);
            }
        }
        let d_xp = grp.delta1(&xp_rho);
        for g in 0..grp.order {
            for h in 0..grp.order {
                assert_eq!(d_xp[g * grp.order + h], x_rho[g] & x_rho[h]);
            }
        }
    }

    #[test]
    fn test_kawasumi_stacking_abelian_group_laws() {
        let grp = FiniteAbelianGroup::new(&[8, 2]);
        let n = grp.order;
        let e_g = KawasumiTwistF2::trivial(&grp);

        let make_hom = |ca: usize, cb: usize| -> Vec<u8> {
            let mut r = vec![0u8; n];
            for a in 0..8 {
                for b in 0..2 {
                    r[a * 2 + b] = ((ca * a + cb * b) & 7) as u8;
                }
            }
            r
        };

        let s1 = KawasumiTwistF2::pure_hom(&grp, make_hom(1, 0));
        let s2 = KawasumiTwistF2::pure_hom(&grp, make_hom(3, 4));
        let s12 = stack_kawasumi_twists(&grp, &s1, &s2);
        assert!(s1.is_valid(&grp));
        assert!(s2.is_valid(&grp));
        assert!(s12.is_valid(&grp));

        // Apply non-trivial WP2 gauge + carry 3-cocycle omega_minus(g, h, l) = b(g) & gamma_8(a(h), a(l))
        let mut lam = vec![0u8; n];
        let mut beta = vec![0u8; n * n];
        for i in 1..n {
            lam[i] = ((i * 5 + 1) & 1) as u8;
            for j in 1..n {
                beta[i * n + j] = (((i + 2 * j) >> 1) & 1) as u8;
            }
        }
        let mut s3 = apply_twist_gauge(&grp, &s12, &lam, &beta);
        for g in 0..n {
            let bg = (g & 1) as u8;
            for h in 0..n {
                let ah = (h >> 1) as u64;
                for l in 0..n {
                    let al = (l >> 1) as u64;
                    s3.omega[(g * n + h) * n + l] ^= bg & carry_cocycle_2pow_m(ah, al, 3);
                }
            }
        }
        assert!(s3.is_valid(&grp));

        // 1. Strict left inverse s^\vee * s == e_G and gauge right inverse s * s^\vee ~ e_G
        for tw in [&s1, &s2, &s12, &s3] {
            let tv = invert_kawasumi_twist(&grp, tw);
            assert!(tv.is_valid(&grp));
            assert_eq!(stack_kawasumi_twists(&grp, &tv, tw), e_g);
            let right_prod = stack_kawasumi_twists(&grp, tw, &tv);
            assert!(are_twists_gauge_equivalent(&grp, &right_prod, &e_g));
        }

        // 2. Commutativity [s] * [t] == [t] * [s]
        assert!(are_twists_gauge_equivalent(
            &grp,
            &stack_kawasumi_twists(&grp, &s1, &s2),
            &stack_kawasumi_twists(&grp, &s2, &s1)
        ));
        assert!(are_twists_gauge_equivalent(
            &grp,
            &stack_kawasumi_twists(&grp, &s1, &s3),
            &stack_kawasumi_twists(&grp, &s3, &s1)
        ));

        // 3. Associativity ([s1] * [s2]) * [s3] == [s1] * ([s2] * [s3])
        let lhs = stack_kawasumi_twists(&grp, &stack_kawasumi_twists(&grp, &s1, &s2), &s3);
        let rhs = stack_kawasumi_twists(&grp, &s1, &stack_kawasumi_twists(&grp, &s2, &s3));
        assert!(lhs.is_valid(&grp) && rhs.is_valid(&grp));
        assert!(are_twists_gauge_equivalent(&grp, &lhs, &rhs));
    }

    #[test]
    fn test_witt_carry_isomorphism_new_carry_diag_and_quarantine_d63() {
        let (rk, hom_err) = verify_witt_carry_63x63_isomorphism();
        assert_eq!((rk, hom_err), (63, 0));

        // Verify genuinely new CarryDiag class at d = 63 vs Kap_2(6) baseline:
        let p_new = ProceduralCarryPoissonGrid::new(&[1, 1, 2, 2], 2, 0b11, 0b0001, None, 3);
        let coords: Vec<Vec<u16>> = (1..=63u16)
            .map(|m| p_new.unpack_monomial(m)[0..4].to_vec())
            .collect();
        let alg_new = CompactLieAlgebra::from_procedural(
            &p_new,
            "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63",
            "Carry_Stacked_Alt_Kap2_Diag",
            "genuinely_new_GL_class",
            "test",
            Some(coords),
        );
        let cert_new = alg_new.certify();
        assert_eq!(cert_new.jacobi_error_count, 0);
        assert!(cert_new.is_simple && cert_new.is_central_simple);
        assert_eq!((cert_new.der_dim, cert_new.two_closure_dim), (69, 69));
        assert_eq!(cert_new.wp8, [57, 37, 48, 59, 48, 48, 48, 48]);
        assert_eq!(cert_new.series8, [20, 39, 49, 54, 0, 8, 3, 0]);

        // Verify quarantine traps fail simplicity or Jacobi:
        for (q_alg, _) in build_quarantine_trap_candidates() {
            if q_alg.d == 63 {
                let qc = q_alg.certify();
                assert!(qc.jacobi_error_count > 0 || !qc.is_simple);
            }
        }
    }
}

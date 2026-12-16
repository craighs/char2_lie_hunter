#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 2 (Entries 3-Petschick & 5-Umirbaev) -- Part B
# Pure `python3 << 'EOF'` chunk installer -- 100% of math/DB logic is pure Rust.
# Usage on stevec@steve-imac131 (/home/stevec/rust_projects/char2_lie_hunter):
#   bash stage18_chunk2b_annulment_metabelian.sh
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse
import hashlib
import os
import sys
from pathlib import Path

REL_TARGET = "src/future_annulment_metabelian_sieve.rs"
MODE = "append_part_b"
EXPECTED_FULL_SHA256 = "b7c825a752f06a08734e3dc46b3def7e59a9b575ed93366c965f98026a96d298"

RUST_CHUNK = r'''                }
                Ordering::Greater => {
                    out.push(other.terms[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        while i < self.terms.len() {
            out.push(self.terms[i].clone());
            i += 1;
        }
        while j < other.terms.len() {
            out.push(other.terms[j].clone());
            j += 1;
        }
        Self { terms: out }
    }

    pub fn truncate_degree(&self, max_deg: usize) -> Self {
        let terms = self
            .terms
            .iter()
            .filter(|m| m.degree() <= max_deg)
            .cloned()
            .collect();
        Self { terms }
    }

    /// Non-recursive `O(d log d)` Hall/Lyndon-Shirshov reduction in `L / [[L, L], [L, L]]`.
    pub fn reduce_left_normed(seq: &[u8]) -> Self {
        match seq.len() {
            0 => Self::zero(),
            1 => Self::generator(seq[0]),
            _ => {
                let (mut a, mut b) = (seq[0], seq[1]);
                if a == b {
                    return Self::zero();
                }
                if a < b {
                    std::mem::swap(&mut a, &mut b);
                }
                let mut tail = seq[2..].to_vec();
                tail.sort_unstable();
                if tail.is_empty() || b <= tail[0] {
                    let mut out_seq = Vec::with_capacity(seq.len());
                    out_seq.push(a);
                    out_seq.push(b);
                    out_seq.extend_from_slice(&tail);
                    return Self {
                        terms: vec![MetabelianMonomial { seq: out_seq }],
                    };
                }
                let c = tail[0];
                let rest = &tail[1..];

                let mut tail1 = Vec::with_capacity(rest.len() + 1);
                tail1.push(b);
                tail1.extend_from_slice(rest);
                tail1.sort_unstable();
                let mut seq1 = Vec::with_capacity(seq.len());
                seq1.push(a);
                seq1.push(c);
                seq1.extend_from_slice(&tail1);

                let mut tail2 = Vec::with_capacity(rest.len() + 1);
                tail2.push(a);
                tail2.extend_from_slice(rest);
                tail2.sort_unstable();
                let mut seq2 = Vec::with_capacity(seq.len());
                seq2.push(b);
                seq2.push(c);
                seq2.extend_from_slice(&tail2);

                Self::from_monomials(vec![
                    MetabelianMonomial { seq: seq1 },
                    MetabelianMonomial { seq: seq2 },
                ])
            }
        }
    }

    /// Exact Lie bracket `[self, other]` in `L / [[L, L], [L, L]]` over `GF(2)`.
    pub fn bracket(&self, other: &Self) -> Self {
        let mut acc = Self::zero();
        for m1 in &self.terms {
            for m2 in &other.terms {
                let d1 = m1.degree();
                let d2 = m2.degree();
                if d1 >= 2 && d2 >= 2 {
                    continue;
                }
                let term = if d1 == 1 && d2 == 1 {
                    Self::reduce_left_normed(&[m1.seq[0], m2.seq[0]])
                } else if d1 >= 2 && d2 == 1 {
                    let mut seq = Vec::with_capacity(d1 + 1);
                    seq.extend_from_slice(&m1.seq);
                    seq.push(m2.seq[0]);
                    Self::reduce_left_normed(&seq)
                } else {
                    let mut seq = Vec::with_capacity(d2 + 1);
                    seq.extend_from_slice(&m2.seq);
                    seq.push(m1.seq[0]);
                    Self::reduce_left_normed(&seq)
                };
                acc = acc.add(&term);
            }
        }
        acc
    }

    /// Applies an endomorphism `x_i -> images[i - 1]` (`1 <= i <= n`) with optional degree cap.
    pub fn apply_endomorphism(
        &self,
        images: &[MetabelianLiePoly],
        max_deg: Option<usize>,
    ) -> Result<Self, QuarantineError> {
        let n = images.len();
        let mut acc = Self::zero();
        for mon in &self.terms {
            if mon.seq.is_empty() {
                continue;
            }
            for &g in &mon.seq {
                if g == 0 || (g as usize) > n {
                    return Err(QuarantineError::MetabelianGeneratorOutOfBounds {
                        gen_idx: g,
                        rank_n: n,
                    });
                }
            }
            let mut cur = images[(mon.seq[0] - 1) as usize].clone();
            if let Some(cap) = max_deg {
                cur = cur.truncate_degree(cap);
            }
            for &g in &mon.seq[1..] {
                cur = cur.bracket(&images[(g - 1) as usize]);
                if let Some(cap) = max_deg {
                    cur = cur.truncate_degree(cap);
                }
                if cur.is_zero() {
                    break;
                }
            }
            acc = acc.add(&cur);
        }
        Ok(acc)
    }

    /// Enumerates all canonical Hall/Lyndon-Shirshov basis monomials of degree `deg >= 1`.
    pub fn enumerate_basis_degree(n: usize, deg: usize) -> Vec<MetabelianMonomial> {
        let mut out = Vec::new();
        if n == 0 || deg == 0 {
            return out;
        }
        if deg == 1 {
            for i in 1..=(n as u8) {
                out.push(MetabelianMonomial { seq: vec![i] });
            }
            return out;
        }
        fn rec_tail(
            n: u8,
            min_val: u8,
            rem: usize,
            prefix: &mut Vec<u8>,
            out: &mut Vec<MetabelianMonomial>,
        ) {
            if rem == 0 {
                out.push(MetabelianMonomial {
                    seq: prefix.clone(),
                });
                return;
            }
            for v in min_val..=n {
                prefix.push(v);
                rec_tail(n, v, rem - 1, prefix, out);
                prefix.pop();
            }
        }
        let n8 = n as u8;
        for i1 in 2..=n8 {
            for i2 in 1..i1 {
                let mut prefix = Vec::with_capacity(deg);
                prefix.push(i1);
                prefix.push(i2);
                rec_tail(n8, i2, deg - 2, &mut prefix, &mut out);
            }
        }
        out.sort();
        out
    }
}

/// The 4 canonical generating moves of `Aut(L / L'')` over `GF(2)` for `n >= 4` from
/// Umirbaev Theorem 3 (https://arxiv.org/pdf/2611.38290, `char(GF(2)) = 2 != 3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UmirbaevMove {
    Transvection12,
    CyclicShift,
    TameQuadraticEpsilon,
    WildCheinTau,
}

impl UmirbaevMove {
    pub fn generator_images(&self, n: usize) -> Result<Vec<MetabelianLiePoly>, QuarantineError> {
        if n < 3 {
            return Err(QuarantineError::WildProbeRequiresAtLeastThreeGenerators { found: n });
        }
        let mut imgs: Vec<MetabelianLiePoly> = (1..=(n as u8))
            .map(MetabelianLiePoly::generator)
            .collect();
        match self {
            UmirbaevMove::Transvection12 => {
                let x2 = imgs[1].clone();
                { let __tmp_val = imgs[0].add(&x2); imgs[0] = __tmp_val; }
            }
            UmirbaevMove::CyclicShift => {
                let mut shifted = Vec::with_capacity(n);
                for i in 1..n {
                    shifted.push(MetabelianLiePoly::generator((i + 1) as u8));
                }
                shifted.push(MetabelianLiePoly::generator(1));
                imgs = shifted;
            }
            UmirbaevMove::TameQuadraticEpsilon => {
                let x23 = imgs[1].bracket(&imgs[2]);
                { let __tmp_val = imgs[0].add(&x23); imgs[0] = __tmp_val; }
            }
            UmirbaevMove::WildCheinTau => {
                let x23 = imgs[1].bracket(&imgs[2]);
                let x23_1 = x23.bracket(&imgs[0]);
                { let __tmp_val = imgs[0].add(&x23_1); imgs[0] = __tmp_val; }
            }
        }
        Ok(imgs)
    }
}

/// Result of bounded BFS canonicalization of a presented metabelian quotient `L / (L'' + R)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetabelianOrbitCanonicalCert {
    pub rank_n: usize,
    pub max_degree: usize,
    pub allow_wild_tau: bool,
    pub explored_states: usize,
    pub canonical_relator_basis: Vec<MetabelianLiePoly>,
    pub canonicalizing_word: Vec<UmirbaevMove>,
}

/// Converts metabelian polynomials up to `max_deg` into a unique RREF basis.
pub fn rref_metabelian_relators(
    n: usize,
    max_deg: usize,
    relators: &[MetabelianLiePoly],
) -> Vec<MetabelianLiePoly> {
    let mut hall_basis = Vec::new();
    for deg in 1..=max_deg {
        hall_basis.extend(MetabelianLiePoly::enumerate_basis_degree(n, deg));
    }
    let total_dim = hall_basis.len();
    if total_dim == 0 || total_dim > MAX_DIM_512 {
        let mut basis: Vec<MetabelianLiePoly> = Vec::new();
        for r in relators {
            let mut v = r.truncate_degree(max_deg);
            for b in &basis {
                if let Some(lead) = b.terms.first() {
                    if v.terms.binary_search(lead).is_ok() {
                        v = v.add(b);
                    }
                }
            }
            if let Some(new_lead) = v.terms.first().cloned() {
                for b in &mut basis {
                    if b.terms.binary_search(&new_lead).is_ok() {
                        *b = b.add(&v);
                    }
                }
                basis.push(v);
                basis.sort_by(|a, b| a.terms.first().cmp(&b.terms.first()));
            }
        }
        return basis;
    }

    let mut index_map = BTreeMap::new();
    for (idx, m) in hall_basis.iter().enumerate() {
        index_map.insert(m.clone(), idx);
    }
    let mut sub = Subspace512::empty(total_dim);
    for rel in relators {
        let mut bv = BitVec512::zero();
        for m in &rel.terms {
            if m.degree() <= max_deg {
                if let Some(&idx) = index_map.get(m) {
                    bv.set_bit(idx);
                }
            }
        }
        sub.insert(bv);
    }
    let mut out = Vec::with_capacity(sub.dim());
    for row in &sub.rows {
        let mut terms = Vec::new();
        for idx in 0..total_dim {
            if row.get_bit(idx) == 1 {
                terms.push(hall_basis[idx].clone());
            }
        }
        out.push(MetabelianLiePoly { terms });
    }
    out
}

/// Bounded BFS canonicalizer over Umirbaev's Theorem 3 move set (`n >= 4`).
pub fn canonicalize_metabelian_orbit_bfs(
    n: usize,
    max_deg: usize,
    relators: &[MetabelianLiePoly],
    allow_wild_tau: bool,
    max_depth: usize,
    max_states: usize,
) -> Result<MetabelianOrbitCanonicalCert, QuarantineError> {
    if n < 4 {
        return Err(QuarantineError::MetabelianRankTooSmallForTheorem3 { rank_n: n });
    }
    let moves: &[UmirbaevMove] = if allow_wild_tau {
        &[
            UmirbaevMove::Transvection12,
            UmirbaevMove::CyclicShift,
            UmirbaevMove::TameQuadraticEpsilon,
            UmirbaevMove::WildCheinTau,
        ]
    } else {
        &[
            UmirbaevMove::Transvection12,
            UmirbaevMove::CyclicShift,
            UmirbaevMove::TameQuadraticEpsilon,
        ]
    };
    let move_imgs: Vec<(UmirbaevMove, Vec<MetabelianLiePoly>)> = moves
        .iter()
        .map(|mv| Ok((*mv, mv.generator_images(n)?)))
        .collect::<Result<Vec<_>, QuarantineError>>()?;

    let start_basis = rref_metabelian_relators(n, max_deg, relators);
    let mut visited: BTreeMap<Vec<MetabelianLiePoly>, Vec<UmirbaevMove>> = BTreeMap::new();
    let mut queue: VecDeque<(Vec<MetabelianLiePoly>, Vec<UmirbaevMove>)> = VecDeque::new();

    visited.insert(start_basis.clone(), Vec::new());
    queue.push_back((start_basis.clone(), Vec::new()));

    let mut best_state = start_basis;
    let mut best_word = Vec::new();

    while let Some((cur_state, cur_word)) = queue.pop_front() {
        if cur_state < best_state {
            best_state = cur_state.clone();
            best_word = cur_word.clone();
        }
        if cur_word.len() >= max_depth || visited.len() >= max_states {
            continue;
        }
        for (mv, imgs) in &move_imgs {
            let mut mapped = Vec::with_capacity(cur_state.len());
            for rel in &cur_state {
                mapped.push(rel.apply_endomorphism(imgs, Some(max_deg))?);
            }
            let next_rref = rref_metabelian_relators(n, max_deg, &mapped);
            if !visited.contains_key(&next_rref) {
                let mut next_word = cur_word.clone();
                next_word.push(*mv);
                visited.insert(next_rref.clone(), next_word.clone());
                queue.push_back((next_rref, next_word));
                if visited.len() >= max_states {
                    break;
                }
            }
        }
    }

    Ok(MetabelianOrbitCanonicalCert {
        rank_n: n,
        max_degree: max_deg,
        allow_wild_tau,
        explored_states: visited.len(),
        canonical_relator_basis: best_state,
        canonicalizing_word: best_word,
    })
}

/// Extracts the truncated degree-`<= max_deg` metabelian quotient relator basis of `alg`.
pub fn extract_metabelian_relators_from_lie(
    alg: &BitLie512,
    generators: &[BitVec512],
    max_deg: usize,
) -> Result<Vec<MetabelianLiePoly>, QuarantineError> {
    alg.validate_bounds()?;
    let n = generators.len();
    let d1 = alg.derived_subspace();
    let d2 = alg.product_subspace(&d1, &d1);

    let mut hall_basis = Vec::new();
    for deg in 1..=max_deg {
        hall_basis.extend(MetabelianLiePoly::enumerate_basis_degree(n, deg));
    }
    let total_hall = hall_basis.len();
    if total_hall == 0 || total_hall > MAX_DIM_512 {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: total_hall,
            max_supported: MAX_DIM_512,
        });
    }

    let mut eval_images = Vec::with_capacity(total_hall);
    for mon in &hall_basis {
        let mut cur = generators[(mon.seq[0] - 1) as usize];
        for &g in &mon.seq[1..] {
            cur = alg.bracket_vecs(&cur, &generators[(g - 1) as usize]);
        }
        eval_images.push(d2.reduce_mod(cur));
    }

    let mut eqs = Vec::new();
    for col in 0..alg.d {
        let mut eq = BitVec512::zero();
        let mut nz = false;
        for (h_idx, img) in eval_images.iter().enumerate() {
            if img.get_bit(col) == 1 {
                eq.set_bit(h_idx);
                nz = true;
            }
        }
        if nz {
            eqs.push(eq);
        }
    }

    let null_vecs = Subspace512::nullspace_of_equations(total_hall, &eqs);
    let mut rels = Vec::with_capacity(null_vecs.len());
    for nv in null_vecs {
        let mut terms = Vec::new();
        for h_idx in 0..total_hall {
            if nv.get_bit(h_idx) == 1 {
                terms.push(hall_basis[h_idx].clone());
            }
        }
        rels.push(MetabelianLiePoly { terms });
    }
    Ok(rref_metabelian_relators(n, max_deg, &rels))
}

// =========================================================================================
// SECTION 5: UMIRBAEV PROPOSITION 1 & COROLLARY 2B FOX-JACOBIAN OBSTRUCTION + WILD PROBE
// =========================================================================================

/// Noncommutative word `y_{i_1} ... y_{i_k}` in `A = GF(2)<y_1, ..., y_n>` (`vec![]` = `1`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AssocWord {
    pub letters: Vec<u8>,
}

impl AssocWord {
    #[inline]
    pub fn degree(&self) -> usize {
        self.letters.len()
    }
}

impl PartialOrd for AssocWord {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AssocWord {
    fn cmp(&self, other: &Self) -> Ordering {
        self.letters
            .len()
            .cmp(&other.letters.len())
            .then_with(|| self.letters.cmp(&other.letters))
    }
}

/// Exact polynomial in the free associative algebra `A = GF(2)<y_1, ..., y_n>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssocPolyF2 {
    pub words: Vec<AssocWord>,
}

impl AssocPolyF2 {
    #[inline]
    pub const fn zero() -> Self {
        Self { words: Vec::new() }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            words: vec![AssocWord {
                letters: Vec::new(),
            }],
        }
    }

    #[inline]
    pub fn generator(i: u8) -> Self {
        Self {
            words: vec![AssocWord { letters: vec![i] }],
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.words.is_empty()
    }

    pub fn from_words(mut ws: Vec<AssocWord>) -> Self {
        ws.sort();
        let mut out = Vec::with_capacity(ws.len());
        for w in ws {
            if out.last() == Some(&w) {
                out.pop();
            } else {
                out.push(w);
            }
        }
        Self { words: out }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut combined = Vec::with_capacity(self.words.len() + other.words.len());
        combined.extend_from_slice(&self.words);
        combined.extend_from_slice(&other.words);
        Self::from_words(combined)
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut prod = Vec::with_capacity(self.words.len() * other.words.len());
        for w1 in &self.words {
            for w2 in &other.words {
                let mut letters = Vec::with_capacity(w1.letters.len() + w2.letters.len());
                letters.extend_from_slice(&w1.letters);
                letters.extend_from_slice(&w2.letters);
                prod.push(AssocWord { letters });
            }
        }
        Self::from_words(prod)
    }

    /// Associative commutator `[self, other] = self * other + other * self` over `GF(2)`.
    #[inline]
    pub fn comm(&self, other: &Self) -> Self {
        self.mul(other).add(&other.mul(self))
    }

    /// Projects `self` to `B = A / C = GF(2)[z_1, ..., z_n]` by sorting letters of each word.
    pub fn abelianize(&self) -> Self {
        let mut sorted_ws = Vec::with_capacity(self.words.len());
        for w in &self.words {
            let mut letters = w.letters.clone();
            letters.sort_unstable();
            sorted_ws.push(AssocWord { letters });
        }
        Self::from_words(sorted_ws)
    }

    /// Exact membership test `self in C` (the commutator ideal of `A = GF(2)<y_1, ..., y_n>`).
    #[inline]
    pub fn is_in_commutator_ideal(&self) -> bool {
        self.abelianize().is_zero()
    }

    /// Extracts the homogeneous component of degree `deg`.
    pub fn homogeneous_part(&self, deg: usize) -> Self {
        let ws = self
            .words
            .iter()
            .filter(|w| w.degree() == deg)
            .cloned()
            .collect();
        Self { words: ws }
    }

    /// Embeds a `MetabelianLiePoly` element into `A = GF(2)<y_1, ..., y_n>` via `[u, v] = uv + vu`.
    pub fn from_metabelian_lie(poly: &MetabelianLiePoly) -> Self {
        let mut acc = Self::zero();
        for mon in &poly.terms {
            if mon.seq.is_empty() {
                continue;
            }
            let mut cur = Self::generator(mon.seq[0]);
            for &v in &mon.seq[1..] {
                cur = cur.comm(&Self::generator(v));
            }
            acc = acc.add(&cur);
        }
        acc
    }

    /// Unique Fox right-derivative decomposition in `I_A = A y_1 (+) ... (+) A y_n`.
    pub fn fox_right_derivatives(
        &self,
        n: usize,
        component_idx: usize,
    ) -> Result<Vec<AssocPolyF2>, QuarantineError> {
        let mut buckets: Vec<Vec<AssocWord>> = vec![Vec::new(); n];
        for w in &self.words {
            let last = match w.letters.last() {
                Some(&v) => v,
                None => {
                    return Err(QuarantineError::FoxConstantTermNonZero {
                        component: component_idx,
                    })
                }
            };
            if last == 0 || (last as usize) > n {
                return Err(QuarantineError::MetabelianGeneratorOutOfBounds {
                    gen_idx: last,
                    rank_n: n,
                });
            }
            let prefix = w.letters[..w.letters.len() - 1].to_vec();
            buckets[(last - 1) as usize].push(AssocWord { letters: prefix });
        }
        Ok(buckets.into_iter().map(AssocPolyF2::from_words).collect())
    }
}

/// Certificate from Umirbaev Proposition 1, Corollary 1, & Corollary 2b Fox-Jacobian Obstruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoxJacobianWildnessCert {
    pub rank_n: usize,
    pub koszul_row_shears_applied: usize,
    pub reduced_matrix_in_commutator_ideal: bool,
    pub trace_deg2_projection: AssocPolyF2,
    pub active_deg2_commutator_pairs: Vec<(u8, u8)>,
    pub is_wild_certified: bool,
}

/// Applies Umirbaev Proposition 1, Corollary 1, and Corollary 2b Koszul left-elementary row
/// reduction to an IA-endomorphism `phi = (f_1, ..., f_n)` of `A = GF(2)<y_1, ..., y_n>`.
pub fn certify_fox_jacobian_wildness(
    n: usize,
    components: &[AssocPolyF2],
) -> Result<FoxJacobianWildnessCert, QuarantineError> {
    if components.len() != n {
        return Err(QuarantineError::FoxEndomorphismLengthMismatch {
            expected_n: n,
            found: components.len(),
        });
    }
    if n < 3 {
        return Err(QuarantineError::WildProbeRequiresAtLeastThreeGenerators { found: n });
    }

    let mut deltas: Vec<AssocPolyF2> = Vec::with_capacity(n);
    for (i, fi) in components.iter().enumerate() {
        let yi = AssocPolyF2::generator((i + 1) as u8);
        let diff = fi.add(&yi);
        if !diff.is_in_commutator_ideal() {
            return Err(QuarantineError::FoxNotIAEndomorphismModCommutator { component: i + 1 });
        }
        deltas.push(diff);
    }

    let mut mat: Vec<Vec<AssocPolyF2>> = Vec::with_capacity(n);
    for (i, diff) in deltas.iter().enumerate() {
        mat.push(diff.fox_right_derivatives(n, i + 1)?);
    }

    let mut koszul_shears = 0usize;
    for row_i in 0..n {
        let mut guard = 0usize;
        while guard < 256 {
            guard += 1;
            let mut found_step: Option<(usize, usize, AssocPolyF2, AssocPolyF2)> = None;
            for col_k in (0..n).rev() {
                if col_k == row_i {
                    continue;
                }
                let ab_k = mat[row_i][col_k].abelianize();
                let mon_m = match ab_k.words.first() {
                    Some(w) => w.clone(),
                    None => continue,
                };
                let zk = (col_k + 1) as u8;
                for col_j in 0..n {
                    if col_j == col_k || col_j == row_i {
                        continue;
                    }
                    let zj = (col_j + 1) as u8;
                    if let Some(pos) = mon_m.letters.iter().position(|&x| x == zj) {
                        let mut u_letters = mon_m.letters.clone();
                        u_letters.remove(pos);
                        let mut partner = u_letters.clone();
                        partner.push(zk);
                        partner.sort_unstable();
                        let ab_j = mat[row_i][col_j].abelianize();
                        if ab_j
                            .words
                            .binary_search(&AssocWord { letters: partner })
                            .is_ok()
                        {
                            let u_poly = AssocPolyF2 {
                                words: vec![AssocWord { letters: u_letters }],
                            };
                            let mult_for_k = u_poly.mul(&AssocPolyF2::generator(zj));
                            let mult_for_j = u_poly.mul(&AssocPolyF2::generator(zk));
                            found_step = Some((col_j, col_k, mult_for_j, mult_for_k));
                            break;
                        }
                    }
                }
                if found_step.is_some() {
                    break;
                }
            }

            if let Some((col_j, col_k, mult_for_j, mult_for_k)) = found_step {
                let row_j_snapshot = mat[col_j].clone();
                let row_k_snapshot = mat[col_k].clone();
                mat[row_i][col_j] = mat[row_i][col_j].add(&mult_for_j);
                mat[row_i][col_k] = mat[row_i][col_k].add(&mult_for_k);
                for r in 0..n {
                    if !row_j_snapshot[r].is_zero() {
                        let term = mult_for_j.mul(&row_j_snapshot[r]);
                        mat[row_i][r] = mat[row_i][r].add(&term);
                    }
                    if !row_k_snapshot[r].is_zero() {
                        let term = mult_for_k.mul(&row_k_snapshot[r]);
                        mat[row_i][r] = mat[row_i][r].add(&term);
                    }
                }
                koszul_shears += 1;
            } else {
                break;
            }
        }
    }

    for i in 0..n {
        for j in 0..n {
            if !mat[i][j].is_in_commutator_ideal() {
                return Err(QuarantineError::FoxKoszulReductionResidualOutsideCommutator {
                    row: i + 1,
                    col: j + 1,
                });
            }
        }
    }

    let mut trace = AssocPolyF2::zero();
    for i in 0..n {
        trace = trace.add(&mat[i][i]);
    }
    let trace_deg2 = trace.homogeneous_part(2);

    let mut active_pairs = Vec::new();
    for i in 2..=(n as u8) {
        for j in 1..i {
            let lead_word = AssocWord {
                letters: vec![i, j],
            };
            if trace_deg2.words.binary_search(&lead_word).is_ok() {
                active_pairs.push((j, i));
            }
        }
    }
    let is_wild_certified = !trace_deg2.is_zero();

    Ok(FoxJacobianWildnessCert {
        rank_n: n,
        koszul_row_shears_applied: koszul_shears,
        reduced_matrix_in_commutator_ideal: true,
        trace_deg2_projection: trace_deg2,
        active_deg2_commutator_pairs: active_pairs,
        is_wild_certified,
    })
}

/// Result of probing a finite-dimensional char-2 Lie algebra presentation for wild Chein invariance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WildCheinPresentationProbe {
    pub num_generators: usize,
    pub generated_subalgebra_dim: usize,
    pub total_triples_tested: usize,
    pub nontrivial_cubic_triples: usize,
    pub valid_automorphism_triples: usize,
    pub involutory_automorphism_triples: usize,
    pub all_chein_triples_preserve_relations: bool,
}

/// Exact `A (+) A` graph-closure probe testing whether Umirbaev's wild cubic Chein involution
/// `tau_{i1; i2, i3}: g_{i1} -> g_{i1} + [[g_{i2}, g_{i3}], g_{i1}]` extends to a well-defined
/// involutory Lie automorphism on the finite-dimensional `GF(2)` Lie algebra generated by `gens`.
pub fn probe_wild_chein_invariance(
    alg: &BitLie512,
    gens: &[BitVec512],
) -> Result<WildCheinPresentationProbe, QuarantineError> {
    alg.validate_jacobi_lie()?;
    if 2 * alg.d > MAX_DIM_512 {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: 2 * alg.d,
            max_supported: MAX_DIM_512,
        });
    }
    let m = gens.len();
    if m < 3 {
        return Err(QuarantineError::WildProbeRequiresAtLeastThreeGenerators { found: m });
    }

    let mut a_gen = Subspace512::from_spanning(alg.d, gens);
    loop {
        let prev = a_gen.dim();
        let prod = alg.product_subspace(&a_gen, &a_gen);
        a_gen = a_gen.sum(&prod);
        if a_gen.dim() == prev {
            break;
        }
    }
    let gen_dim = a_gen.dim();

    let pack_pair = |u: &BitVec512, v: &BitVec512| -> BitVec512 {
        let mut out = *u;
        for bit in 0..alg.d {
            if v.get_bit(bit) == 1 {
                out.set_bit(alg.d + bit);
            }
        }
        out
    };
    let unpack_pair = |uv: &BitVec512| -> (BitVec512, BitVec512) {
        let mut u = BitVec512::zero();
        let mut v = BitVec512::zero();
        for bit in 0..alg.d {
            if uv.get_bit(bit) == 1 {
                u.set_bit(bit);
            }
            if uv.get_bit(alg.d + bit) == 1 {
                v.set_bit(bit);
            }
        }
        (u, v)
    };

    let mut total_triples = 0usize;
    let mut nontrivial_cubic = 0usize;
    let mut valid_autos = 0usize;
    let mut involutory_autos = 0usize;

    for i1 in 0..m {
        for i2 in 0..m {
            if i2 == i1 {
                continue;
            }
            for i3 in (i2 + 1)..m {
                if i3 == i1 {
                    continue;
                }
                total_triples += 1;
                let g23 = alg.bracket_vecs(&gens[i2], &gens[i3]);
                let delta = alg.bracket_vecs(&g23, &gens[i1]);
                if !delta.is_zero() {
                    nontrivial_cubic += 1;
                }
                let mut imgs = gens.to_vec();
                { let __tmp_val = imgs[i1].xor(&delta); imgs[i1] = __tmp_val; }

                let mut gamma = Subspace512::empty(2 * alg.d);
                for k in 0..m {
                    gamma.insert(pack_pair(&gens[k], &imgs[k]));
                }
                loop {
                    let prev = gamma.dim();
                    let snapshot = gamma.rows.clone();
                    for a in 0..snapshot.len() {
                        let (ua, va) = unpack_pair(&snapshot[a]);
                        for b in (a + 1)..snapshot.len() {
                            let (ub, vb) = unpack_pair(&snapshot[b]);
                            let br_u = alg.bracket_vecs(&ua, &ub);
                            let br_v = alg.bracket_vecs(&va, &vb);
                            gamma.insert(pack_pair(&br_u, &br_v));
                        }
                    }
                    if gamma.dim() == prev || gamma.dim() > gen_dim {
                        break;
                    }
                }

                if gamma.dim() == gen_dim {
                    let mut img_sub = Subspace512::empty(alg.d);
                    for row in &gamma.rows {
                        let (_u, v) = unpack_pair(row);
                        img_sub.insert(v);
                    }
                    if img_sub.dim() == gen_dim {
                        valid_autos += 1;
                        let mut inv_ok = true;
                        for g in gens {
                            let rem1 = gamma.reduce_mod(pack_pair(g, &BitVec512::zero()));
                            let (zero1, tau_g) = unpack_pair(&rem1);
                            let rem2 = gamma.reduce_mod(pack_pair(&tau_g, &BitVec512::zero()));
                            let (zero2, tau2_g) = unpack_pair(&rem2);
                            if !zero1.is_zero() || !zero2.is_zero() || tau2_g != *g {
                                inv_ok = false;
                                break;
                            }
                        }
                        if inv_ok {
                            involutory_autos += 1;
                        }
                    }
                }
            }
        }
    }

    Ok(WildCheinPresentationProbe {
        num_generators: m,
        generated_subalgebra_dim: gen_dim,
        total_triples_tested: total_triples,
        nontrivial_cubic_triples: nontrivial_cubic,
        valid_automorphism_triples: valid_autos,
        involutory_automorphism_triples: involutory_autos,
        all_chein_triples_preserve_relations: involutory_autos == total_triples,
    })
}

// =========================================================================================
// SECTION 6: UNIFIED JSON EXPORT RECORD & HARDENED ATOMIC CHECKPOINT/RESUME BATCH RUNNER
// =========================================================================================

/// Unified per-candidate invariant export bundle ready for `char2_lie_db_v2_suite` JSONL ingestion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnnulmentMetabelianExportRecord {
    pub candidate_id: String,
    pub pr_cert: PetschickReunbrouckCertificate,
    pub wild_probe: Option<WildCheinPresentationProbe>,
}

fn escape_json_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7E => out.push(b as char),
            _ => {
                out.push_str(&format!("\\u{:04x}", b));
            }
        }
    }
    out
}

fn opt_rational_json(r: Option<RationalU64>) -> String {
    match r {
        Some(v) => format!("[{},{}]", v.num, v.den),
        None => "null".to_string(),
    }
}

fn opt_u64_json(v: Option<u64>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn opt_usize_json(v: Option<usize>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn slice_usize_json(xs: &[usize]) -> String {
    let mut s = String::from("[");
    for (idx, x) in xs.iter().enumerate() {
        if idx > 0 {
            s.push(',');
        }
        s.push_str(&x.to_string());
    }
    s.push(']');
    s
}

impl AnnulmentMetabelianExportRecord {
    /// Serializes the invariant record as a deterministic single-line 7-bit ASCII JSON object.
    pub fn to_json_line(&self) -> String {
        let c = &self.pr_cert;
        let probe_json = match &self.wild_probe {
            Some(wp) => format!(
                concat!(
                    "{{"num_generators":{},"generated_dim":{},"total_triples":{},",
                    ""nontrivial_cubic_triples":{},"involutory_triples":{},",
                    ""all_preserve_relations":{}}}"
                ),
                wp.num_generators,
                wp.generated_subalgebra_dim,
                wp.total_triples_tested,
                wp.nontrivial_cubic_triples,
                wp.involutory_automorphism_triples,
                wp.all_chein_triples_preserve_relations
            ),
            None => "null".to_string(),
        };
        format!(
            concat!(
                "{{"candidate_id":"{}","dim":{},"is_abelian":{},",
                ""is_alternating":{},"is_jacobi_lie":{},"is_initially_gaunt":{},",
                ""is_soluble":{},"is_nilpotent":{},"nilpotency_class":{},",
                ""ucs_factor_ranks":{},"annihilator_weight":{},"derived_weight_w_i":{},",
                ""split_center_rank_z":{},"twice_derived_excision_level":{},",
                ""derived_excision_level_rat":{},"qpc_dim":{},",
                ""terminal_gaunt_matches_qpc":{},"cocentral_drop_signature":{},",
                ""num_excisions":{},"free_class2_generators_m":{},",
                ""omega_thm_a_rat":{},"omega_thm_b_subalg_rat":{},"omega_thm_c_rat":{},",
                ""omega_thm_d_rat":{},"omega_thm_3_7_rat":{},"omega_prop_3_4_rat":{},",
                ""omega_best_lower_bound_rat":{},"lazard_chi_2":{},",
                ""lazard_shift_2en":{},"glauberman_char2_eligible":{},",
                ""wild_chein_probe":{}}}"
            ),
            escape_json_ascii(&self.candidate_id),
            c.dim,
            c.is_abelian,
            c.is_alternating,
            c.is_jacobi_lie,
            c.is_initially_gaunt,
            c.is_soluble,
            c.is_nilpotent,
            opt_usize_json(c.nilpotency_class),
            slice_usize_json(&c.ucs_factor_ranks),
            opt_u64_json(c.annihilator_weight),
            opt_u64_json(c.derived_weight_w_i),
            c.split_center_rank_z,
            opt_u64_json(c.twice_derived_excision_level),
            opt_rational_json(c.derived_excision_level),
            c.qpc_dim,
            c.terminal_gaunt_matches_qpc,
            slice_usize_json(&c.cocentral_drop_signature),
            c.excision_steps.len(),
            opt_usize_json(c.free_class2_generators_m),
            opt_rational_json(c.omega_thm_a),
            opt_rational_json(c.omega_thm_b_subalg),
            opt_rational_json(c.omega_thm_c_soluble_lie),
            opt_rational_json(c.omega_thm_d_free_class2),
            opt_rational_json(c.omega_thm_3_7),
            opt_rational_json(c.omega_prop_3_4_telescoped),
            opt_rational_json(c.omega_best_lower_bound),
            c.lazard_chi_2,
            c.lazard_shift_2en_unramified,
            c.glauberman_char2_eligible,
            probe_json
        )
    }
}

/// Candidate item fed into the Red-Team hardened batch runner.
#[derive(Clone, Debug)]
pub struct BatchCandidate {
    pub candidate_id: String,
    pub algebra: BitLie512,
    pub require_strict_alternating: bool,
    pub optional_chein_probe_gens: Option<Vec<BitVec512>>,
}

/// Persistent state stored atomically in `checkpoint_path`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchCheckpointState {
    pub next_index: usize,
    pub certified_count: usize,
    pub quarantined_count: usize,
}

/// POSIX-atomic `.tmp` write + `sync_all()` + `fs::rename()` persistence helper.
pub fn atomic_write_bytes(target_path: &Path, payload: &[u8]) -> Result<(), QuarantineError> {
    let mut tmp_os = target_path.as_os_str().to_os_string();
    tmp_os.push(".tmp");
    let tmp_path = PathBuf::from(tmp_os);

    {
        let mut tmp_file = OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(true)
            .open(&tmp_path)
            .map_err(|e| QuarantineError::IoFailure {
                context: "open_tmp_file".to_string(),
                message: e.to_string(),
            })?;
        tmp_file
            .write_all(payload)
            .map_err(|e| QuarantineError::IoFailure {
                context: "write_tmp_file".to_string(),
                message: e.to_string(),
            })?;
        tmp_file.flush().map_err(|e| QuarantineError::IoFailure {
            context: "flush_tmp_file".to_string(),
            message: e.to_string(),
        })?;
        tmp_file
            .sync_all()
            .map_err(|e| QuarantineError::IoFailure {
                context: "sync_tmp_file".to_string(),
                message: e.to_string(),
            })?;
    }

    fs::rename(&tmp_path, target_path).map_err(|e| QuarantineError::IoFailure {
        context: "atomic_rename_tmp_to_target".to_string(),
        message: e.to_string(),
    })?;

    if let Some(parent) = target_path.parent() {
        if !parent.as_os_str().is_empty() {
            if let Ok(dir_handle) = File::open(parent) {
                let _ = dir_handle.sync_all();
            }
        }
    }
    Ok(())
}

fn read_checkpoint_state(checkpoint_path: &Path) -> Result<BatchCheckpointState, QuarantineError> {
    if !checkpoint_path.exists() {
        return Ok(BatchCheckpointState {
            next_index: 0,
            certified_count: 0,
            quarantined_count: 0,
        });
    }
    let f = File::open(checkpoint_path).map_err(|e| QuarantineError::IoFailure {
        context: "open_checkpoint".to_string(),
        message: e.to_string(),
    })?;
    let reader = BufReader::new(f);
    let mut state = BatchCheckpointState {
        next_index: 0,
        certified_count: 0,
        quarantined_count: 0,
    };
    for line_res in reader.lines() {
        let line = line_res.map_err(|e| QuarantineError::IoFailure {
            context: "read_checkpoint_line".to_string(),
            message: e.to_string(),
        })?;
        for token in line.split_whitespace() {
            if let Some(v) = token.strip_prefix("NEXT=") {
                if let Ok(n) = v.parse::<usize>() {
                    state.next_index = n;
                }
            } else if let Some(v) = token.strip_prefix("CERTIFIED=") {
                if let Ok(n) = v.parse::<usize>() {
                    state.certified_count = n;
                }
            } else if let Some(v) = token.strip_prefix("QUARANTINED=") {
                if let Ok(n) = v.parse::<usize>() {
                    state.quarantined_count = n;
                }
            }
        }
    }
    Ok(state)
}

/// Red-Team hardened batch runner with exact iterator fast-forward across certified and
/// quarantined records, OS `sync_all()` flushes, and `.tmp` + `rename()` atomic checkpoints.
pub fn run_annulment_metabelian_batch(
    candidates: &[BatchCandidate],
    checkpoint_path: &Path,
    discoveries_jsonl_path: &Path,
    quarantine_jsonl_path: &Path,
) -> Result<BatchCheckpointState, QuarantineError> {
    let mut state = read_checkpoint_state(checkpoint_path)?;
    if state.next_index >= candidates.len() {
        return Ok(state);
    }

    let mut disc_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(discoveries_jsonl_path)
        .map_err(|e| QuarantineError::IoFailure {
            context: "open_discoveries_jsonl".to_string(),
            message: e.to_string(),
        })?;

    let mut quar_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(quarantine_jsonl_path)
        .map_err(|e| QuarantineError::IoFailure {
            context: "open_quarantine_jsonl".to_string(),
            message: e.to_string(),
        })?;

    for (idx, item) in candidates.iter().enumerate().skip(state.next_index) {
        let eval_res: Result<AnnulmentMetabelianExportRecord, QuarantineError> = (|| {
            if item.require_strict_alternating {
                item.algebra.validate_alternating()?;
            }
            let pr_cert = item.algebra.analyze_petschick_reunbrouck()?;
            let wild_probe = match &item.optional_chein_probe_gens {
                Some(gens) => Some(probe_wild_chein_invariance(&item.algebra, gens)?),
                None => None,
            };
            Ok(AnnulmentMetabelianExportRecord {
                candidate_id: item.candidate_id.clone(),
                pr_cert,
                wild_probe,
            })
        })();

        match eval_res {
            Ok(rec) => {
                let mut line = rec.to_json_line();
                line.push('\n');
                disc_file
                    .write_all(line.as_bytes())
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "write_discovery_line".to_string(),
                        message: e.to_string(),
                    })?;
                disc_file.flush().map_err(|e| QuarantineError::IoFailure {
                    context: "flush_discovery_line".to_string(),
                    message: e.to_string(),
                })?;
                disc_file
                    .sync_all()
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "sync_discovery_line".to_string(),
                        message: e.to_string(),
                    })?;
                state.certified_count += 1;
            }
            Err(q_err) => {
                let trap_line = format!(
                    "{{\"index\":{},\"candidate_id\":\"{}\",\"quarantine_error\":\"{}\"}}\n",
                    idx,
                    escape_json_ascii(&item.candidate_id),
                    escape_json_ascii(&q_err.to_string())
                );
                quar_file
                    .write_all(trap_line.as_bytes())
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "write_quarantine_line".to_string(),
                        message: e.to_string(),
                    })?;
                quar_file.flush().map_err(|e| QuarantineError::IoFailure {
                    context: "flush_quarantine_line".to_string(),
                    message: e.to_string(),
                })?;
                quar_file
                    .sync_all()
                    .map_err(|e| QuarantineError::IoFailure {
                        context: "sync_quarantine_line".to_string(),
                        message: e.to_string(),
                    })?;
                state.quarantined_count += 1;
            }
        }

        state.next_index = idx + 1;
        let ckpt_payload = format!(
            "NEXT={} CERTIFIED={} QUARANTINED={}\n",
            state.next_index, state.certified_count, state.quarantined_count
        );
        atomic_write_bytes(checkpoint_path, ckpt_payload.as_bytes())?;
    }

    Ok(state)
}

// =========================================================================================
// SECTION 7: CANONICAL TEST ALGEBRA CONSTRUCTORS & COMPREHENSIVE UNIT TEST SUITE
// =========================================================================================

/// Constructs Petschick-Reunbrouck Example 3.9 (`d = 6` class-3 alternating algebra:
/// `[a_1, a_2] = [a_3, a_4] = x`, `[a_1, x] = y`, basis `0:a_1, 1:a_2, 2:a_3, 3:a_4, 4:x, 5:y`).
pub fn build_example_3_9_algebra() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(6, &[(0, 1, 4), (2, 3, 4), (0, 4, 5)])
}

/// Constructs the 3D Heisenberg Lie algebra `h(GF(2))` (`[x, y] = z`, basis `0:x, 1:y, 2:z`).
pub fn build_heisenberg_gf2() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(3, &[(0, 1, 2)])
}

/// Constructs the free class-2 nilpotent Lie algebra `F_{2, m}` over `GF(2)` (`d = m + binom(m, 2)`).
pub fn build_free_class2_lie(m: usize) -> Result<BitLie512, QuarantineError> {
    let binom_m2 = (m * m.saturating_sub(1)) / 2;
    let d = m + binom_m2;
    let mut triples = Vec::with_capacity(binom_m2);
    let mut z_idx = m;
    for i in 0..m {
        for j in (i + 1)..m {
            triples.push((i, j, z_idx));
            z_idx += 1;
        }
    }
    BitLie512::from_alternating_triples(d, &triples)
}

/// Constructs the 3D centerless solvable Lie algebra `Jordan_Borel3_F2` over `GF(2)`:
/// basis `0:h, 1:e_1, 2:e_2` with `[h, e_1] = e_1`, `[h, e_2] = e_1 + e_2`, `[e_1, e_2] = 0`.
pub fn build_jordan_borel3_f2() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(3, &[(0, 1, 1), (0, 2, 1), (0, 2, 2)])
}

/// Constructs the 3D simple Zassenhaus/Kaplansky Lie algebra `W(1; 2)'` over `GF(2)`:
/// divided-power basis `0:u_0, 1:u_1, 2:u_2` with `[u_0, u_1] = u_0`, `[u_0, u_2] = u_1`,
/// `[u_1, u_2] = u_2`.
pub fn build_simple_w1_2_derived() -> Result<BitLie512, QuarantineError> {
    BitLie512::from_alternating_triples(3, &[(0, 1, 0), (0, 2, 1), (1, 2, 2)])
}

/// Direct sum `A (+) B` of two `BitLie512` algebras (`d_A + d_B <= 512`).
pub fn direct_sum_algebras(a: &BitLie512, b: &BitLie512) -> Result<BitLie512, QuarantineError> {
    let total_d = a.d + b.d;
    let mut out = BitLie512::new_abelian(total_d)?;
    for i in 0..a.d {
        for j in 0..a.d {
            out.comm[i * total_d + j] = a.comm[i * a.d + j];
        }
    }
    for i in 0..b.d {
        for j in 0..b.d {
            let src = b.comm[i * b.d + j];
            let mut shifted = BitVec512::zero();
            for bit in 0..b.d {
                if src.get_bit(bit) == 1 {
                    shifted.set_bit(a.d + bit);
                }
            }
            out.comm[(a.d + i) * total_d + (a.d + j)] = shifted;
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_petschick_reunbrouck_example_3_9_and_gl6_basis_invariance() {
        let ex = build_example_3_9_algebra().expect("valid Example 3.9");
        let cert = ex.analyze_petschick_reunbrouck().expect("PR analysis");

        assert!(cert.is_alternating);
        assert!(!cert.is_jacobi_lie);
        assert!(cert.is_nilpotent);
        assert_eq!(cert.nilpotency_class, Some(3));
        assert_eq!(cert.ucs_factor_ranks, vec![1, 1, 4]);
        assert_eq!(cert.annihilator_weight, Some(9));
        assert_eq!(cert.derived_weight_w_i, Some(1));
        assert_eq!(cert.split_center_rank_z, 0);
        assert_eq!(cert.twice_derived_excision_level, Some(8));
        assert_eq!(
            cert.derived_excision_level,
            Some(RationalU64::from_nonzero_den(4, 1))
        );

        assert_eq!(
            cert.omega_thm_a,
            Some(RationalU64::from_nonzero_den(1, 10))
        );
        assert_eq!(
            cert.omega_thm_3_7,
            Some(RationalU64::from_nonzero_den(1, 2))
        );
        assert_eq!(
            cert.omega_prop_3_4_telescoped,
            Some(RationalU64::from_nonzero_den(2, 3))
        );
        assert_eq!(cert.omega_thm_c_soluble_lie, None);
        assert_eq!(
            cert.omega_best_lower_bound,
            Some(RationalU64::from_nonzero_den(2, 3))
        );
        assert_eq!(cert.qpc_dim, 0);
        assert!(cert.terminal_gaunt_matches_qpc);
        assert_eq!(cert.cocentral_drop_signature, vec![5, 2, 0]);

        let mut basis = (0..6).map(BitVec512::basis).collect::<Vec<_>>();
        { let __tmp_val = basis[0].xor(&basis[4]).xor(&basis[5]); basis[0] = __tmp_val; }
        { let __tmp_val = basis[1].xor(&basis[3]).xor(&basis[4]); basis[1] = __tmp_val; }
        { let __tmp_val = basis[2].xor(&basis[0]); basis[2] = __tmp_val; }
        { let __tmp_val = basis[4].xor(&basis[5]); basis[4] = __tmp_val; }
        let scrambled = ex.change_basis(&basis).expect("invertible GL(6, GF(2))");
        let sc_cert = scrambled
            .analyze_petschick_reunbrouck()
            .expect("scrambled PR analysis");

        assert_eq!(sc_cert.ucs_factor_ranks, cert.ucs_factor_ranks);
        assert_eq!(sc_cert.annihilator_weight, cert.annihilator_weight);
        assert_eq!(sc_cert.derived_excision_level, cert.derived_excision_level);
        assert_eq!(sc_cert.omega_best_lower_bound, cert.omega_best_lower_bound);
        assert_eq!(
            sc_cert.cocentral_drop_signature,
            cert.cocentral_drop_signature
        );
        assert_eq!(sc_cert.qpc_dim, 0);
    }

    #[test]
    fn test_heisenberg_free_class2_glauberman_and_conductor_sieves() {
        let heis = build_heisenberg_gf2().expect("valid Heisenberg");
        let h_cert = heis.analyze_petschick_reunbrouck().expect("Heisenberg PR");
        assert!(h_cert.is_jacobi_lie);
        assert_eq!(h_cert.nilpotency_class, Some(2));
        assert_eq!(h_cert.ucs_factor_ranks, vec![1, 2]);
        assert_eq!(h_cert.annihilator_weight, Some(2));
        assert_eq!(
            h_cert.omega_thm_a,
            Some(RationalU64::from_nonzero_den(1, 3))
        );
        assert_eq!(h_cert.omega_thm_b_subalg, None);
        assert_eq!(h_cert.omega_thm_c_soluble_lie, Some(RationalU64::one()));
        assert_eq!(h_cert.omega_thm_3_7, Some(RationalU64::one()));
        assert_eq!(h_cert.omega_best_lower_bound, Some(RationalU64::one()));
        assert_eq!(h_cert.cocentral_drop_signature, vec![2, 0]);
        assert_eq!(h_cert.lazard_chi_2, 2);
        assert_eq!(h_cert.lazard_shift_2en_unramified, 6);
        assert!(h_cert.glauberman_char2_eligible);

        let sub_x = Subspace512::from_spanning(3, &[BitVec512::basis(0)]);
        let g_cert = heis
            .glauberman_truncated_exp_orbit_log2(&sub_x)
            .expect("c=2 Glauberman valid");
        assert_eq!(g_cert.normalizer_dim, 2);
        assert_eq!(g_cert.orbit_index_log2, 1);
        assert!(g_cert.coset_involutions_verified);

        let filiform_c3 =
            BitLie512::from_alternating_triples(4, &[(0, 1, 2), (0, 2, 3)]).expect("filiform");
        assert!(filiform_c3.is_jacobi_lie());
        let sub_e1 = Subspace512::from_spanning(4, &[BitVec512::basis(1)]);
        assert_eq!(
            filiform_c3.glauberman_truncated_exp_orbit_log2(&sub_e1),
            Err(QuarantineError::GlaubermanClassExceedsChar2Boundary { class_c: Some(3) })
        );
        let ideal_i = Subspace512::from_spanning(
            4,
            &[BitVec512::basis(1), BitVec512::basis(2), BitVec512::basis(3)],
        );
        let sub_t = Subspace512::from_spanning(4, &[BitVec512::basis(3)]);
        let shear = filiform_c3
            .conductor_shear_orbit_log2(&ideal_i, &sub_t, 1)
            .expect("division-free conductor shear");
        assert_eq!(shear.general_orbit_log2, 1);
        assert_eq!(shear.alternating_rank1_orbit_log2, Some(2));
        assert_eq!(shear.effective_orbit_log2, 2);

        let f23 = build_free_class2_lie(3).expect("F_{2,3}");
        let f23_cert = f23.analyze_petschick_reunbrouck().expect("F_{2,3} PR");
        assert_eq!(f23_cert.free_class2_generators_m, Some(3));
        assert_eq!(
            f23_cert.omega_thm_b_subalg,
            Some(RationalU64::from_nonzero_den(3, 2))
        );
        assert_eq!(
            f23_cert.omega_thm_d_free_class2,
            Some(RationalU64::from_nonzero_den(2, 1))
        );
        assert_eq!(
            f23_cert.omega_best_lower_bound,
            Some(RationalU64::from_nonzero_den(2, 1))
        );
    }

    #[test]
    fn test_jordan_borel3_vs_simple_w1_2_qpc_extraction() {
        let borel = build_jordan_borel3_f2().expect("Jordan_Borel3_F2");
        let b_cert = borel.analyze_petschick_reunbrouck().expect("Borel PR");
        assert!(b_cert.is_jacobi_lie);
        assert!(!b_cert.is_nilpotent);
        assert!(b_cert.is_soluble);
        assert_eq!(borel.center_subspace().dim(), 0);
        assert_eq!(b_cert.qpc_dim, 0);
        assert_eq!(b_cert.cocentral_drop_signature, vec![3, 0]);
        assert_eq!(b_cert.omega_thm_c_soluble_lie, Some(RationalU64::one()));

        let w12 = build_simple_w1_2_derived().expect("W(1;2)'");
        let w_cert = w12.analyze_petschick_reunbrouck().expect("W(1;2)' PR");
        assert!(w_cert.is_jacobi_lie);
        assert!(w_cert.is_initially_gaunt);
        assert!(!w_cert.is_soluble);
        assert_eq!(w_cert.qpc_dim, 3);
        assert_eq!(w_cert.cocentral_drop_signature, vec![3]);

        let combo = direct_sum_algebras(&borel, &w12).expect("combo");
        let mut mix_basis = (0..6).map(BitVec512::basis).collect::<Vec<_>>();
        { let __tmp_val = mix_basis[0].xor(&mix_basis[3]).xor(&mix_basis[5]); mix_basis[0] = __tmp_val; }
        { let __tmp_val = mix_basis[3].xor(&mix_basis[1]); mix_basis[3] = __tmp_val; }
        { let __tmp_val = mix_basis[2].xor(&mix_basis[4]); mix_basis[2] = __tmp_val; }
        let mixed = combo.change_basis(&mix_basis).expect("GL(6, GF(2)) mix");
        let m_cert = mixed.analyze_petschick_reunbrouck().expect("mixed PR");
        assert_eq!(m_cert.qpc_dim, 3);
        assert!(m_cert.terminal_gaunt_matches_qpc);
        assert_eq!(m_cert.cocentral_drop_signature, vec![6, 3]);
    }

    #[test]
    fn test_umirbaev_metabelian_involutions_and_orbit_bfs() {
        assert_eq!(MetabelianLiePoly::enumerate_basis_degree(4, 2).len(), 6);
        assert_eq!(MetabelianLiePoly::enumerate_basis_degree(4, 3).len(), 20);
        assert_eq!(MetabelianLiePoly::enumerate_basis_degree(4, 4).len(), 45);

        let n = 4usize;
        let eps = UmirbaevMove::TameQuadraticEpsilon
            .generator_images(n)
            .expect("epsilon");
        let tau = UmirbaevMove::WildCheinTau
            .generator_images(n)
            .expect("tau");
        let t12 = UmirbaevMove::Transvection12
            .generator_images(n)
            .expect("t12");
        let cyc = UmirbaevMove::CyclicShift
            .generator_images(n)
            .expect("cyc");

        for i in 1..=4u8 {
            let xi = MetabelianLiePoly::generator(i);
            assert_eq!(
                t12[(i - 1) as usize]
                    .apply_endomorphism(&t12, None)
                    .expect("t12^2"),
                xi
            );
            assert_eq!(
                eps[(i - 1) as usize]
                    .apply_endomorphism(&eps, None)
                    .expect("eps^2"),
                xi
            );
            assert_eq!(
                tau[(i - 1) as usize]
                    .apply_endomorphism(&tau, None)
                    .expect("tau^2"),
                xi
            );
            let mut c_iter = xi.clone();
            for _ in 0..4 {
                c_iter = c_iter.apply_endomorphism(&cyc, None).expect("cyc^k");
            }
            assert_eq!(c_iter, xi);
        }

        let r0 = vec![MetabelianLiePoly::generator(1).add(
            &MetabelianLiePoly::generator(3).bracket(&MetabelianLiePoly::generator(4)),
        )];
        let r_twisted = vec![r0[0].apply_endomorphism(&tau, Some(3)).expect("twist")];
        let can_orig =
            canonicalize_metabelian_orbit_bfs(4, 3, &r0, true, 3, 256).expect("BFS orig");
        let can_tw =
            canonicalize_metabelian_orbit_bfs(4, 3, &r_twisted, true, 3, 256).expect("BFS tw");
        assert_eq!(
            can_orig.canonical_relator_basis,
            can_tw.canonical_relator_basis
        );
    }

    #[test]
    fn test_umirbaev_fox_jacobian_wildness_and_chein_probe() {
        let n = 4usize;
        let y1 = AssocPolyF2::generator(1);
        let y2 = AssocPolyF2::generator(2);
        let y3 = AssocPolyF2::generator(3);
        let y4 = AssocPolyF2::generator(4);
        let c23 = y2.comm(&y3);

        let sigma = vec![
            y1.add(&c23.mul(&y1)),
            y2.clone(),
            y3.clone(),
            y4.clone(),
        ];
        let cert_sigma = certify_fox_jacobian_wildness(n, &sigma).expect("sigma Fox");
        assert_eq!(cert_sigma.koszul_row_shears_applied, 0);
        assert!(cert_sigma.reduced_matrix_in_commutator_ideal);
        assert_eq!(cert_sigma.active_deg2_commutator_pairs, vec![(2, 3)]);
        assert!(cert_sigma.is_wild_certified);

        let tau = vec![
            y1.add(&c23.comm(&y1)),
            y2.clone(),
            y3.clone(),
            y4.clone(),
        ];
        let cert_tau = certify_fox_jacobian_wildness(n, &tau).expect("tau Fox");
        assert_eq!(cert_tau.koszul_row_shears_applied, 1);
        assert!(cert_tau.reduced_matrix_in_commutator_ideal);
        assert_eq!(cert_tau.active_deg2_commutator_pairs, vec![(2, 3)]);
        assert!(cert_tau.is_wild_certified);

        let eps = vec![y1.add(&c23), y2.clone(), y3.clone(), y4.clone()];
        let cert_eps = certify_fox_jacobian_wildness(n, &eps).expect("epsilon Fox");
        assert_eq!(cert_eps.koszul_row_shears_applied, 1);
        assert!(cert_eps.trace_deg2_projection.is_zero());
        assert!(!cert_eps.is_wild_certified);

        // 14D free class-3 metabelian Lie algebra `M_{3, 3}`:
        let mut m33_basis = Vec::new();
        for deg in 1..=3 {
            m33_basis.extend(MetabelianLiePoly::enumerate_basis_degree(3, deg));
        }
        assert_eq!(m33_basis.len(), 14);
        let mut idx_map = BTreeMap::new();
        for (i, mon) in m33_basis.iter().enumerate() {
            idx_map.insert(mon.clone(), i);
        }
        let mut m33 = BitLie512::new_abelian(14).expect("14D");
        for i in 0..14 {
            for j in (i + 1)..14 {
                let pi = MetabelianLiePoly {
                    terms: vec![m33_basis[i].clone()],
                };
                let pj = MetabelianLiePoly {
                    terms: vec![m33_basis[j].clone()],
                };
                let br = pi.bracket(&pj).truncate_degree(3);
                let mut bv = BitVec512::zero();
                for t in &br.terms {
                    bv.set_bit(idx_map[t]);
                }
                m33.comm[i * 14 + j] = bv;
                m33.comm[j * 14 + i] = bv;
            }
        }
        let gens_m33 = vec![
            BitVec512::basis(0),
            BitVec512::basis(1),
            BitVec512::basis(2),
        ];
        let probe_ok = probe_wild_chein_invariance(&m33, &gens_m33).expect("M_{3,3} probe");
        assert_eq!(probe_ok.generated_subalgebra_dim, 14);
        assert_eq!(probe_ok.nontrivial_cubic_triples, 3);
        assert!(probe_ok.all_chein_triples_preserve_relations);

        // Jacobi-closed 8D class-4 metabelian quotient `Q_8` (`0:g1, 1:g2, 2:g3, 3:u=[g2,g3],
        // 4:v=[g1,g3], 5:w=[u,g1]=[v,g2], 6:w2=[u,g2], 7:z=[w,g2]=[w2,g1]`, with `[g1,g2]=0`):
        // Wild Chein `tau: g1 -> g1 + w` sends `[g1, g2] = 0` to `[g1 + w, g2] = z != 0`!
        let q8 = BitLie512::from_alternating_triples(
            8,
            &[
                (1, 2, 3),
                (0, 2, 4),
                (3, 0, 5),
                (4, 1, 5),
                (3, 1, 6),
                (5, 1, 7),
                (6, 0, 7),
            ],
        )
        .expect("Q_8");
        assert!(q8.is_jacobi_lie());
        let probe_q8 = probe_wild_chein_invariance(&q8, &gens_m33).expect("Q_8 probe");
        assert!(!probe_q8.all_chein_triples_preserve_relations);
    }

    #[test]
    fn test_atomic_persistence_and_checkpoint_resume_quarantine() {
        let dir = std::env::temp_dir().join("char2_future_annulment_sieve_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");

        let ckpt = dir.join("batch.ckpt");
        let disc = dir.join("discoveries.jsonl");
        let quar = dir.join("quarantine.jsonl");

        let mut bad = build_heisenberg_gf2().expect("heis");
        bad.comm[0] = BitVec512::basis(0);

        let batch_part1 = vec![
            BatchCandidate {
                candidate_id: "heisenberg_gf2".to_string(),
                algebra: build_heisenberg_gf2().expect("heis"),
                require_strict_alternating: true,
                optional_chein_probe_gens: None,
            },
            BatchCandidate {
                candidate_id: "corrupt_self_loop".to_string(),
                algebra: bad,
                require_strict_alternating: true,
                optional_chein_probe_gens: None,
            },
        ];
        let s1 = run_annulment_metabelian_batch(&batch_part1, &ckpt, &disc, &quar).expect("part1");
        assert_eq!(
            s1,
            BatchCheckpointState {
                next_index: 2,
                certified_count: 1,
                quarantined_count: 1
            }
        );

        let mut batch_part2 = batch_part1;
        batch_part2.push(BatchCandidate {
            candidate_id: "w1_2_derived".to_string(),
            algebra: build_simple_w1_2_derived().expect("W(1;2)'"),
            require_strict_alternating: true,
            optional_chein_probe_gens: None,
        });
        let s2 = run_annulment_metabelian_batch(&batch_part2, &ckpt, &disc, &quar).expect("part2");
        assert_eq!(
            s2,
            BatchCheckpointState {
                next_index: 3,
                certified_count: 2,
                quarantined_count: 1
            }
        );
        let _ = fs::remove_dir_all(&dir);

        // Verify BitVec2048 bridge, Lemma 4.1 p=2 constant, Lie-to-metabelian relator extraction,
        // and MetabelianLiePoly -> AssocPolyF2 embedding:
        let bv = BitVec512::basis(511);
        let wide = bv.to_bitvec2048();
        assert_eq!(BitVec512::from_bitvec2048(&wide), Ok(bv));
        assert_eq!(BitLie512::lemma_4_1_lazard_constant_p2(1, 6, 2), 13); // 2*1*6 + 0 + 1 = 13

        let heis = build_heisenberg_gf2().expect("heis");
        let h_gens = vec![
            BitVec512::basis(0),
            BitVec512::basis(1),
            BitVec512::basis(2),
            BitVec512::zero(),
        ];
        let h_rels = extract_metabelian_relators_from_lie(&heis, &h_gens, 2).expect("rels");
        assert!(!h_rels.is_empty());

        let tau_lie = UmirbaevMove::WildCheinTau
            .generator_images(4)
            .expect("tau4");
        let assoc_imgs: Vec<AssocPolyF2> = tau_lie
            .iter()
            .map(AssocPolyF2::from_metabelian_lie)
            .collect();
        let fox_from_lie = certify_fox_jacobian_wildness(4, &assoc_imgs).expect("fox_from_lie");
        assert!(fox_from_lie.is_wild_certified);
    }
}
'''

def resolve_root(arg_root: str) -> Path:
    cand = Path(arg_root).resolve()
    if (cand / "Cargo.toml").exists():
        return cand
    host_default = Path("/home/stevec/rust_projects/char2_lie_hunter")
    if arg_root == "." and (host_default / "Cargo.toml").exists():
        return host_default
    return cand

def fsync_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.tmp_{os.getpid()}")
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--project-root", default=".", help="Path to char2_lie_hunter")
    args, _ = ap.parse_known_args()
    root = resolve_root(args.project_root)
    target = root / REL_TARGET

    clean_chunk = RUST_CHUNK.replace("\u00a0", " ")
    raw_bytes = clean_chunk.encode("ascii")

    if MODE == "write_part_a":
        part_a_path = target.with_name(target.name + ".part_a")
        fsync_write_bytes(part_a_path, raw_bytes)
        print(f"[CHUNK OK] Wrote Part A -> {part_a_path} ({len(raw_bytes)} ASCII bytes)")
    elif MODE == "append_part_b":
        part_a_path = target.with_name(target.name + ".part_a")
        if not part_a_path.exists():
            raise FileNotFoundError(f"Missing {part_a_path} -- run Part A chunk first!")
        combined = part_a_path.read_bytes() + raw_bytes
        got_sha = hashlib.sha256(combined).hexdigest()
        if EXPECTED_FULL_SHA256 and got_sha != EXPECTED_FULL_SHA256:
            raise RuntimeError(f"SHA-256 mismatch on {target}: got {got_sha}, expected {EXPECTED_FULL_SHA256}")
        fsync_write_bytes(target, combined)
        part_a_path.unlink(missing_ok=True)
        print(f"[MODULE COMPLETE] Assembled & SHA-256 verified {target} ({len(combined)} bytes, sha256={got_sha[:16]}...)")

if __name__ == "__main__":
    main()
EOF
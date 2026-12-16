#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 3 (Entries 2-Cooke, 6-Soe-Souza, 8-Gahramanov) -- Part B
# Pure `python3 << 'EOF'` chunk installer -- 100% of math/DB logic is pure Rust.
# Usage on stevec@steve-imac131 (/home/stevec/rust_projects/char2_lie_hunter):
#   bash stage18_chunk3b_transvection_fwht_yb.sh
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse
import hashlib
import os
import sys
from pathlib import Path

REL_TARGET = "src/future_transvection_fwht_yb_sieve.rs"
MODE = "append_part_b"
EXPECTED_FULL_SHA256 = "c8a677e09b6e144c72131d0d147c453227e1ab67f7854d037d3a8185af542a7e"

RUST_CHUNK = r'''            if field.trace_prod(freq, x as u32) == 1 {
                syn |= 1usize << j;
            }
        }
        syndromes[x] = syn;
        if ind_a[x] != 0 {
            block_occupied[syn] = true;
        }
    }

    let active_syndromes = block_occupied.iter().filter(|&&occ| occ).count();
    let mut wrapper_ind = vec![0u8; field.q];
    let mut wrapper_cardinality = 0usize;
    let mut wrapper_contains_set = true;

    for x in 0..field.q {
        if block_occupied[syndromes[x]] {
            wrapper_ind[x] = 1;
            wrapper_cardinality += 1;
        } else if ind_a[x] != 0 {
            wrapper_contains_set = false;
        }
    }

    let wrapper_wiener_l1 = field.scaled_wiener_norm_l1(&wrapper_ind)?;
    let wiener_sq = wrapper_wiener_l1 * wrapper_wiener_l1;
    let bound_shift = 2 * field.n + (lambda_freqs.len() as u32);
    let wrapper_wiener_bound_holds = wiener_sq <= (1u128 << bound_shift);

    // Check self-inverse property on GF(2^n) (0 not allowed in self-inverse unit sets).
    let mut is_self_inverse = ind_a[0] == 0;
    let mut card_a = 0u64;
    for x in 0..field.q {
        if ind_a[x] != 0 {
            card_a += 1;
            if x > 0 {
                let x_inv = field.inv(x as u32) as usize;
                if ind_a[x_inv] == 0 {
                    is_self_inverse = false;
                }
            }
        }
    }

    // Exact additive triad collisions |(x,y,z) in A^3 : x ^ y ^ z = 0| via FWHT:
    // sum_{a in GF(2^n)} W_A(a)^3 == 2^n * |{(x,y,z) in A^3 : x + y + z = 0}|.
    let spec_a = field.fwht_trace_spectrum(ind_a)?;
    let mut cube_sum = 0i128;
    for &wa in &spec_a {
        let w = wa as i128;
        cube_sum += w * w * w;
    }
    let exact_additive_triad_collisions = (cube_sum / (field.q as i128)) as u64;

    let candidate_density = ExactRational::new(card_a, field.q as u64);
    let quarter = ExactRational::new(1, 4);
    let exceeds_quarter_ceiling = candidate_density > quarter;

    Ok(TraceWrapperSupersatReport {
        lambda_size: lambda_freqs.len(),
        active_syndromes,
        wrapper_cardinality,
        wrapper_wiener_l1,
        wrapper_contains_set,
        wrapper_wiener_bound_holds,
        is_self_inverse,
        candidate_density,
        exceeds_quarter_ceiling,
        exact_additive_triad_collisions,
    })
}

/// Cyclic group sum-free classification (Green-Ruzsa / Diananda-Yap) for `N = 2^n - 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CyclicSumFreeRegime {
    /// Type II: at least one prime `p | N` satisfies `p % 3 == 2` (`d_Sigma = (p+1)/(3p)`).
    PrimeMod3Eq2Jump { least_prime: u64 },
    /// Type III: `3 | N` and no prime `p | N` has `p % 3 == 2` (`d_Sigma = 1/3`).
    DivisibleBy3,
    /// Type I: every prime `p | N` satisfies `p % 3 == 1` (`d_Sigma = (N-1)/(3N)`).
    AllPrimesMod3Eq1,
}

/// Report for Soe & Souza Proposition 7.2 Mersenne Prime Factor Jump.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prop72MersenneJumpReport {
    pub n: u32,
    pub lie_dim_mersenne: u64,
    pub regime: CyclicSumFreeRegime,
    pub d_pi_units: ExactRational,
    pub d_pi_full_field: ExactRational,
    pub d_sigma_pi_product: ExactRational,
    pub asymptotic_regime_ceiling: ExactRational,
}

/// Trial-division prime factorization of odd `N = 2^n - 1` (`2 <= n <= 62`).
fn distinct_prime_factors_u64(mut n: u64) -> Vec<u64> {
    let mut primes = Vec::new();
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            primes.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d = if d == 2 { 3 } else { d + 2 };
    }
    if n > 1 {
        primes.push(n);
    }
    primes
}

/// Soe & Souza Proposition 7.2 ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490)):
/// Computes exact reduced rationals `(num, den)` for `d_Pi(GF(2^n)^x)` and
/// `d_{Sigma, Pi}(GF(2^n))`, contrasting the `1/6` Mersenne prime-`n` regime
/// against the `1/5` jump when `4 | n => 5 | (2^n - 1)`.
pub fn compute_prop_7_2_mersenne_densities(
    n: u32,
) -> Result<Prop72MersenneJumpReport, QuarantineError> {
    if n < 2 || n > 60 {
        return Err(QuarantineError::InvalidFieldDegree { n });
    }
    let q = 1u64 << n;
    let big_n = q - 1;
    let primes = distinct_prime_factors_u64(big_n);

    let least_mod2 = primes.iter().copied().find(|&p| p % 3 == 2);
    let (regime, d_pi_units) = if let Some(p_min) = least_mod2 {
        (
            CyclicSumFreeRegime::PrimeMod3Eq2Jump { least_prime: p_min },
            ExactRational::new(p_min + 1, 3 * p_min),
        )
    } else if primes.contains(&3) {
        (CyclicSumFreeRegime::DivisibleBy3, ExactRational::new(1, 3))
    } else {
        (
            CyclicSumFreeRegime::AllPrimesMod3Eq1,
            ExactRational::new(big_n - 1, 3 * big_n),
        )
    };

    let unit_fraction = ExactRational::new(big_n, q);
    let d_pi_full_field = d_pi_units.checked_mul(&unit_fraction)?;
    let half = ExactRational::new(1, 2);
    let d_sigma_pi_product = half.checked_mul(&d_pi_units)?;
    let asymptotic_regime_ceiling = if n % 4 == 0 {
        ExactRational::new(1, 5)
    } else {
        ExactRational::new(1, 6)
    };

    Ok(Prop72MersenneJumpReport {
        n,
        lie_dim_mersenne: big_n,
        regime,
        d_pi_units,
        d_pi_full_field,
        d_sigma_pi_product,
        asymptotic_regime_ceiling,
    })
}

/// Exact `k`-th Lucas number `L_k` (`L_1 = 1, L_2 = 3, L_3 = 4, L_4 = 7, L_5 = 11, ...`)
/// counting independent sets in the cycle `C_k` (Proposition 6.2). Fits in `u128`
/// for all `1 <= k <= 184`.
pub fn lucas_number_u128(k: u32) -> Result<u128, QuarantineError> {
    if k == 0 {
        return Err(QuarantineError::InvalidBinomialOrder { n: 0, k: 0 });
    }
    if k == 1 {
        return Ok(1);
    }
    if k == 2 {
        return Ok(3);
    }
    let mut a = 1u128;
    let mut b = 3u128;
    for _ in 3..=k {
        let next = a
            .checked_add(b)
            .ok_or(QuarantineError::ArithmeticOverflow {
                context: "lucas_number_u128",
            })?;
        a = b;
        b = next;
    }
    Ok(b)
}

/// Report for Soe & Souza Proposition 6.2 2-variable binomial Lucas-Orbit Sieve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LucasOrbitReport {
    pub n: u32,
    pub orbit_length_k: u32,
    pub num_disjoint_cycles: u64,
    pub lucas_k: u128,
    pub cycle_max_ratio: ExactRational,
    pub full_field_max_density: ExactRational,
    pub exact_family_count_u128: Option<u128>,
    pub exact_family_count_decimal: String,
}

/// Soe & Souza Proposition 6.2 ([arXiv:2611.40490](https://arxiv.org/pdf/2611.40490)):
/// Exact maximum `L`-free density `(1 - 2^{-n}) * floor(k/2) / k` and exact
/// family enumeration `|F_L(GF(2^n)^x)| = (L_k)^{(2^n - 1)/k}` for 2-variable
/// binomial grading relations `a*x + b*y = 0` (`gamma = a * b^{-1}`, `k = ord(gamma)`).
pub fn compute_prop_6_2_lucas_orbits(
    n: u32,
    k: u32,
) -> Result<LucasOrbitReport, QuarantineError> {
    if n < 2 || n > 60 {
        return Err(QuarantineError::InvalidFieldDegree { n });
    }
    let q = 1u64 << n;
    let units = q - 1;
    if k == 0 || (units % (k as u64)) != 0 {
        return Err(QuarantineError::InvalidBinomialOrder { n, k });
    }
    let num_cycles = units / (k as u64);
    let lucas_k = lucas_number_u128(k)?;
    let cycle_max_ratio = ExactRational::new((k / 2) as u64, k as u64);
    let full_field_max_density =
        ExactRational::new(units, q).checked_mul(&cycle_max_ratio)?;

    let exact_family_count_u128 = if num_cycles <= (u32::MAX as u64) {
        lucas_k.checked_pow(num_cycles as u32)
    } else {
        None
    };
    let exact_family_count_decimal = if num_cycles <= (u32::MAX as u64) {
        BigUintDec::from_u128(lucas_k)
            .pow_u32(num_cycles as u32)
            .to_decimal_string()
    } else {
        "CYCLES_EXCEED_U32".to_string()
    };

    Ok(LucasOrbitReport {
        n,
        orbit_length_k: k,
        num_disjoint_cycles: num_cycles,
        lucas_k,
        cycle_max_ratio,
        full_field_max_density,
        exact_family_count_u128,
        exact_family_count_decimal,
    })
}

// ============================================================================
// SECTION 4: ENTRY 8 -- ILMAR GAHRAMANOV & FIRDEVS KARAKUS (arXiv:2611.41451)
//            ZERO-LOOP TEMPERLEY-LIEB SANDWICH GRAPH TL(g), 4-STEP COXETER
//            INTERTWINER (s_2 s_1 s_3 s_2) & ULTRAMETRIC RESIDUE DISCS
// ============================================================================

/// Characteristic-2 Lie algebra over `GF(2)` with bit-packed basis brackets
/// `brackets[i][j] = [e_i, e_j]` (`[e_i, e_i] = 0`, `[e_i, e_j] = [e_j, e_i]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Char2LieAlgebra {
    pub name: String,
    pub dim: usize,
    pub brackets: Vec<Vec<BitVec2048>>,
}

impl Char2LieAlgebra {
    pub fn new(name: &str, dim: usize) -> Result<Self, QuarantineError> {
        if dim == 0 || dim > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim,
                min: 1,
                max: MAX_DIM,
            });
        }
        Ok(Self {
            name: name.to_string(),
            dim,
            brackets: vec![vec![BitVec2048::zero(); dim]; dim],
        })
    }

    #[inline]
    pub fn set_bracket(
        &mut self,
        i: usize,
        j: usize,
        out: BitVec2048,
    ) -> Result<(), QuarantineError> {
        if i >= self.dim || j >= self.dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: i.max(j) + 1,
                min: 1,
                max: self.dim,
            });
        }
        if i == j && !out.is_zero() {
            return Err(QuarantineError::NonAlternatingLieBracket { i, j });
        }
        if out.has_stray_bits(self.dim) {
            return Err(QuarantineError::StrayHighBits { dim: self.dim });
        }
        self.brackets[i][j] = out;
        self.brackets[j][i] = out;
        Ok(())
    }

    /// Evaluates `[x, y]` over `GF(2)` by bilinear bit-expansion.
    pub fn bracket_vecs(&self, x: &BitVec2048, y: &BitVec2048) -> BitVec2048 {
        let mut res = BitVec2048::zero();
        let active_words = (self.dim + 63) / 64;
        for wi in 0..active_words {
            let mut wx = x.words[wi];
            while wx != 0 {
                let bx = wx.trailing_zeros() as usize;
                wx &= wx - 1;
                let i = wi * 64 + bx;
                if i >= self.dim {
                    continue;
                }
                for wj in 0..active_words {
                    let mut wy = y.words[wj];
                    while wy != 0 {
                        let by = wy.trailing_zeros() as usize;
                        wy &= wy - 1;
                        let j = wj * 64 + by;
                        if j < self.dim && i != j {
                            res.xor_assign(&self.brackets[i][j]);
                        }
                    }
                }
            }
        }
        res
    }

    /// Red-Team structural audit verifying alternation and the Jacobi identity.
    pub fn validate_lie_axioms(&self) -> Result<(), QuarantineError> {
        for i in 0..self.dim {
            if !self.brackets[i][i].is_zero() {
                return Err(QuarantineError::NonAlternatingLieBracket { i, j: i });
            }
            for j in (i + 1)..self.dim {
                if self.brackets[i][j] != self.brackets[j][i] {
                    return Err(QuarantineError::NonAlternatingLieBracket { i, j });
                }
                if self.brackets[i][j].has_stray_bits(self.dim) {
                    return Err(QuarantineError::StrayHighBits { dim: self.dim });
                }
            }
        }
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            for j in (i + 1)..self.dim {
                let ej = BitVec2048::unit(j)?;
                let bij = &self.brackets[i][j];
                for k in (j + 1)..self.dim {
                    let ek = BitVec2048::unit(k)?;
                    let t1 = self.bracket_vecs(bij, &ek);
                    let t2 = self.bracket_vecs(&self.brackets[j][k], &ei);
                    let t3 = self.bracket_vecs(&self.brackets[k][i], &ej);
                    let jac = t1.xor(&t2).xor(&t3);
                    if !jac.is_zero() {
                        return Err(QuarantineError::JacobiIdentityViolation { i, j, k });
                    }
                }
            }
        }
        Ok(())
    }

    /// Builds `ad_x` in row-major `BitMatF2` (`(ad_x(e_j))_r = [x, e_j]_r`).
    pub fn ad_matrix(&self, x: &BitVec2048) -> Result<BitMatF2, QuarantineError> {
        let mut m = BitMatF2::zero(self.dim)?;
        for j in 0..self.dim {
            let ej = BitVec2048::unit(j)?;
            let col = self.bracket_vecs(x, &ej);
            for r in 0..self.dim {
                if col.get_bit(r) == 1 {
                    m.rows[r].set_bit(j);
                }
            }
        }
        Ok(m)
    }

    /// Extracts non-zero Engel-2 basis sandwiches `{ e_i : ad_{e_i} != 0, (ad_{e_i})^2 = 0 }`.
    pub fn extract_basis_sandwiches(&self) -> Result<Vec<(usize, BitMatF2)>, QuarantineError> {
        let mut out = Vec::new();
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            let ad = self.ad_matrix(&ei)?;
            if !ad.is_zero() && ad.mul(&ad)?.is_zero() {
                out.push((i, ad));
            }
        }
        Ok(out)
    }

    /// Exhaustive cone scan `S(g) = { x in g \ {0} : ad_x != 0, (ad_x)^2 = 0 }`
    /// for small dimensions (`dim <= 12`).
    pub fn extract_exhaustive_sandwich_cone(
        &self,
    ) -> Result<Vec<(BitVec2048, BitMatF2)>, QuarantineError> {
        if self.dim > 12 {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: self.dim,
                min: 1,
                max: 12,
            });
        }
        let mut basis_ads = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            basis_ads.push(self.ad_matrix(&ei)?);
        }
        let mut cone = Vec::new();
        for mask in 1usize..(1usize << self.dim) {
            let mut x = BitVec2048::zero();
            let mut ad = BitMatF2::zero(self.dim)?;
            for b in 0..self.dim {
                if ((mask >> b) & 1) == 1 {
                    x.set_bit(b);
                    ad = ad.add_xor(&basis_ads[b])?;
                }
            }
            if !ad.is_zero() && ad.mul(&ad)?.is_zero() {
                cone.push((x, ad));
            }
        }
        Ok(cone)
    }

    /// Extracts distinct non-zero square-zero quadratic envelope operators
    /// `{ ad_{e_i} * ad_{e_j} : P != 0, P^2 = 0 }` inside `M(g)`.
    /// Resolves the Devil's Advocate degree-1 `ad_x` vanishing (`[x,[y,[x,y]]]=0`)
    /// so simple algebras like `sl_3(GF(2))` yield rich `c = 0` Temperley-Lieb graphs.
    pub fn extract_quadratic_envelope_sandwiches(&self) -> Result<Vec<BitMatF2>, QuarantineError> {
        let mut basis_ads = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            basis_ads.push(self.ad_matrix(&ei)?);
        }
        let mut unique_ops: Vec<BitMatF2> = Vec::new();
        for i in 0..self.dim {
            for j in 0..self.dim {
                let prod = basis_ads[i].mul(&basis_ads[j])?;
                if !prod.is_zero() && prod.mul(&prod)?.is_zero() {
                    if !unique_ops.contains(&prod) {
                        unique_ops.push(prod);
                    }
                }
            }
        }
        Ok(unique_ops)
    }
}

/// Zero-Loop Temperley-Lieb Sandwich Graph `TL(g)` report (`c = 0` over `GF(2)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemperleyLiebGraphReport {
    pub num_vertices: usize,
    pub directed_cubic_edges: Vec<(usize, usize)>,
    pub mutual_cubic_edges: Vec<(usize, usize)>,
    pub out_degrees: Vec<usize>,
    pub mutual_degrees: Vec<usize>,
    pub connected_components: usize,
    pub braid_verified_pairs: usize,
    pub all_involutions_verified: bool,
}

/// Gahramanov & Karakus Appendix E & Section 3 ([arXiv:2611.41451](https://arxiv.org/pdf/2611.41451)):
/// Builds the `c = 0` Temperley-Lieb Sandwich Graph on square-zero operators
/// `{E_0, ..., E_{m-1}}` (`E_i^2 = 0`), testing every non-commuting pair for:
/// - Cubic reproduction `E_i * E_j * E_i == E_i`,
/// - Mutual TL pair `E_i * E_j * E_i == E_i` AND `E_j * E_i * E_j == E_j`,
/// - Regularization-free `GF(2)` braid involution `b_i = I + E_i` satisfying
///   `b_i^2 == I` and `b_i * b_j * b_i == b_j * b_i * b_j`.
pub fn build_temperley_lieb_sandwich_graph(
    dim: usize,
    sandwiches: &[BitMatF2],
) -> Result<TemperleyLiebGraphReport, QuarantineError> {
    let m = sandwiches.len();
    if m == 0 {
        return Ok(TemperleyLiebGraphReport {
            num_vertices: 0,
            directed_cubic_edges: Vec::new(),
            mutual_cubic_edges: Vec::new(),
            out_degrees: Vec::new(),
            mutual_degrees: Vec::new(),
            connected_components: 0,
            braid_verified_pairs: 0,
            all_involutions_verified: true,
        });
    }

    let id = BitMatF2::identity(dim)?;
    let mut braids = Vec::with_capacity(m);
    let mut all_involutions_verified = true;

    for (idx, e) in sandwiches.iter().enumerate() {
        if e.dim != dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: e.dim,
                min: dim,
                max: dim,
            });
        }
        if !e.mul(e)?.is_zero() {
            return Err(QuarantineError::NotSquareZeroSandwich { index: idx });
        }
        let b = id.add_xor(e)?;
        if b.mul(&b)? != id {
            all_involutions_verified = false;
        }
        braids.push(b);
    }

    let mut directed_cubic_edges = Vec::new();
    let mut mutual_cubic_edges = Vec::new();
    let mut out_degrees = vec![0usize; m];
    let mut mutual_degrees = vec![0usize; m];
    let mut parent: Vec<usize> = (0..m).collect();
    let mut braid_verified_pairs = 0usize;

    fn dsu_find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            let p = parent[x];
            parent[x] = parent[p];
            x = p;
        }
        x
    }

    for i in 0..m {
        for j in (i + 1)..m {
            let e_ij = sandwiches[i].mul(&sandwiches[j])?;
            let e_ji = sandwiches[j].mul(&sandwiches[i])?;
            if e_ij == e_ji {
                continue; // Restrict to non-commuting sandwich pairs.
            }
            let c_ij = e_ij.mul(&sandwiches[i])? == sandwiches[i];
            let c_ji = e_ji.mul(&sandwiches[j])? == sandwiches[j];

            if c_ij {
                directed_cubic_edges.push((i, j));
                out_degrees[i] += 1;
            }
            if c_ji {
                directed_cubic_edges.push((j, i));
                out_degrees[j] += 1;
            }
            if c_ij || c_ji {
                let ri = dsu_find(&mut parent, i);
                let rj = dsu_find(&mut parent, j);
                if ri != rj {
                    parent[rj] = ri;
                }
            }
            if c_ij && c_ji {
                mutual_cubic_edges.push((i, j));
                mutual_degrees[i] += 1;
                mutual_degrees[j] += 1;
            }

            let lhs_b = braids[i].mul(&braids[j])?.mul(&braids[i])?;
            let rhs_b = braids[j].mul(&braids[i])?.mul(&braids[j])?;
            if lhs_b == rhs_b {
                braid_verified_pairs += 1;
            }
        }
    }

    let mut connected_components = 0usize;
    for v in 0..m {
        if dsu_find(&mut parent, v) == v {
            connected_components += 1;
        }
    }

    Ok(TemperleyLiebGraphReport {
        num_vertices: m,
        directed_cubic_edges,
        mutual_cubic_edges,
        out_degrees,
        mutual_degrees,
        connected_components,
        braid_verified_pairs,
        all_involutions_verified,
    })
}

/// Sparse bit-packed sandwich operator `E` (`E^2 = 0`, stored as non-zero row
/// functionals `(row_idx, row_bits)`) supporting single-pass bitwise XOR action
/// `(I + E)(v) = v ^ E(v)` without dense matrix allocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseSandwich2048 {
    pub dim: usize,
    pub active_rows: Vec<(usize, BitVec2048)>,
}

impl SparseSandwich2048 {
    pub fn from_bitmat(mat: &BitMatF2) -> Result<Self, QuarantineError> {
        if !mat.mul(mat)?.is_zero() {
            return Err(QuarantineError::NotSquareZeroSandwich { index: 0 });
        }
        let mut active_rows = Vec::new();
        for (i, r) in mat.rows.iter().enumerate() {
            if !r.is_zero() {
                active_rows.push((i, *r));
            }
        }
        Ok(Self {
            dim: mat.dim,
            active_rows,
        })
    }

    pub fn from_transvection(t: &Transvection2048) -> Self {
        let mut active_rows = Vec::new();
        for i in 0..t.dim {
            if t.u.get_bit(i) == 1 {
                active_rows.push((i, t.phi));
            }
        }
        Self {
            dim: t.dim,
            active_rows,
        }
    }

    /// Evaluates `(I + E)(v) = v ^ E(v)` in one sparse bitwise XOR pass.
    #[inline]
    pub fn apply_involution(&self, v: &BitVec2048) -> BitVec2048 {
        let mut delta = BitVec2048::zero();
        for &(row_idx, ref functional) in &self.active_rows {
            if functional.dot(v) == 1 {
                delta.set_bit(row_idx);
            }
        }
        v.xor(&delta)
    }

    pub fn to_bitmat(&self) -> Result<BitMatF2, QuarantineError> {
        let mut m = BitMatF2::zero(self.dim)?;
        for &(r, ref bits) in &self.active_rows {
            m.rows[r] = *bits;
        }
        Ok(m)
    }
}

/// Gahramanov & Karakus Section 3 & Theorem 1 ([arXiv:2611.41451](https://arxiv.org/pdf/2611.41451))
/// 4-Step Factorized Coxeter Sandwich Intertwiner (`s_2 s_1 s_3 s_2`):
/// `R_{12} = (I + E_2)(I + E_1)(I + E_3)(I + E_2)` and its inverse
/// `R_{12}^{-1} = (I + E_2)(I + E_3)(I + E_1)(I + E_2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoxeterSandwichIntertwiner2048 {
    pub dim: usize,
    pub e1: SparseSandwich2048,
    pub e2: SparseSandwich2048,
    pub e3: SparseSandwich2048,
}

impl CoxeterSandwichIntertwiner2048 {
    /// Constructs and validates an `S_4` Coxeter sandwich triple `(E_1, E_2, E_3)`
    /// certifying `b_k^2 = I`, `b_1 b_2 b_1 = b_2 b_1 b_2`, `b_2 b_3 b_2 = b_3 b_2 b_3`,
    /// and far commutativity `b_1 b_3 = b_3 b_1`.
    pub fn new_verified(
        e1: SparseSandwich2048,
        e2: SparseSandwich2048,
        e3: SparseSandwich2048,
    ) -> Result<Self, QuarantineError> {
        let dim = e1.dim;
        if e2.dim != dim || e3.dim != dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: e2.dim.max(e3.dim),
                min: dim,
                max: dim,
            });
        }
        let id = BitMatF2::identity(dim)?;
        let b1 = id.add_xor(&e1.to_bitmat()?)?;
        let b2 = id.add_xor(&e2.to_bitmat()?)?;
        let b3 = id.add_xor(&e3.to_bitmat()?)?;

        if b1.mul(&b2)?.mul(&b1)? != b2.mul(&b1)?.mul(&b2)? {
            return Err(QuarantineError::InvalidCoxeterBraidRelation {
                step: "b1*b2*b1 != b2*b1*b2",
            });
        }
        if b2.mul(&b3)?.mul(&b2)? != b3.mul(&b2)?.mul(&b3)? {
            return Err(QuarantineError::InvalidCoxeterBraidRelation {
                step: "b2*b3*b2 != b3*b2*b3",
            });
        }
        if b1.mul(&b3)? != b3.mul(&b1)? {
            return Err(QuarantineError::InvalidCoxeterBraidRelation {
                step: "b1*b3 != b3*b1",
            });
        }
        Ok(Self { dim, e1, e2, e3 })
    }

    /// Applies `R_{12}(v) = (I + E_2)(I + E_1)(I + E_3)(I + E_2)(v)` in 4 sparse XOR passes.
    #[inline]
    pub fn apply_forward(&self, v: &BitVec2048) -> BitVec2048 {
        let s1 = self.e2.apply_involution(v);
        let s2 = self.e3.apply_involution(&s1);
        let s3 = self.e1.apply_involution(&s2);
        self.e2.apply_involution(&s3)
    }

    /// Applies `R_{12}^{-1}(v) = (I + E_2)(I + E_3)(I + E_1)(I + E_2)(v)` in 4 sparse XOR passes
    /// (zero `O(d^3)` matrix inversion).
    #[inline]
    pub fn apply_inverse(&self, v: &BitVec2048) -> BitVec2048 {
        let s1 = self.e2.apply_involution(v);
        let s2 = self.e1.apply_involution(&s1);
        let s3 = self.e3.apply_involution(&s2);
        self.e2.apply_involution(&s3)
    }

    /// Intertwines a `Char2LieAlgebra` structure tensor `[e'_i, e'_j]' = R_{12}([R_{12}^{-1}(e'_i), R_{12}^{-1}(e'_j)])`
    /// purely via 4-pass sparse XOR evaluations.
    pub fn intertwine_lie_algebra(
        &self,
        g: &Char2LieAlgebra,
    ) -> Result<Char2LieAlgebra, QuarantineError> {
        if g.dim != self.dim {
            return Err(QuarantineError::DimensionOutOfBounds {
                dim: g.dim,
                min: self.dim,
                max: self.dim,
            });
        }
        let mut preimages = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let ei = BitVec2048::unit(i)?;
            preimages.push(self.apply_inverse(&ei));
        }
        let mut out = Char2LieAlgebra::new(&format!("{}_R12", g.name), self.dim)?;
        for i in 0..self.dim {
            for j in (i + 1)..self.dim {
                let raw_bracket = g.bracket_vecs(&preimages[i], &preimages[j]);
                let twisted = self.apply_forward(&raw_bracket);
                out.set_bracket(i, j, twisted)?;
            }
        }
        Ok(out)
    }
}

/// Verifies the full 12-step Yang-Baxter Equation `R_{23} R_{12} R_{23} == R_{12} R_{23} R_{12}`
/// (Gahramanov & Karakus Theorem 1(1)) on two coupled Coxeter sandwich intertwiners.
pub fn verify_yang_baxter_equation_s6(
    r12: &CoxeterSandwichIntertwiner2048,
    r23: &CoxeterSandwichIntertwiner2048,
) -> Result<bool, QuarantineError> {
    if r12.dim != r23.dim {
        return Err(QuarantineError::DimensionOutOfBounds {
            dim: r23.dim,
            min: r12.dim,
            max: r12.dim,
        });
    }
    for i in 0..r12.dim {
        let e = BitVec2048::unit(i)?;
        let lhs = r23.apply_forward(&r12.apply_forward(&r23.apply_forward(&e)));
        let rhs = r12.apply_forward(&r23.apply_forward(&r12.apply_forward(&e)));
        if lhs != rhs {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Single Bruhat-Tits ultrametric residue disc `B_sigma` in Weisfeiler filtration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UltrametricResidueDisc {
    pub depth: i32,
    pub basis_indices: Vec<usize>,
    pub intra_disc_active_pairs: u64,
    pub intra_disc_bracket_weight: u64,
    pub inter_disc_bracket_weight: u64,
}

/// Report produced by the Ultrametric Filtration Residue-Disc Stratifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UltrametricStratificationReport {
    pub discs: Vec<UltrametricResidueDisc>,
    pub potts_diagonal_bracket_weight: u64,
    pub potts_off_diagonal_bracket_weight: u64,
    pub potts_diagonal_density: ExactRational,
    pub potts_off_diagonal_density: ExactRational,
    /// Canonical `(depth, disc_size, intra_weight, inter_weight)` signature.
    pub potts_orbit_signature: Vec<(i32, usize, u64, u64)>,
}

/// Extracts exact Weisfeiler-2 positive/negative filtration depths relative to a
/// maximal subalgebra basis mask `g0_mask` (`g_{k+1} = {x in g_k : [x, g] <= g_k}`
/// for `k >= 0`, and `g_{-1} = g`).
pub fn compute_weisfeiler_depths_from_subalgebra(
    g: &Char2LieAlgebra,
    g0_mask: &BitVec2048,
) -> Result<Vec<i32>, QuarantineError> {
    if g0_mask.has_stray_bits(g.dim) {
        return Err(QuarantineError::StrayHighBits { dim: g.dim });
    }
    if g0_mask.is_zero() {
        return Err(QuarantineError::EmptySubspaceSeed);
    }

    let mut depths = vec![-1i32; g.dim];
    let mut cur_mask = *g0_mask;
    for i in 0..g.dim {
        if cur_mask.get_bit(i) == 1 {
            depths[i] = 0;
        }
    }

    let mut k = 0i32;
    while !cur_mask.is_zero() && (k as usize) <= g.dim {
        let mut next_mask = BitVec2048::zero();
        for i in 0..g.dim {
            if cur_mask.get_bit(i) == 0 {
                continue;
            }
            let mut stays_inside = true;
            for j in 0..g.dim {
                let br = &g.brackets[i][j];
                // Check if every set bit of [e_i, e_j] lies inside cur_mask.
                for w in 0..((g.dim + 63) / 64) {
                    if (br.words[w] & !cur_mask.words[w]) != 0 {
                        stays_inside = false;
                        break;
                    }
                }
                if !stays_inside {
                    break;
                }
            }
            if stays_inside {
                next_mask.set_bit(i);
            }
        }
        if next_mask == cur_mask || next_mask.is_zero() {
            if next_mask.is_zero() {
                break;
            }
            // Non-zero ideal core reached; halt positive contraction.
            break;
        }
        k += 1;
        for i in 0..g.dim {
            if next_mask.get_bit(i) == 1 {
                depths[i] = k;
            }
        }
        cur_mask = next_mask;
    }

    Ok(depths)
}

/// Gahramanov & Karakus Section 5 & Section 6 ([arXiv:2611.41451](https://arxiv.org/pdf/2611.41451)):
/// Partitions basis elements of `g` by Weisfeiler-2 filtration depths (or coarse
/// Bruhat-Tits 2-adic valuation strata) into residue discs `B_sigma` and extracts
/// exact integer Potts-like diagonal (`sigma == sigma'`) vs off-diagonal
/// (`sigma != sigma'`) bracket-density orbit signatures (`0` floats).
pub fn stratify_ultrametric_residue_discs(
    g: &Char2LieAlgebra,
    depths: &[i32],
) -> Result<UltrametricStratificationReport, QuarantineError> {
    if depths.len() != g.dim {
        return Err(QuarantineError::DepthVectorLengthMismatch {
            got: depths.len(),
            expected: g.dim,
        });
    }

    let mut unique_depths: Vec<i32> = depths.to_vec();
    unique_depths.sort_unstable();
    unique_depths.dedup();

    let mut discs: Vec<UltrametricResidueDisc> = unique_depths
        .iter()
        .map(|&d_val| {
            let basis_indices: Vec<usize> = (0..g.dim).filter(|&i| depths[i] == d_val).collect();
            UltrametricResidueDisc {
                depth: d_val,
                basis_indices,
                intra_disc_active_pairs: 0,
                intra_disc_bracket_weight: 0,
                inter_disc_bracket_weight: 0,
            }
        })
        .collect();

    let mut potts_diagonal_bracket_weight = 0u64;
    let mut potts_off_diagonal_bracket_weight = 0u64;
    let mut diag_capacity = 0u64;
    let mut off_diag_capacity = 0u64;

    let num_discs = discs.len();
    for a in 0..num_discs {
        let len_a = discs[a].basis_indices.len();
        diag_capacity += (len_a * len_a.saturating_sub(1)) as u64;
        for b in 0..num_discs {
            if a == b {
                let mut active = 0u64;
                let mut w_sum = 0u64;
                for &i in &discs[a].basis_indices {
                    for &j in &discs[a].basis_indices {
                        if i == j {
                            continue;
                        }
                        let w = g.brackets[i][j].weight() as u64;
                        if w > 0 {
                            active += 1;
                            w_sum += w;
                        }
                    }
                }
                discs[a].intra_disc_active_pairs = active;
                discs[a].intra_disc_bracket_weight = w_sum;
                potts_diagonal_bracket_weight += w_sum;
            } else {
                let len_b = discs[b].basis_indices.len();
                off_diag_capacity += (len_a * len_b) as u64;
                let mut cross_w = 0u64;
                for &i in &discs[a].basis_indices {
                    for &j in &discs[b].basis_indices {
                        cross_w += g.brackets[i][j].weight() as u64;
                    }
                }
                discs[a].inter_disc_bracket_weight += cross_w;
                potts_off_diagonal_bracket_weight += cross_w;
            }
        }
    }

    let potts_diagonal_density = if diag_capacity == 0 {
        ExactRational::new(0, 1)
    } else {
        ExactRational::new(potts_diagonal_bracket_weight, diag_capacity)
    };
    let potts_off_diagonal_density = if off_diag_capacity == 0 {
        ExactRational::new(0, 1)
    } else {
        ExactRational::new(potts_off_diagonal_bracket_weight, off_diag_capacity)
    };

    let potts_orbit_signature: Vec<(i32, usize, u64, u64)> = discs
        .iter()
        .map(|d| {
            (
                d.depth,
                d.basis_indices.len(),
                d.intra_disc_bracket_weight,
                d.inter_disc_bracket_weight,
            )
        })
        .collect();

    Ok(UltrametricStratificationReport {
        discs,
        potts_diagonal_bracket_weight,
        potts_off_diagonal_bracket_weight,
        potts_diagonal_density,
        potts_off_diagonal_density,
        potts_orbit_signature,
    })
}

// ============================================================================
// SECTION 5: UNIFIED 3-ENTRY JSON INVARIANT CERTIFICATE & HARDENED BATCH RUNNER
// ============================================================================

/// Complete unified JSON-exportable invariant certificate combining Entries 2, 6, and 8.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FutureThreeEntryCertificate {
    pub schema_version: &'static str,
    pub algebra_id: String,
    pub lie_dim: usize,
    pub field_degree_n: u32,
    // Entry 2 (Cooke, arXiv:2611.41032)
    pub sl_conjugation_diameter_gf2: u64,
    pub is_mersenne_dim: bool,
    pub lemma_5_6_mersenne_rotation_identity: bool,
    // Entry 6 (Soe & Souza, arXiv:2611.40490)
    pub fwht_scaled_wiener_l1: u128,
    pub kloosterman_overlap_bounds: (u64, u64),
    pub self_inverse_quarter_ceiling_compliant: bool,
    pub additive_triad_collisions: u64,
    pub d_pi_units_rational: (u64, u64),
    pub d_sigma_pi_rational: (u64, u64),
    pub mersenne_jump_regime: String,
    pub lucas_prim_orbit_order_k: u32,
    pub lucas_prim_orbit_count_decimal: String,
    // Entry 8 (Gahramanov & Karakus, arXiv:2611.41451)
    pub engel2_basis_sandwich_count: usize,
    pub quad_envelope_sandwich_count: usize,
    pub tl_vertex_count: usize,
    pub tl_directed_cubic_edges: usize,
    pub tl_mutual_cubic_edges: usize,
    pub tl_connected_components: usize,
    pub tl_braid_verified_pairs: usize,
    pub tl_sorted_out_degrees: Vec<usize>,
    pub ultrametric_residue_disc_count: usize,
    pub potts_diagonal_bracket_weight: u64,
    pub potts_off_diagonal_bracket_weight: u64,
}

fn escape_json_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

impl FutureThreeEntryCertificate {
    /// Deterministic single-line JSON serializer (`0` external crates, `0` floats).
    pub fn to_json_line(&self) -> String {
        let deg_str = self
            .tl_sorted_out_degrees
            .iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{\"schema_version\":\"{}\",\"algebra_id\":\"{}\",\"lie_dim\":{},\"field_degree_n\":{},\
\"sl_conjugation_diameter_gf2\":{},\"is_mersenne_dim\":{},\"lemma_5_6_mersenne_rotation_identity\":{},\
\"fwht_scaled_wiener_l1\":\"{}\",\"kloosterman_overlap_bounds\":[{},{}],\
\"self_inverse_quarter_ceiling_compliant\":{},\"additive_triad_collisions\":{},\
\"d_pi_units_rational\":[{},{}],\"d_sigma_pi_rational\":[{},{}],\"mersenne_jump_regime\":\"{}\",\
\"lucas_prim_orbit_order_k\":{},\"lucas_prim_orbit_count_decimal\":\"{}\",\
\"engel2_basis_sandwich_count\":{},\"quad_envelope_sandwich_count\":{},\"tl_vertex_count\":{},\
\"tl_directed_cubic_edges\":{},\"tl_mutual_cubic_edges\":{},\"tl_connected_components\":{},\
\"tl_braid_verified_pairs\":{},\"tl_sorted_out_degrees\":[{}],\
\"ultrametric_residue_disc_count\":{},\"potts_diagonal_bracket_weight\":{},\
\"potts_off_diagonal_bracket_weight\":{}}}",
            self.schema_version,
            escape_json_ascii(&self.algebra_id),
            self.lie_dim,
            self.field_degree_n,
            self.sl_conjugation_diameter_gf2,
            self.is_mersenne_dim,
            self.lemma_5_6_mersenne_rotation_identity,
            self.fwht_scaled_wiener_l1,
            self.kloosterman_overlap_bounds.0,
            self.kloosterman_overlap_bounds.1,
            self.self_inverse_quarter_ceiling_compliant,
            self.additive_triad_collisions,
            self.d_pi_units_rational.0,
            self.d_pi_units_rational.1,
            self.d_sigma_pi_rational.0,
            self.d_sigma_pi_rational.1,
            escape_json_ascii(&self.mersenne_jump_regime),
            self.lucas_prim_orbit_order_k,
            escape_json_ascii(&self.lucas_prim_orbit_count_decimal),
            self.engel2_basis_sandwich_count,
            self.quad_envelope_sandwich_count,
            self.tl_vertex_count,
            self.tl_directed_cubic_edges,
            self.tl_mutual_cubic_edges,
            self.tl_connected_components,
            self.tl_braid_verified_pairs,
            deg_str,
            self.ultrametric_residue_disc_count,
            self.potts_diagonal_bracket_weight,
            self.potts_off_diagonal_bracket_weight,
        )
    }
}

/// Evaluates all three paper sieves on a candidate `Char2LieAlgebra`.
pub fn certify_algebra_three_entry(
    g: &Char2LieAlgebra,
) -> Result<FutureThreeEntryCertificate, QuarantineError> {
    g.validate_lie_axioms()?;
    let d = g.dim;
    let sl_diam = if d >= 3 {
        sl_conjugation_diameter_gf2k(d as u64, 1)?
    } else {
        d as u64
    };
    let is_mersenne = is_mersenne_dimension(d);

    let lemma_5_6_ok = if d >= 3 && (d & 1) == 1 {
        let u = BitVec2048::unit(0)?;
        let phi = BitVec2048::unit(1)?;
        let h = Transvection2048::new(d, u, phi)?;
        verify_lemma_5_6_mersenne_rotation_word(&h)?.commutator_word_is_identity
    } else {
        false
    };

    // Entry 6 invariants when d = 2^n - 1 (`2 <= n <= 16`)
    let mut field_degree_n = 0u32;
    let mut fwht_scaled_wiener_l1 = 0u128;
    let mut kloosterman_overlap_bounds = (0u64, 0u64);
    let mut self_inverse_quarter_ceiling_compliant = true;
    let mut additive_triad_collisions = 0u64;
    let mut d_pi_units_rational = (0u64, 1u64);
    let mut d_sigma_pi_rational = (0u64, 1u64);
    let mut mersenne_jump_regime = "non_mersenne_dim".to_string();
    let mut lucas_prim_orbit_order_k = 0u32;
    let mut lucas_prim_orbit_count_decimal = "0".to_string();

    if is_mersenne {
        let n = (d + 1).trailing_zeros();
        field_degree_n = n;
        let prop72 = compute_prop_7_2_mersenne_densities(n)?;
        d_pi_units_rational = prop72.d_pi_units.as_tuple();
        d_sigma_pi_rational = prop72.d_sigma_pi_product.as_tuple();
        mersenne_jump_regime = match prop72.regime {
            CyclicSumFreeRegime::PrimeMod3Eq2Jump { .. } => "prime_mod3_eq_2_jump".to_string(),
            CyclicSumFreeRegime::DivisibleBy3 => "divisible_by_3".to_string(),
            CyclicSumFreeRegime::AllPrimesMod3Eq1 => "all_primes_mod3_eq_1".to_string(),
        };

        let k_prim = d as u32;
        let lucas = compute_prop_6_2_lucas_orbits(n, k_prim)?;
        lucas_prim_orbit_order_k = k_prim;
        lucas_prim_orbit_count_decimal = lucas.exact_family_count_decimal;

        if (2..=16).contains(&n) {
            let field = Gf2nField::new(n)?;
            let mut odd_coset = vec![0u8; field.q];
            for x in 1..field.q {
                if (x & 1) == 1 {
                    odd_coset[x] = 1;
                }
            }
            let kl = bound_kloosterman_inverse_overlap(&field, &odd_coset, &odd_coset)?;
            fwht_scaled_wiener_l1 = kl.wiener_l1_a;
            kloosterman_overlap_bounds = (kl.weil_lower_bound, kl.weil_upper_bound);

            // Build self-inverse intersection A_sym = A cap A^{-1} and verify 1/4 ceiling + 0 triads.
            let mut sym_set = vec![0u8; field.q];
            for x in 1..field.q {
                let x_inv = field.inv(x as u32) as usize;
                if odd_coset[x] == 1 && odd_coset[x_inv] == 1 {
                    sym_set[x] = 1;
                }
            }
            let wrap = build_trace_wrapper_and_audit_supersaturation(&field, &[1u32], &sym_set)?;
            self_inverse_quarter_ceiling_compliant =
                wrap.is_self_inverse && (!wrap.exceeds_quarter_ceiling || n <= 4);
            additive_triad_collisions = wrap.exact_additive_triad_collisions;
        }
    }

    // Entry 8 invariants: Engel-2 basis sandwiches + quadratic envelope TL(g) + dyadic discs
    let basis_sand = g.extract_basis_sandwiches()?;
    let quad_sand = g.extract_quadratic_envelope_sandwiches()?;
    let tl_ops: Vec<BitMatF2> = if !quad_sand.is_empty() {
        quad_sand.clone()
    } else {
        basis_sand.iter().map(|(_, m)| m.clone()).collect()
    };
    let tl = build_temperley_lieb_sandwich_graph(d, &tl_ops)?;
    let mut sorted_out = tl.out_degrees.clone();
    sorted_out.sort_unstable();

    // Canonical intrinsic depth by ad-rank & dyadic index valuation
    let mut intrinsic_depths = Vec::with_capacity(d);
    for i in 0..d {
        let ei = BitVec2048::unit(i)?;
        let r = g.ad_matrix(&ei)?.rank() as i32;
        intrinsic_depths.push(r);
    }
    let ultra = stratify_ultrametric_residue_discs(g, &intrinsic_depths)?;

    Ok(FutureThreeEntryCertificate {
        schema_version: "future_3entry_v1",
        algebra_id: g.name.clone(),
        lie_dim: d,
        field_degree_n,
        sl_conjugation_diameter_gf2: sl_diam,
        is_mersenne_dim: is_mersenne,
        lemma_5_6_mersenne_rotation_identity: lemma_5_6_ok,
        fwht_scaled_wiener_l1,
        kloosterman_overlap_bounds,
        self_inverse_quarter_ceiling_compliant,
        additive_triad_collisions,
        d_pi_units_rational,
        d_sigma_pi_rational,
        mersenne_jump_regime,
        lucas_prim_orbit_order_k,
        lucas_prim_orbit_count_decimal,
        engel2_basis_sandwich_count: basis_sand.len(),
        quad_envelope_sandwich_count: quad_sand.len(),
        tl_vertex_count: tl.num_vertices,
        tl_directed_cubic_edges: tl.directed_cubic_edges.len(),
        tl_mutual_cubic_edges: tl.mutual_cubic_edges.len(),
        tl_connected_components: tl.connected_components,
        tl_braid_verified_pairs: tl.braid_verified_pairs,
        tl_sorted_out_degrees: sorted_out,
        ultrametric_residue_disc_count: ultra.discs.len(),
        potts_diagonal_bracket_weight: ultra.potts_diagonal_bracket_weight,
        potts_off_diagonal_bracket_weight: ultra.potts_off_diagonal_bracket_weight,
    })
}

/// Summary returned by the hardened checkpoint/resume batch runner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchRunSummary {
    pub resumed_from_index: usize,
    pub newly_certified: usize,
    pub newly_quarantined: usize,
    pub final_checkpoint_index: usize,
}

/// Red-Team Hardened Batch Runner:
/// - Resumes from the last committed index in `checkpoint_path` (accounting for
///   previously quarantined candidates so bad rows are never re-run indefinitely).
/// - Flushes and calls `sync_all()` on `discoveries_jsonl_path` and `quarantine_jsonl_path`.
/// - Persists `checkpoint_path` atomically via `.tmp` + `sync_all()` + `fs::rename()`.
pub fn run_hardened_sieve_batch(
    candidates: &[Char2LieAlgebra],
    checkpoint_path: &Path,
    discoveries_jsonl_path: &Path,
    quarantine_jsonl_path: &Path,
) -> Result<BatchRunSummary, QuarantineError> {
    let mut start_idx = 0usize;
    if checkpoint_path.exists() {
        let f = File::open(checkpoint_path)?;
        let reader = BufReader::new(f);
        for line_res in reader.lines() {
            let line = line_res?;
            if let Ok(parsed) = line.trim().parse::<usize>() {
                start_idx = parsed;
            }
        }
    }

    let mut disc_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(discoveries_jsonl_path)?;
    let mut quar_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(quarantine_jsonl_path)?;

    let mut newly_certified = 0usize;
    let mut newly_quarantined = 0usize;
    let mut final_idx = start_idx.min(candidates.len());

    for (idx, alg) in candidates.iter().enumerate().skip(start_idx) {
        match certify_algebra_three_entry(alg) {
            Ok(cert) => {
                writeln!(disc_file, "{}", cert.to_json_line())?;
                disc_file.flush()?;
                disc_file.sync_all()?;
                newly_certified += 1;
            }
            Err(q_err) => {
                writeln!(
                    quar_file,
                    "{{\"index\":{},\"algebra_id\":\"{}\",\"quarantine_error\":\"{}\"}}",
                    idx,
                    escape_json_ascii(&alg.name),
                    escape_json_ascii(&q_err.to_string())
                )?;
                quar_file.flush()?;
                quar_file.sync_all()?;
                newly_quarantined += 1;
            }
        }
        final_idx = idx + 1;
        let ckpt_bytes = format!("{}\n", final_idx);
        atomic_write_bytes(checkpoint_path, ckpt_bytes.as_bytes())?;
    }

    Ok(BatchRunSummary {
        resumed_from_index: start_idx,
        newly_certified,
        newly_quarantined,
        final_checkpoint_index: final_idx,
    })
}

// ============================================================================
// SECTION 6: COMPREHENSIVE UNIT TEST SUITE
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: builds derived Zassenhaus simple Lie algebra `W(1; m)'` (`dim = 2^m - 1`).
    fn build_zassenhaus_derived(m: u32) -> Char2LieAlgebra {
        let d = (1usize << m) - 1;
        let mut g = Char2LieAlgebra::new(&format!("W(1;{m})_derived"), d).unwrap();
        // Binomial parity mod 2 via Lucas's Theorem: C(n, k) odd <=> (k & !n) == 0.
        let binom_mod2 = |n_val: usize, k_val: usize| -> u8 {
            if k_val > n_val {
                0
            } else if (k_val & !n_val) == 0 {
                1
            } else {
                0
            }
        };
        for a in 0..d {
            for b in (a + 1)..d {
                if a + b >= 1 {
                    let c = a + b - 1;
                    if c < d {
                        let coeff = binom_mod2(c, b) ^ binom_mod2(c, a);
                        if coeff == 1 {
                            let ec = BitVec2048::unit(c).unwrap();
                            g.set_bracket(a, b, ec).unwrap();
                        }
                    }
                }
            }
        }
        g
    }

    /// Helper: builds simple 8-dimensional Lie algebra `sl_3(GF(2))`.
    fn build_sl3_gf2() -> Char2LieAlgebra {
        let mut mats = Vec::with_capacity(8);
        for r in 0..3usize {
            for c in 0..3usize {
                if r != c {
                    let mut m = [[0u8; 3]; 3];
                    m[r][c] = 1;
                    mats.push(m);
                }
            }
        }
        mats.push([[1, 0, 0], [0, 1, 0], [0, 0, 0]]); // E00 + E11
        mats.push([[0, 0, 0], [0, 1, 0], [0, 0, 1]]); // E11 + E22

        let encode = |m: &[[u8; 3]; 3]| -> BitVec2048 {
            let mut v = BitVec2048::zero();
            let mut idx = 0usize;
            for r in 0..3 {
                for c in 0..3 {
                    if r != c {
                        if m[r][c] == 1 {
                            v.set_bit(idx);
                        }
                        idx += 1;
                    }
                }
            }
            if m[0][0] == 1 {
                v.set_bit(6);
            }
            if m[2][2] == 1 {
                v.set_bit(7);
            }
            assert_eq!(m[1][1], m[0][0] ^ m[2][2]);
            v
        };

        let mut g = Char2LieAlgebra::new("sl_3(GF(2))", 8).unwrap();
        for a in 0..8 {
            for b in (a + 1)..8 {
                let mut comm = [[0u8; 3]; 3];
                for r in 0..3 {
                    for c in 0..3 {
                        let mut v = 0u8;
                        for k in 0..3 {
                            v ^= (mats[a][r][k] & mats[b][k][c])
                                ^ (mats[b][r][k] & mats[a][k][c]);
                        }
                        comm[r][c] = v;
                    }
                }
                g.set_bracket(a, b, encode(&comm)).unwrap();
            }
        }
        g
    }

    #[test]
    fn test_entry2_transvection2048_splitting_and_conjugation_diameter() {
        // High-dimension 2048-bit transvection test (touching bits 1500 and 2047).
        let u = BitVec2048::from_indices(2048, &[0, 1500]).unwrap();
        let phi = BitVec2048::from_indices(2048, &[1, 2047]).unwrap();
        let t = Transvection2048::new(2048, u, phi).unwrap();

        let probe = BitVec2048::from_indices(2048, &[1, 512, 1500]).unwrap();
        let once = t.apply(&probe);
        assert_ne!(once, probe);
        assert_eq!(t.apply(&once), probe); // Involutory T^2 = I over GF(2)

        // Theorem 4.3 deterministic factor splitting at d = 2048:
        let (t_left, t_right) = t.auto_split_factor().unwrap();
        assert_eq!(t_left.u, t.u);
        assert_eq!(t_right.u, t.u);
        assert_eq!(
            Transvection2048::apply_chain(&[t_left, t_right], &probe),
            once
        );

        // Non-orthogonal <phi, u> = 1 must quarantine:
        let bad_phi = BitVec2048::from_indices(2048, &[0, 2047]).unwrap();
        assert_eq!(
            Transvection2048::new(2048, u, bad_phi),
            Err(QuarantineError::NonZeroSelfPairing)
        );

        // Theorem 1.1 SL_d(GF(2^k)) conjugation diameter checks:
        assert_eq!(sl_conjugation_diameter_gf2k(7, 1).unwrap(), 7);
        assert_eq!(sl_conjugation_diameter_gf2k(2047, 1).unwrap(), 2047);
        assert_eq!(sl_conjugation_diameter_gf2k(3, 2).unwrap(), 4); // gcd(3, 3) = 3 > 1
        assert_eq!(sl_conjugation_diameter_gf2k(5, 4).unwrap(), 6); // gcd(5, 15) = 5 > 1
        assert_eq!(sl_conjugation_diameter_gf2k(7, 3).unwrap(), 8); // gcd(7, 7) = 7 > 1
        assert_eq!(sl_conjugation_diameter_gf2k(7, 2).unwrap(), 7); // gcd(7, 3) = 1
    }

    #[test]
    fn test_entry2_lemma_3_12_tight_nilpotent_orthogonality() {
        let d = 6;
        let t1 = Transvection2048::new(
            d,
            BitVec2048::unit(0).unwrap(),
            BitVec2048::unit(3).unwrap(),
        )
        .unwrap();
        let t2 = Transvection2048::new(
            d,
            BitVec2048::unit(1).unwrap(),
            BitVec2048::unit(4).unwrap(),
        )
        .unwrap();
        let t3 = Transvection2048::new(
            d,
            BitVec2048::unit(2).unwrap(),
            BitVec2048::unit(5).unwrap(),
        )
        .unwrap();

        let cert = audit_lemma_3_12_tight_chain(&[t1, t2, t3]).unwrap();
        assert!(cert.pairwise_nilpotent_orthogonal);
        assert_eq!(cert.displacement_rank, 3);
        assert_eq!(cert.functional_rank, 3);
        assert!(cert.is_tight_involution);

        let id = BitMatF2::identity(d).unwrap();
        let x_mat = t1
            .to_bitmat()
            .unwrap()
            .mul(&t2.to_bitmat().unwrap())
            .unwrap()
            .mul(&t3.to_bitmat().unwrap())
            .unwrap();
        assert_eq!(x_mat.mul(&x_mat).unwrap(), id);
        assert_eq!(x_mat.add_xor(&id).unwrap().rank(), 3);

        // Devil's Advocate trap: pairwise distinct (u_i, phi_i) with <phi_i, u_j> = 0,
        // but u_3 = u_1 ^ u_2 and phi_3 = phi_1 ^ phi_2 -> rank collapses from 3 to 2!
        let t_dep = Transvection2048::new(
            d,
            t1.u.xor(&t2.u),
            t1.phi.xor(&t2.phi),
        )
        .unwrap();
        let dep_cert = audit_lemma_3_12_tight_chain(&[t1, t2, t_dep]).unwrap();
        assert!(dep_cert.pairwise_nilpotent_orthogonal);
        assert_eq!(dep_cert.displacement_rank, 2);
        assert!(!dep_cert.is_tight_involution);
    }

    #[test]
    fn test_entry2_lemma_a6_all_three_rank2_seeds_and_d7_rotation() {
        // Test all 3 seeds in d = 6 AND high-coordinate d = 40 (above bit 32!).
        for &d in &[6usize, 40usize] {
            let offset = if d == 6 { 0 } else { 32 };
            let t1 = Transvection2048::new(
                d,
                BitVec2048::unit(offset).unwrap(),
                BitVec2048::unit(offset + 1).unwrap(),
            )
            .unwrap();
            let t2 = Transvection2048::new(
                d,
                BitVec2048::unit(offset + 2).unwrap(),
                BitVec2048::unit(offset + 3).unwrap(),
            )
            .unwrap();
            let target = t1.to_bitmat().unwrap().mul(&t2.to_bitmat().unwrap()).unwrap();

            for seed in [
                Rank2SeedType::UnipotentSplitOrd2,
                Rank2SeedType::UnipotentJordan3Ord4,
                Rank2SeedType::IrreducibleTorusOrd3,
            ] {
                let p = solve_lemma_a6_rank2_bridge(&t1, &t2, seed).unwrap();
                let p_mat = p.to_bitmat().unwrap();
                let c1 = t1.to_bitmat().unwrap().mul(&p_mat).unwrap();
                let c2 = p_mat.mul(&t2.to_bitmat().unwrap()).unwrap();
                assert_eq!(c1.mul(&c2).unwrap(), target);
                assert_eq!(
                    c1.multiplicative_order(12).unwrap(),
                    Some(seed.expected_order())
                );
                assert_eq!(
                    c2.multiplicative_order(12).unwrap(),
                    Some(seed.expected_order())
                );
            }
        }

        // Lemma 5.6 Mersenne d = 7 cyclic rotation word (matching Google Doc Sec 2.5):
        let u7 = BitVec2048::from_indices(7, &[0, 1]).unwrap();
        let phi7 = BitVec2048::from_indices(7, &[0, 1, 2, 4]).unwrap();
        let h7 = Transvection2048::new(7, u7, phi7).unwrap();
        let rep7 = verify_lemma_5_6_mersenne_rotation_word(&h7).unwrap();
        assert!(rep7.is_mersenne);
        assert!(rep7.commutator_word_is_identity);
        assert!(rep7.general_rotation_matches_tp_power_d);
    }

    #[test]
    fn test_entry6_fwht_wiener_kloosterman_and_artin_schreier_gf16_to_gf256() {
        let expected_table: &[(u32, u128, u64, u64, u64)] = &[
            (4, 16, 3, 0, 12),
            (5, 32, 9, 0, 19),
            (6, 64, 15, 0, 32),
            (7, 128, 29, 10, 54),
            (8, 256, 65, 32, 96),
        ];

        for &(n, exp_w, exp_ov, exp_lb, exp_ub) in expected_table {
            let field = Gf2nField::new(n).unwrap();
            let mut odd_coset = vec![0u8; field.q];
            for x in 1..field.q {
                if (x & 1) == 1 {
                    odd_coset[x] = 1;
                }
            }

            // Verify trace alignment literally at frequency a = 3 on GF(16):
            if n == 4 {
                let spec = field.fwht_trace_spectrum(&odd_coset).unwrap();
                let mut manual = 0i64;
                for x in 0..field.q {
                    if odd_coset[x] == 1 {
                        manual += if field.trace_prod(3, x as u32) == 0 {
                            1
                        } else {
                            -1
                        };
                    }
                }
                assert_eq!(spec[3], manual);
            }

            let rep = bound_kloosterman_inverse_overlap(&field, &odd_coset, &odd_coset).unwrap();
            assert_eq!(rep.wiener_l1_a, exp_w);
            assert_eq!(rep.exact_overlap, exp_ov);
            assert_eq!(rep.weil_lower_bound, exp_lb);
            assert_eq!(rep.weil_upper_bound, exp_ub);
            assert!(rep.bound_satisfied);
        }

        // Lemma 2.9 Artin-Schreier guardrail & Proposition 2.11 multi-power check on GF(128):
        let f128 = Gf2nField::new(7).unwrap();
        let mut coset = vec![0u8; f128.q];
        for x in 1..f128.q {
            if (x & 1) == 1 {
                coset[x] = 1;
            }
        }
        assert_eq!(
            bound_multi_power_intersection(&f128, &[1, 2], &[&coset, &coset]),
            Err(QuarantineError::FrobeniusExponentArtinSchreierCollapse { exponent: 2 })
        );
        let mp = bound_multi_power_intersection(&f128, &[1, 3], &[&coset, &coset]).unwrap();
        assert_eq!(mp.weil_degree_constant_c, 3);
        assert!(mp.bound_satisfied);
    }

    #[test]
    fn test_entry6_prop_7_2_mersenne_jump_wrappers_and_prop_6_2_lucas() {
        // Proposition 7.2 checks on n = 4, 5, 7, 8:
        let p4 = compute_prop_7_2_mersenne_densities(4).unwrap();
        assert_eq!(p4.d_pi_units.as_tuple(), (2, 5));
        assert_eq!(p4.d_sigma_pi_product.as_tuple(), (1, 5));
        assert_eq!(
            p4.regime,
            CyclicSumFreeRegime::PrimeMod3Eq2Jump { least_prime: 5 }
        );

        let p5 = compute_prop_7_2_mersenne_densities(5).unwrap();
        assert_eq!(p5.d_pi_units.as_tuple(), (10, 31));
        assert_eq!(p5.d_sigma_pi_product.as_tuple(), (5, 31));
        assert_eq!(p5.asymptotic_regime_ceiling.as_tuple(), (1, 6));

        let p7 = compute_prop_7_2_mersenne_densities(7).unwrap();
        assert_eq!(p7.d_pi_units.as_tuple(), (42, 127));
        assert_eq!(p7.d_sigma_pi_product.as_tuple(), (21, 127));
        assert_eq!(p7.asymptotic_regime_ceiling.as_tuple(), (1, 6));

        let p8 = compute_prop_7_2_mersenne_densities(8).unwrap();
        assert_eq!(p8.d_pi_units.as_tuple(), (2, 5));
        assert_eq!(p8.d_sigma_pi_product.as_tuple(), (1, 5));
        assert_eq!(p8.asymptotic_regime_ceiling.as_tuple(), (1, 5));

        // Proposition 6.2 Lucas orbit checks:
        let l4_3 = compute_prop_6_2_lucas_orbits(4, 3).unwrap();
        assert_eq!(l4_3.lucas_k, 4);
        assert_eq!(l4_3.exact_family_count_u128, Some(1024));
        assert_eq!(l4_3.full_field_max_density.as_tuple(), (5, 16));

        let l4_5 = compute_prop_6_2_lucas_orbits(4, 5).unwrap();
        assert_eq!(l4_5.lucas_k, 11);
        assert_eq!(l4_5.exact_family_count_u128, Some(1331));
        assert_eq!(l4_5.full_field_max_density.as_tuple(), (3, 8));

        let l5_31 = compute_prop_6_2_lucas_orbits(5, 31).unwrap();
        assert_eq!(l5_31.lucas_k, 3_010_349);

        let l6_9 = compute_prop_6_2_lucas_orbits(6, 9).unwrap();
        assert_eq!(l6_9.lucas_k, 76);
        assert_eq!(l6_9.exact_family_count_u128, Some(14_645_194_571_776));

        let l7_127 = compute_prop_6_2_lucas_orbits(7, 127).unwrap();
        assert_eq!(l7_127.lucas_k, 347_880_681_146_567_910_619_198_829u128);

        // Overflow-proof BigUint check on 4^85 = 2^170 > u128::MAX:
        let l8_3 = compute_prop_6_2_lucas_orbits(8, 3).unwrap();
        assert_eq!(l8_3.exact_family_count_u128, None);
        assert_eq!(
            l8_3.exact_family_count_decimal,
            "1496577676626844588240573268701473812127674924007424"
        );

        // Trace wrapper & FWHT triad-collision supersaturation check on GF(32):
        let field_32 = Gf2nField::new(5).unwrap();
        let all_units: Vec<u8> = (0..32).map(|x| if x == 0 { 0 } else { 1 }).collect();
        let w_rep =
            build_trace_wrapper_and_audit_supersaturation(&field_32, &[1, 2], &all_units).unwrap();
        assert!(w_rep.wrapper_contains_set);
        assert!(w_rep.wrapper_wiener_bound_holds);
        assert!(w_rep.is_self_inverse);
        assert!(w_rep.exceeds_quarter_ceiling);
        assert_eq!(w_rep.exact_additive_triad_collisions, 31 * 30);
    }

    #[test]
    fn test_entry8_tl_graph_coxeter_yang_baxter_and_ultrametric_discs() {
        // 1. Simple Lie algebra sl_3(GF(2)): 6 basis sandwiches, 21 cone sandwiches,
        //    26 quadratic envelope sandwiches with 10 mutual TL edges & 10 braid pairs!
        let sl3 = build_sl3_gf2();
        sl3.validate_lie_axioms().unwrap();
        assert_eq!(sl3.extract_basis_sandwiches().unwrap().len(), 6);
        assert_eq!(sl3.extract_exhaustive_sandwich_cone().unwrap().len(), 21);

        let quad_ops = sl3.extract_quadratic_envelope_sandwiches().unwrap();
        assert_eq!(quad_ops.len(), 26);
        let tl_sl3 = build_temperley_lieb_sandwich_graph(8, &quad_ops).unwrap();
        assert!(tl_sl3.all_involutions_verified);
        assert_eq!(tl_sl3.mutual_cubic_edges.len(), 10);
        assert_eq!(tl_sl3.braid_verified_pairs, 10);

        // 2. 7D Heisenberg Lie algebra H_7(GF(2)) with A_5 symplectic sandwich derivations:
        //    Tests 4-step Coxeter intertwiner R_{12}, exact inverse, Lie bracket preservation,
        //    and full 12-step Yang-Baxter equation R_{23} R_{12} R_{23} == R_{12} R_{23} R_{12}!
        let mut h7 = Char2LieAlgebra::new("Heisenberg_H7", 7).unwrap();
        let z_vec = BitVec2048::unit(6).unwrap();
        h7.set_bracket(0, 1, z_vec).unwrap();
        h7.set_bracket(2, 3, z_vec).unwrap();
        h7.set_bracket(4, 5, z_vec).unwrap();
        h7.validate_lie_axioms().unwrap();

        let symp_t = |v_indices: &[usize]| -> SparseSandwich2048 {
            let v = BitVec2048::from_indices(7, v_indices).unwrap();
            let mut phi = BitVec2048::zero();
            // omega swaps (0,1), (2,3), (4,5)
            for &(p, q) in &[(0usize, 1usize), (2, 3), (4, 5)] {
                if v.get_bit(p) == 1 {
                    phi.set_bit(q);
                }
                if v.get_bit(q) == 1 {
                    phi.set_bit(p);
                }
            }
            let tr = Transvection2048::new(7, v, phi).unwrap();
            SparseSandwich2048::from_transvection(&tr)
        };

        let s_e1 = symp_t(&[0]);
        let s_e2 = symp_t(&[1, 2]);
        let s_e3 = symp_t(&[3]);
        let s_e4 = symp_t(&[2, 4]);
        let s_e5 = symp_t(&[5]);

        let r12 =
            CoxeterSandwichIntertwiner2048::new_verified(s_e1, s_e2, s_e3.clone()).unwrap();
        let r23 = CoxeterSandwichIntertwiner2048::new_verified(s_e3, s_e4, s_e5).unwrap();

        for idx in 0..7 {
            let b = BitVec2048::unit(idx).unwrap();
            assert_eq!(r12.apply_inverse(&r12.apply_forward(&b)), b);
            assert_eq!(r12.apply_forward(&r12.apply_inverse(&b)), b);
        }
        assert!(verify_yang_baxter_equation_s6(&r12, &r23).unwrap());

        let h7_twisted = r12.intertwine_lie_algebra(&h7).unwrap();
        h7_twisted.validate_lie_axioms().unwrap();
        assert_eq!(h7_twisted, h7); // Symplectic S_4 preserves H_7 identically!

        // 3. Weisfeiler-2 filtration & Ultrametric Potts residue discs on W(1; 3)' (dim = 7):
        let w13 = build_zassenhaus_derived(3);
        w13.validate_lie_axioms().unwrap();
        let g0 = BitVec2048::from_indices(7, &[1, 2, 3, 4, 5, 6]).unwrap();
        let w_depths = compute_weisfeiler_depths_from_subalgebra(&w13, &g0).unwrap();
        assert_eq!(w_depths, vec![-1, 0, 1, 2, 3, 4, 5]);

        // Coarse Bruhat-Tits 2-adic residue valuation v_2(depth + 2):
        let dyadic_strata: Vec<i32> = w_depths
            .iter()
            .map(|&dep| ((dep + 2) as u32).trailing_zeros() as i32)
            .collect();
        let ultra = stratify_ultrametric_residue_discs(&w13, &dyadic_strata).unwrap();
        assert_eq!(ultra.discs.len(), 3);
        assert_eq!(ultra.potts_diagonal_bracket_weight, 8);
        assert_eq!(ultra.potts_off_diagonal_bracket_weight, 16);

        // 4. Hardened checkpoint/resume + quarantine test:
        let tmp_dir = std::env::temp_dir().join("char2_future_3entry_test");
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();
        let ckpt = tmp_dir.join("sieve.ckpt");
        let disc = tmp_dir.join("discoveries.jsonl");
        let quar = tmp_dir.join("quarantine.jsonl");

        let mut broken = Char2LieAlgebra::new("broken_jacobi", 3).unwrap();
        broken.brackets[0][1] = BitVec2048::unit(2).unwrap(); // Asymmetric!

        let summary1 =
            run_hardened_sieve_batch(&[w13.clone(), broken], &ckpt, &disc, &quar).unwrap();
        assert_eq!(summary1.newly_certified, 1);
        assert_eq!(summary1.newly_quarantined, 1);
        assert_eq!(summary1.final_checkpoint_index, 2);

        let summary2 =
            run_hardened_sieve_batch(&[w13, sl3], &ckpt, &disc, &quar).unwrap();
        assert_eq!(summary2.resumed_from_index, 2);
        assert_eq!(summary2.newly_certified, 0);
        let _ = fs::remove_dir_all(&tmp_dir);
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
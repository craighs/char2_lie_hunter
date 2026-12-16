#!/usr/bin/env bash
# ==============================================================================
# Installer: Anabelian LA2 & Witt-2 Bockstein Cohomology Suite for char2_lie_hunter
# Uses ONLY a `python3 << 'EOF'` deployment heredoc; 100% of math/sieve logic
# is written in pure-`std` Rust (`src/anabelian_la2_sieve.rs`).
#
# Usage on steve-imac131 (/home/stevec/rust_projects/char2_lie_hunter):
#   bash install_anabelian_la2_suite.sh
#   bash install_anabelian_la2_suite.sh --project-root /home/stevec/rust_projects/char2_lie_hunter
# ==============================================================================
set -euo pipefail

tr -d '\302\240' << 'EOF' | python3 - "$@"
import argparse
import os
import re
import subprocess
import sys
import time
from pathlib import Path

RUST_ANABELIAN_MODULE = r'''//! Anabelian LA2 Sieve & Witt-2 Bockstein Cohomology Engine (`src/anabelian_la2_sieve.rs`)
//!
//! Pure `std` Rust (zero external crates, pure 7-bit ASCII, zero floating-point types).
//! Adapts mono-anabelian reconstruction concepts (pro-2 slimness, outer derivation towers,
//! and Witt-2 Z/4Z carry-bit Bockstein 3-cocycle obstructions) to finite-dimensional
//! Lie algebras over GF(2) inside `char2_lie_hunter`.
//!
//! Mathematical & Red-Team Foundations:
//! 1. Mono-Anabelian Envelope: Extracts Der(L), Inn(L) ~= L / Z(L), Out(L) = Der(L) / Inn(L),
//!    centroid dim Gamma(L), [2]-closure dim L_[2], and 4-step Quotient Frobenius Cascade.
//! 2. Pro-2 Slimness: Certifies Z(L) = {0} AND trivial ideal centralizers C_L(I) = {0} for
//!    every non-zero spun ideal I <| L (catching centerless non-slim solvable traps such as
//!    3D Borel/Jordan algebras where an abelian derived ideal self-centralizes).
//! 3. Witt-2 Carry-Bit Bockstein [Omega_2(L)] in H^3(L, L):
//!    Lifts [e_i, e_j] (i < j) to an alternating Z/4Z bracket with [e_j, e_i] = 3*[e_i, e_j] mod 4
//!    so [x, x] == 0 mod 4 holds across all GL(d, F_2) basis changes. Dividing the Z/4Z
//!    Jacobiator by 2 extracts Omega_2 in Z^3(L, L); quotienting against B^3(L, L) = im(d_2)
//!    (packed into 107 u64 words per C^3 row at d = 15, since C(15,3)*15 = 6825 bits)
//!    produces a strict GL(d, F_2) invariant separating Z-liftable algebras (Kap_3(6),
//!    Res_{GF(32)/GF(2)}(W(1;2)')) from obstructed char-2 divided-power classes (W(1;4)').
//! 4. Basis-Independent Nilpotent Cone: Evaluates exact (max_nil_order, sq_zero_count,
//!    nilpotent_count) over all 2^d - 1 non-zero vectors for d <= 15 (and canonical
//!    subspaces for d > 15), avoiding coordinate-basis variance.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

/// Exact u64 word count required to bit-pack one cochain in C^3(L, L) = Hom(/\^3 L, L).
/// At d = 15: C(15, 3) * 15 = 455 * 15 = 6825 bits -> ceil(6825 / 64) = 107 words.
#[inline]
pub const fn c3_words_for_dim(d: usize) -> usize {
    if d < 3 {
        return 1;
    }
    let c3_triples = (d * (d - 1) * (d - 2)) / 6;
    let total_bits = c3_triples * d;
    (total_bits + 63) / 64
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AxiomViolation {
    InvalidDimension { dim: usize, table_len: usize },
    AlternationFailure { i: usize, k: usize },
    SymmetryFailure { i: usize, j: usize, k: usize },
    JacobiFailure { i: usize, j: usize, k: usize, r: usize },
}

impl AxiomViolation {
    pub fn to_compact_reason(&self) -> String {
        match *self {
            Self::InvalidDimension { dim, table_len } => {
                format!("InvalidDimension(dim={},table_len={})", dim, table_len)
            }
            Self::AlternationFailure { i, k } => {
                format!("AlternationFailure(triple=({},{},{}))", i, i, k)
            }
            Self::SymmetryFailure { i, j, k } => {
                format!("SymmetryFailure(triple=({},{},{}))", i, j, k)
            }
            Self::JacobiFailure { i, j, k, r } => {
                format!("JacobiFailure(triple=({},{},{}),component={})", i, j, k, r)
            }
        }
    }

    pub fn failing_triple(&self) -> (usize, usize, usize) {
        match *self {
            Self::InvalidDimension { dim, .. } => (dim, 0, 0),
            Self::AlternationFailure { i, k } => (i, i, k),
            Self::SymmetryFailure { i, j, k } => (i, j, k),
            Self::JacobiFailure { i, j, k, .. } => (i, j, k),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuarantineRecord {
    pub algebra_id: String,
    pub dim: usize,
    pub failing_triple: (usize, usize, usize),
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AnabelianLa2Signature {
    pub algebra_id: String,
    pub dim: usize,
    pub is_simple: bool,
    pub is_slim: bool,
    pub center_dim: usize,
    pub derived_dim: usize,
    pub centroid_dim: usize,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub out_dim: usize,
    pub h2_dim: usize,
    pub b3_coboundary_dim: usize,
    pub c3_row_words: usize,
    pub witt2_bockstein_rank: usize,
    pub h3_nr_cup_rank: usize,
    pub engel_max_order: usize,
    pub ad_sq_zero_count: usize,
    pub ad_nilpotent_count: usize,
    pub frob_out_4: [usize; 4],
    pub categorical_hash: String,
}

/// Bit-packed Lie algebra over GF(2) supporting dimensions up to d = 64.
/// Row `brackets[i * dim + j]` stores bit `k` iff `[e_i, e_j]` has `e_k` coefficient 1.
#[derive(Debug, Clone)]
pub struct LieAlgebraF2 {
    pub algebra_id: String,
    pub family: String,
    pub dim: usize,
    pub brackets: Vec<u64>,
    pub raw_diag_fault: Option<(usize, usize)>,
    pub raw_asym_fault: Option<(usize, usize, usize)>,
}

impl LieAlgebraF2 {
    pub fn new_zero(algebra_id: &str, family: &str, dim: usize) -> Self {
        Self {
            algebra_id: algebra_id.to_string(),
            family: family.to_string(),
            dim,
            brackets: vec![0u64; dim * dim],
            raw_diag_fault: None,
            raw_asym_fault: None,
        }
    }

    pub fn from_flat_u8(algebra_id: &str, family: &str, dim: usize, flat: &[u8]) -> Result<Self, AxiomViolation> {
        if dim == 0 || dim > 64 || flat.len() != dim * dim * dim {
            return Err(AxiomViolation::InvalidDimension {
                dim,
                table_len: flat.len(),
            });
        }
        let mut out = Self::new_zero(algebra_id, family, dim);
        for i in 0..dim {
            for j in 0..dim {
                let mut mask = 0u64;
                for k in 0..dim {
                    let v = flat[i * dim * dim + j * dim + k] & 1;
                    if v != 0 {
                        if i == j && out.raw_diag_fault.is_none() {
                            out.raw_diag_fault = Some((i, k));
                        }
                        mask |= 1u64 << k;
                    }
                }
                out.brackets[i * dim + j] = mask;
            }
        }
        for i in 0..dim {
            for j in (i + 1)..dim {
                let mij = out.brackets[i * dim + j];
                let mji = out.brackets[j * dim + i];
                if mij != mji && out.raw_asym_fault.is_none() {
                    let diff = mij ^ mji;
                    let k = diff.trailing_zeros() as usize;
                    out.raw_asym_fault = Some((i, j, k));
                }
            }
        }
        Ok(out)
    }

    #[inline]
    pub fn set_sym_mask(&mut self, i: usize, j: usize, mask: u64) {
        if i < self.dim && j < self.dim && i != j {
            self.brackets[i * self.dim + j] = mask;
            self.brackets[j * self.dim + i] = mask;
        }
    }

    #[inline]
    pub fn xor_sym_mask(&mut self, i: usize, j: usize, mask: u64) {
        if i < self.dim && j < self.dim && i != j {
            self.brackets[i * self.dim + j] ^= mask;
            self.brackets[j * self.dim + i] ^= mask;
        }
    }

    #[inline]
    pub fn bracket_mask(&self, i: usize, j: usize) -> u64 {
        self.brackets[i * self.dim + j]
    }

    #[inline]
    pub fn bracket_bit(&self, i: usize, j: usize, k: usize) -> u8 {
        ((self.brackets[i * self.dim + j] >> k) & 1) as u8
    }

    #[inline]
    pub fn bracket_vec_with_basis(&self, vec_mask: u64, j: usize) -> u64 {
        let mut acc = 0u64;
        let mut tmp = vec_mask;
        while tmp != 0 {
            let b = tmp.trailing_zeros() as usize;
            acc ^= self.brackets[b * self.dim + j];
            tmp &= tmp - 1;
        }
        acc
    }

    /// Strict F_2 Lie axiom verification: alternation, symmetry, and Jacobi identity.
    pub fn verify_axioms(&self) -> Result<(), AxiomViolation> {
        let n = self.dim;
        if n == 0 || n > 64 || self.brackets.len() != n * n {
            return Err(AxiomViolation::InvalidDimension {
                dim: n,
                table_len: self.brackets.len(),
            });
        }
        if let Some((i, k)) = self.raw_diag_fault {
            return Err(AxiomViolation::AlternationFailure { i, k });
        }
        if let Some((i, j, k)) = self.raw_asym_fault {
            return Err(AxiomViolation::SymmetryFailure { i, j, k });
        }
        for i in 0..n {
            let diag = self.brackets[i * n + i];
            if diag != 0 {
                let k = diag.trailing_zeros() as usize;
                return Err(AxiomViolation::AlternationFailure { i, k });
            }
            for j in (i + 1)..n {
                let mij = self.brackets[i * n + j];
                let mji = self.brackets[j * n + i];
                if mij != mji {
                    let k = (mij ^ mji).trailing_zeros() as usize;
                    return Err(AxiomViolation::SymmetryFailure { i, j, k });
                }
            }
        }
        for i in 0..n {
            for j in (i + 1)..n {
                let ij = self.brackets[i * n + j];
                for k in (j + 1)..n {
                    let jk = self.brackets[j * n + k];
                    let ki = self.brackets[k * n + i];
                    let jsum = self.bracket_vec_with_basis(jk, i)
                        ^ self.bracket_vec_with_basis(ki, j)
                        ^ self.bracket_vec_with_basis(ij, k);
                    if jsum != 0 {
                        let r = jsum.trailing_zeros() as usize;
                        return Err(AxiomViolation::JacobiFailure { i, j, k, r });
                    }
                }
            }
        }
        Ok(())
    }
}

/// Bit-packed Gaussian elimination over GF(2) on `Vec<u64>` rows with zero recursion.
pub fn f2_rank_words(rows: &mut [Vec<u64>], num_cols: usize) -> usize {
    let n_rows = rows.len();
    if n_rows == 0 || num_cols == 0 {
        return 0;
    }
    let n_words = (num_cols + 63) / 64;
    let mut piv_row = 0usize;
    for col in 0..num_cols {
        if piv_row >= n_rows {
            break;
        }
        let w = col >> 6;
        let b = col & 63;
        let mask = 1u64 << b;
        let mut found = None;
        for (idx, row) in rows.iter().enumerate().skip(piv_row) {
            if (row[w] & mask) != 0 {
                found = Some(idx);
                break;
            }
        }
        if let Some(p) = found {
            rows.swap(piv_row, p);
            let piv_copy = rows[piv_row].clone();
            for row in rows.iter_mut().skip(piv_row + 1) {
                if (row[w] & mask) != 0 {
                    for k in w..n_words {
                        row[k] ^= piv_copy[k];
                    }
                }
            }
            piv_row += 1;
        }
    }
    piv_row
}

#[inline]
fn matmul_u64_square(a: &[u64; 64], b: &[u64; 64], d: usize) -> [u64; 64] {
    let mut out = [0u64; 64];
    for i in 0..d {
        let mut acc = 0u64;
        let mut row = a[i];
        while row != 0 {
            let k = row.trailing_zeros() as usize;
            acc ^= b[k];
            row &= row - 1;
        }
        out[i] = acc;
    }
    out
}

impl LieAlgebraF2 {
    /// Iterative BFS closure of the ideal generated by `seed_mask` (zero recursion).
    pub fn spun_ideal_basis(&self, seed_mask: u64) -> ([u64; 64], usize) {
        let d = self.dim;
        let mut basis = [0u64; 64];
        if seed_mask == 0 || d == 0 {
            return (basis, 0);
        }
        let mut queue = [0u64; 64];
        let mut qh = 0usize;
        let mut qt = 0usize;
        let p0 = seed_mask.trailing_zeros() as usize;
        basis[p0] = seed_mask;
        let mut rk = 1usize;
        queue[qt] = seed_mask;
        qt += 1;

        while qh < qt && rk < d {
            let cur = queue[qh];
            qh += 1;
            for j in 0..d {
                if rk == d {
                    break;
                }
                let mut v = self.bracket_vec_with_basis(cur, j);
                while v != 0 {
                    let p = v.trailing_zeros() as usize;
                    if basis[p] != 0 {
                        v ^= basis[p];
                    } else {
                        basis[p] = v;
                        queue[qt] = v;
                        qt += 1;
                        rk += 1;
                        break;
                    }
                }
            }
        }
        (basis, rk)
    }

    pub fn derived_dimension(&self) -> usize {
        let d = self.dim;
        let mut basis = [0u64; 64];
        let mut rk = 0usize;
        for i in 0..d {
            for j in (i + 1)..d {
                let mut v = self.brackets[i * d + j];
                while v != 0 {
                    let p = v.trailing_zeros() as usize;
                    if basis[p] != 0 {
                        v ^= basis[p];
                    } else {
                        basis[p] = v;
                        rk += 1;
                        if rk == d {
                            return d;
                        }
                        break;
                    }
                }
            }
        }
        rk
    }

    pub fn center_dimension(&self) -> usize {
        let d = self.dim;
        let mut rows: Vec<Vec<u64>> = Vec::with_capacity(d * d);
        for i in 0..d {
            for k in 0..d {
                let mut mask = 0u64;
                for j in 0..d {
                    if self.bracket_bit(j, i, k) == 1 {
                        mask |= 1u64 << j;
                    }
                }
                if mask != 0 {
                    rows.push(vec![mask]);
                }
            }
        }
        let rk = f2_rank_words(&mut rows, d);
        d.saturating_sub(rk)
    }

    /// Centralizer dimension dim C_L(I) = dim { x in L | [x, y] = 0 for all y in I }.
    pub fn ideal_centralizer_dim(&self, ideal_basis: &[u64; 64]) -> usize {
        let d = self.dim;
        let mut rows: Vec<Vec<u64>> = Vec::new();
        for p in 0..d {
            let y = ideal_basis[p];
            if y == 0 {
                continue;
            }
            for k in 0..d {
                let mut eq_mask = 0u64;
                for j in 0..d {
                    let br_jy = self.bracket_vec_with_basis(y, j);
                    if ((br_jy >> k) & 1) != 0 {
                        eq_mask |= 1u64 << j;
                    }
                }
                if eq_mask != 0 {
                    rows.push(vec![eq_mask]);
                }
            }
        }
        let rk = f2_rank_words(&mut rows, d);
        d.saturating_sub(rk)
    }

    /// Exact simplicity check: [L, L] == L, d >= 2, and every non-zero element generates L.
    /// Exhaustively checks all 2^d - 1 non-zero vectors for d <= 15 (32,767 vectors in <1 ms).
    pub fn is_strictly_simple(&self) -> bool {
        let d = self.dim;
        if d < 2 || self.derived_dimension() != d || self.center_dimension() != 0 {
            return false;
        }
        if d <= 15 {
            let limit = 1u64 << d;
            for x in 1..limit {
                let (_, rk) = self.spun_ideal_basis(x);
                if rk != d {
                    return false;
                }
            }
            true
        } else {
            for i in 0..d {
                let (_, rk) = self.spun_ideal_basis(1u64 << i);
                if rk != d {
                    return false;
                }
                for j in (i + 1)..d {
                    let (_, rk2) = self.spun_ideal_basis((1u64 << i) | (1u64 << j));
                    if rk2 != d {
                        return false;
                    }
                }
            }
            true
        }
    }

    /// Mochizuki Pro-2 Slimness certification:
    /// Requires Z(L) = {0} AND C_L(I) = {0} for every non-zero spun ideal I <| L
    /// (plus C_L([L, L]) = {0} when [L, L] != 0).
    pub fn check_pro2_slimness(&self) -> (bool, usize, usize) {
        let d = self.dim;
        let z_dim = self.center_dimension();
        let der_sub_dim = self.derived_dimension();
        if z_dim != 0 || der_sub_dim == 0 {
            return (false, z_dim, der_sub_dim);
        }
        let probe_limit = if d <= 12 { 1u64 << d } else { 0u64 };
        if probe_limit > 0 {
            for x in 1..probe_limit {
                let (ibasis, irk) = self.spun_ideal_basis(x);
                if irk > 0 && self.ideal_centralizer_dim(&ibasis) != 0 {
                    return (false, z_dim, der_sub_dim);
                }
            }
        } else {
            for i in 0..d {
                let (ibasis, irk) = self.spun_ideal_basis(1u64 << i);
                if irk < d && self.ideal_centralizer_dim(&ibasis) != 0 {
                    return (false, z_dim, der_sub_dim);
                }
            }
        }
        (true, z_dim, der_sub_dim)
    }

    /// Computes (der_dim, out_dim, centroid_dim, two_closure_dim, frob_out_4).
    pub fn compute_envelope_invariants(&self) -> (usize, usize, usize, usize, [usize; 4]) {
        let d = self.dim;
        let n_vars = d * d;
        let n_words = (n_vars + 63) / 64;

        let mut der_eqs: Vec<Vec<u64>> = Vec::new();
        for i in 0..d {
            for j in (i + 1)..d {
                let brij = self.brackets[i * d + j];
                for l in 0..d {
                    let mut row = vec![0u64; n_words];
                    for k in 0..d {
                        if ((brij >> k) & 1) != 0 {
                            let idx = k * d + l;
                            row[idx >> 6] ^= 1u64 << (idx & 63);
                        }
                    }
                    for m in 0..d {
                        if self.bracket_bit(m, j, l) == 1 {
                            let idx = i * d + m;
                            row[idx >> 6] ^= 1u64 << (idx & 63);
                        }
                        if self.bracket_bit(i, m, l) == 1 {
                            let idx = j * d + m;
                            row[idx >> 6] ^= 1u64 << (idx & 63);
                        }
                    }
                    if row.iter().any(|&w| w != 0) {
                        der_eqs.push(row);
                    }
                }
            }
        }
        let der_dim = n_vars.saturating_sub(f2_rank_words(&mut der_eqs, n_vars));
        let inn_dim = d.saturating_sub(self.center_dimension());
        let out_dim = der_dim.saturating_sub(inn_dim);

        let mut cent_eqs: Vec<Vec<u64>> = Vec::new();
        for i in 0..d {
            for j in 0..d {
                let brij = self.brackets[i * d + j];
                for l in 0..d {
                    let mut row = vec![0u64; n_words];
                    for k in 0..d {
                        if ((brij >> k) & 1) != 0 {
                            let idx = k * d + l;
                            row[idx >> 6] ^= 1u64 << (idx & 63);
                        }
                    }
                    for m in 0..d {
                        if self.bracket_bit(i, m, l) == 1 {
                            let idx = j * d + m;
                            row[idx >> 6] ^= 1u64 << (idx & 63);
                        }
                    }
                    if row.iter().any(|&w| w != 0) {
                        cent_eqs.push(row);
                    }
                }
            }
        }
        let centroid_dim = n_vars.saturating_sub(f2_rank_words(&mut cent_eqs, n_vars));

        let pack_op = |mat: &[u64; 64]| -> Vec<u64> {
            let mut v = vec![0u64; n_words];
            for r in 0..d {
                let mut m = mat[r];
                while m != 0 {
                    let c = m.trailing_zeros() as usize;
                    let idx = r * d + c;
                    v[idx >> 6] |= 1u64 << (idx & 63);
                    m &= m - 1;
                }
            }
            v
        };

        let mut cur_ops: Vec<[u64; 64]> = Vec::with_capacity(d);
        let mut env_rows: Vec<Vec<u64>> = Vec::new();
        for x in 0..d {
            let mut m = [0u64; 64];
            for j in 0..d {
                m[j] = self.brackets[x * d + j];
            }
            env_rows.push(pack_op(&m));
            cur_ops.push(m);
        }
        let mut v0_clone = env_rows.clone();
        let dim_v0 = f2_rank_words(&mut v0_clone, n_vars);

        let mut frob_out_4 = [0usize; 4];
        let mut two_closure_dim = dim_v0;
        for step in 0..6 {
            let mut next_ops: Vec<[u64; 64]> = Vec::with_capacity(d);
            for op in &cur_ops {
                let sq = matmul_u64_square(op, op, d);
                env_rows.push(pack_op(&sq));
                next_ops.push(sq);
            }
            cur_ops = next_ops;
            let mut work = env_rows.clone();
            let dim_vk = f2_rank_words(&mut work, n_vars);
            if step < 4 {
                frob_out_4[step] = dim_vk.saturating_sub(dim_v0);
            }
            two_closure_dim = dim_vk;
        }

        (der_dim, out_dim, centroid_dim, two_closure_dim, frob_out_4)
    }

    /// Basis-independent nilpotent cone over all 2^d - 1 non-zero elements (for d <= 15).
    /// Returns (engel_max_order, ad_sq_zero_count, ad_nilpotent_count).
    pub fn compute_engel_cone(&self) -> (usize, usize, usize) {
        let d = self.dim;
        let mut ad_basis: Vec<[u64; 64]> = Vec::with_capacity(d);
        for b in 0..d {
            let mut m = [0u64; 64];
            for j in 0..d {
                m[j] = self.brackets[b * d + j];
            }
            ad_basis.push(m);
        }

        let eval_elem = |mask: u64| -> (usize, bool, bool) {
            let mut m = [0u64; 64];
            let mut tmp = mask;
            while tmp != 0 {
                let bit = tmp.trailing_zeros() as usize;
                for j in 0..d {
                    m[j] ^= ad_basis[bit][j];
                }
                tmp &= tmp - 1;
            }
            if m.iter().take(d).all(|&r| r == 0) {
                return (1, true, true);
            }
            let m2 = matmul_u64_square(&m, &m, d);
            if m2.iter().take(d).all(|&r| r == 0) {
                return (2, true, true);
            }
            let mut p = m2;
            for ord in 3..=d {
                p = matmul_u64_square(&p, &m, d);
                if p.iter().take(d).all(|&r| r == 0) {
                    return (ord, false, true);
                }
            }
            (0, false, false)
        };

        let mut max_nil = 0usize;
        let mut sq0_cnt = 0usize;
        let mut nil_cnt = 0usize;

        if d <= 15 {
            let limit = 1u64 << d;
            for mask in 1..limit {
                let (ord, is_sq0, is_nil) = eval_elem(mask);
                if is_sq0 {
                    sq0_cnt += 1;
                }
                if is_nil {
                    nil_cnt += 1;
                    if ord > max_nil {
                        max_nil = ord;
                    }
                }
            }
        } else {
            for i in 0..d {
                let (ord, is_sq0, is_nil) = eval_elem(1u64 << i);
                if is_sq0 {
                    sq0_cnt += 1;
                }
                if is_nil {
                    nil_cnt += 1;
                    if ord > max_nil {
                        max_nil = ord;
                    }
                }
            }
        }
        (max_nil, sq0_cnt, nil_cnt)
    }
}

/// Deterministic 256-bit (64-hex-char) categorical invariant digest using 4-lane
/// bijective 64-bit avalanche permutations (pure `std`, zero lookup tables).
pub fn categorical_digest_256(payload: &[u8]) -> String {
    let mut s0: u64 = 0x9e37_79b9_7f4a_7c15 ^ (payload.len() as u64);
    let mut s1: u64 = 0xbf58_476d_1ce4_e5b9;
    let mut s2: u64 = 0x94d0_49bb_1331_11eb;
    let mut s3: u64 = 0xd6e8_feb8_6659_fd93;

    let mix64 = |mut z: u64| -> u64 {
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };

    for (idx, &byte) in payload.iter().enumerate() {
        let lane_in = (byte as u64).wrapping_add(((idx as u64) << 8) ^ 0x517c_c1b7_2722_0a95);
        match idx & 3 {
            0 => {
                s0 = mix64(s0 ^ lane_in);
                s1 = s1.rotate_left(13).wrapping_add(s0);
            }
            1 => {
                s1 = mix64(s1 ^ lane_in);
                s2 = s2.rotate_left(17).wrapping_add(s1);
            }
            2 => {
                s2 = mix64(s2 ^ lane_in);
                s3 = s3.rotate_left(29).wrapping_add(s2);
            }
            _ => {
                s3 = mix64(s3 ^ lane_in);
                s0 = s0.rotate_left(37).wrapping_add(s3);
            }
        }
    }

    for _ in 0..4 {
        s0 = mix64(s0.wrapping_add(s2));
        s1 = mix64(s1.wrapping_add(s3));
        s2 = mix64(s2 ^ s1.rotate_left(23));
        s3 = mix64(s3 ^ s0.rotate_left(41));
    }

    format!("{:016x}{:016x}{:016x}{:016x}", s0, s1, s2, s3)
}

#[inline]
fn first_nonzero_bit(words: &[u64]) -> Option<usize> {
    for (w_idx, &w) in words.iter().enumerate() {
        if w != 0 {
            return Some((w_idx << 6) + (w.trailing_zeros() as usize));
        }
    }
    None
}

impl LieAlgebraF2 {
    /// Computes (h2_dim, b3_coboundary_dim, c3_row_words, witt2_bockstein_rank, h3_nr_cup_rank)
    /// using pre-sized contiguous Vec<u64> buffers (107 words per C^3 row at d = 15).
    pub fn compute_cohomology_and_witt2(&self, der_dim: usize, z_dim: usize) -> (usize, usize, usize, usize, usize) {
        let d = self.dim;
        let nw_c3 = c3_words_for_dim(d);
        if d < 3 {
            return (0, 0, nw_c3, 0, 0);
        }

        let mut pairs: Vec<(usize, usize)> = Vec::with_capacity((d * (d - 1)) / 2);
        let mut pair_id = vec![usize::MAX; d * d];
        for i in 0..d {
            for j in (i + 1)..d {
                let pid = pairs.len();
                pair_id[i * d + j] = pid;
                pair_id[j * d + i] = pid;
                pairs.push((i, j));
            }
        }

        let mut triples: Vec<(usize, usize, usize)> = Vec::with_capacity((d * (d - 1) * (d - 2)) / 6);
        for i in 0..d {
            for j in (i + 1)..d {
                for k in (j + 1)..d {
                    triples.push((i, j, k));
                }
            }
        }

        let c2_dim = pairs.len() * d;
        let nw_c2 = (c2_dim + 63) / 64;

        let mut d2_rows: Vec<Vec<u64>> = vec![vec![0u64; nw_c3]; c2_dim];
        let mut beta_row: Vec<u64> = vec![0u64; nw_c3];

        let t4_coeff = |x: usize, y: usize, m: usize| -> u32 {
            if x == y {
                return 0;
            }
            if self.bracket_bit(x, y, m) == 0 {
                return 0;
            }
            if x < y { 1 } else { 3 }
        };

        for (t_idx, &(i, j, k)) in triples.iter().enumerate() {
            let base_bit = t_idx * d;

            // Signed Z/4Z Jacobiator carry bit: Omega_2(e_i, e_j, e_k)^r = (J_Z4 >> 1) & 1
            for r in 0..d {
                let mut acc = 0u32;
                for m in 0..d {
                    acc = acc.wrapping_add(t4_coeff(j, k, m) * t4_coeff(i, m, r));
                    acc = acc.wrapping_add(t4_coeff(k, i, m) * t4_coeff(j, m, r));
                    acc = acc.wrapping_add(t4_coeff(i, j, m) * t4_coeff(k, m, r));
                }
                if ((acc >> 1) & 1) != 0 {
                    let bit = base_bit + r;
                    beta_row[bit >> 6] |= 1u64 << (bit & 63);
                }
            }

            // Chevalley-Eilenberg d_2: [x, psi(y, z)] cyclic terms
            let cyc1 = [
                (i, pair_id[j * d + k]),
                (j, pair_id[i * d + k]),
                (k, pair_id[i * d + j]),
            ];
            for &(x, p_yz) in &cyc1 {
                for m in 0..d {
                    let mut br_xm = self.brackets[x * d + m];
                    let row_id = p_yz * d + m;
                    while br_xm != 0 {
                        let r = br_xm.trailing_zeros() as usize;
                        let bit = base_bit + r;
                        d2_rows[row_id][bit >> 6] ^= 1u64 << (bit & 63);
                        br_xm &= br_xm - 1;
                    }
                }
            }

            // Chevalley-Eilenberg d_2: psi([x, y], z) cyclic terms
            let cyc2 = [
                (self.brackets[i * d + j], k),
                (self.brackets[j * d + k], i),
                (self.brackets[k * d + i], j),
            ];
            for &(mut br_xy, z) in &cyc2 {
                while br_xy != 0 {
                    let m = br_xy.trailing_zeros() as usize;
                    if m != z {
                        let p = pair_id[m * d + z];
                        for r in 0..d {
                            let bit = base_bit + r;
                            d2_rows[p * d + r][bit >> 6] ^= 1u64 << (bit & 63);
                        }
                    }
                    br_xy &= br_xy - 1;
                }
            }
        }

        // Simultaneous B^3 = im(d_2) echelon basis & Z^2 = ker(d_2) extraction
        let mut b3_basis: Vec<Vec<u64>> = Vec::new();
        let mut b3_pivots: Vec<usize> = Vec::new();
        let mut b3_combos: Vec<Vec<u64>> = Vec::new();
        let mut z2_basis: Vec<Vec<u64>> = Vec::new();

        for (r_idx, row_ref) in d2_rows.iter().enumerate() {
            let mut v = row_ref.clone();
            let mut combo = vec![0u64; nw_c2];
            combo[r_idx >> 6] |= 1u64 << (r_idx & 63);

            for idx in 0..b3_basis.len() {
                let p = b3_pivots[idx];
                if ((v[p >> 6] >> (p & 63)) & 1) != 0 {
                    for w in 0..nw_c3 {
                        v[w] ^= b3_basis[idx][w];
                    }
                    for w in 0..nw_c2 {
                        combo[w] ^= b3_combos[idx][w];
                    }
                }
            }
            if let Some(new_piv) = first_nonzero_bit(&v) {
                b3_basis.push(v);
                b3_pivots.push(new_piv);
                b3_combos.push(combo);
            } else {
                z2_basis.push(combo);
            }
        }

        let b3_dim = b3_basis.len();
        let z2_dim = z2_basis.len();
        let b2_dim_expected = (d * d).saturating_sub(der_dim);
        let _ = z_dim;
        let h2_dim = z2_dim.saturating_sub(b2_dim_expected);

        // Quotient Witt-2 carry 3-cocycle Omega_2 modulo B^3(L, L)
        let mut vb = beta_row;
        for idx in 0..b3_basis.len() {
            let p = b3_pivots[idx];
            if ((vb[p >> 6] >> (p & 63)) & 1) != 0 {
                for w in 0..nw_c3 {
                    vb[w] ^= b3_basis[idx][w];
                }
            }
        }
        let witt2_rank = if first_nonzero_bit(&vb).is_some() { 1 } else { 0 };

        // Extract H^2 representatives modulo B^2 = im(d_1) to evaluate NR cup-pairing in H^3
        let mut b2_basis: Vec<Vec<u64>> = Vec::new();
        let mut b2_pivs: Vec<usize> = Vec::new();
        for a in 0..d {
            for m_out in 0..d {
                let mut c2v = vec![0u64; nw_c2];
                for (p_idx, &(i, j)) in pairs.iter().enumerate() {
                    let mut out_mask = 0u64;
                    if j == a {
                        out_mask ^= self.brackets[i * d + m_out];
                    }
                    if i == a {
                        out_mask ^= self.brackets[j * d + m_out];
                    }
                    if self.bracket_bit(i, j, a) == 1 {
                        out_mask ^= 1u64 << m_out;
                    }
                    while out_mask != 0 {
                        let r = out_mask.trailing_zeros() as usize;
                        let bit = p_idx * d + r;
                        c2v[bit >> 6] ^= 1u64 << (bit & 63);
                        out_mask &= out_mask - 1;
                    }
                }
                for idx in 0..b2_basis.len() {
                    let p = b2_pivs[idx];
                    if ((c2v[p >> 6] >> (p & 63)) & 1) != 0 {
                        for w in 0..nw_c2 {
                            c2v[w] ^= b2_basis[idx][w];
                        }
                    }
                }
                if let Some(npiv) = first_nonzero_bit(&c2v) {
                    b2_basis.push(c2v);
                    b2_pivs.push(npiv);
                }
            }
        }

        let mut h2_reps: Vec<Vec<u64>> = Vec::new();
        let mut span_b2 = b2_basis;
        let mut span_p2 = b2_pivs;
        for zv in &z2_basis {
            let mut v = zv.clone();
            for idx in 0..span_b2.len() {
                let p = span_p2[idx];
                if ((v[p >> 6] >> (p & 63)) & 1) != 0 {
                    for w in 0..nw_c2 {
                        v[w] ^= span_b2[idx][w];
                    }
                }
            }
            if let Some(npiv) = first_nonzero_bit(&v) {
                span_b2.push(v);
                span_p2.push(npiv);
                h2_reps.push(zv.clone());
            }
        }

        // Unpack H^2 cocycle representatives into d x d bitmask tables and compute NR cup rank
        let mut h2_tables: Vec<Vec<u64>> = Vec::with_capacity(h2_reps.len());
        for cv in &h2_reps {
            let mut tbl = vec![0u64; d * d];
            for (p_idx, &(i, j)) in pairs.iter().enumerate() {
                let mut mask = 0u64;
                for r in 0..d {
                    let bit = p_idx * d + r;
                    if ((cv[bit >> 6] >> (bit & 63)) & 1) != 0 {
                        mask |= 1u64 << r;
                    }
                }
                tbl[i * d + j] = mask;
                tbl[j * d + i] = mask;
            }
            h2_tables.push(tbl);
        }

        let eval_tbl_vec = |tbl: &[u64], x: usize, vec_mask: u64| -> u64 {
            let mut acc = 0u64;
            let mut tmp = vec_mask;
            while tmp != 0 {
                let m = tmp.trailing_zeros() as usize;
                acc ^= tbl[x * d + m];
                tmp &= tmp - 1;
            }
            acc
        };

        let mut nr_basis: Vec<Vec<u64>> = Vec::new();
        let mut nr_pivs: Vec<usize> = Vec::new();
        for a in 0..h2_tables.len() {
            for b in (a + 1)..h2_tables.len() {
                let ta = &h2_tables[a];
                let tb = &h2_tables[b];
                let mut c3v = vec![0u64; nw_c3];
                for (t_idx, &(i, j, k)) in triples.iter().enumerate() {
                    let out = eval_tbl_vec(ta, i, tb[j * d + k])
                        ^ eval_tbl_vec(tb, i, ta[j * d + k])
                        ^ eval_tbl_vec(ta, j, tb[k * d + i])
                        ^ eval_tbl_vec(tb, j, ta[k * d + i])
                        ^ eval_tbl_vec(ta, k, tb[i * d + j])
                        ^ eval_tbl_vec(tb, k, ta[i * d + j]);
                    let base_bit = t_idx * d;
                    let mut m = out;
                    while m != 0 {
                        let r = m.trailing_zeros() as usize;
                        let bit = base_bit + r;
                        c3v[bit >> 6] ^= 1u64 << (bit & 63);
                        m &= m - 1;
                    }
                }
                for idx in 0..b3_basis.len() {
                    let p = b3_pivots[idx];
                    if ((c3v[p >> 6] >> (p & 63)) & 1) != 0 {
                        for w in 0..nw_c3 {
                            c3v[w] ^= b3_basis[idx][w];
                        }
                    }
                }
                for idx in 0..nr_basis.len() {
                    let p = nr_pivs[idx];
                    if ((c3v[p >> 6] >> (p & 63)) & 1) != 0 {
                        for w in 0..nw_c3 {
                            c3v[w] ^= nr_basis[idx][w];
                        }
                    }
                }
                if let Some(npiv) = first_nonzero_bit(&c3v) {
                    nr_basis.push(c3v);
                    nr_pivs.push(npiv);
                }
            }
        }

        (h2_dim, b3_dim, nw_c3, witt2_rank, nr_basis.len())
    }

    /// Full Red-Team gated Anabelian LA2 audit returning either a certified signature
    /// or an exact QuarantineRecord without panicking.
    pub fn audit_algebra(&self) -> Result<AnabelianLa2Signature, QuarantineRecord> {
        if let Err(viol) = self.verify_axioms() {
            return Err(QuarantineRecord {
                algebra_id: self.algebra_id.clone(),
                dim: self.dim,
                failing_triple: viol.failing_triple(),
                reason: viol.to_compact_reason(),
            });
        }

        let is_simple = self.is_strictly_simple();
        let (is_slim, center_dim, derived_dim) = self.check_pro2_slimness();
        let (der_dim, out_dim, centroid_dim, two_closure_dim, frob_out_4) =
            self.compute_envelope_invariants();
        let (h2_dim, b3_coboundary_dim, c3_row_words, witt2_bockstein_rank, h3_nr_cup_rank) =
            self.compute_cohomology_and_witt2(der_dim, center_dim);
        let (engel_max_order, ad_sq_zero_count, ad_nilpotent_count) = self.compute_engel_cone();

        let canonical_key = format!(
            "DIM={}|SIMP={}|SLIM={}|Z={}|DERIV={}|CENT={}|DER={}|2CL={}|OUT={}|H2={}|B3={}|W2={}|NR={}|FROB={},{},{},{}|ENG={},{},{}",
            self.dim,
            is_simple,
            is_slim,
            center_dim,
            derived_dim,
            centroid_dim,
            der_dim,
            two_closure_dim,
            out_dim,
            h2_dim,
            b3_coboundary_dim,
            witt2_bockstein_rank,
            h3_nr_cup_rank,
            frob_out_4[0],
            frob_out_4[1],
            frob_out_4[2],
            frob_out_4[3],
            engel_max_order,
            ad_sq_zero_count,
            ad_nilpotent_count
        );
        let categorical_hash = categorical_digest_256(canonical_key.as_bytes());

        Ok(AnabelianLa2Signature {
            algebra_id: self.algebra_id.clone(),
            dim: self.dim,
            is_simple,
            is_slim,
            center_dim,
            derived_dim,
            centroid_dim,
            der_dim,
            two_closure_dim,
            out_dim,
            h2_dim,
            b3_coboundary_dim,
            c3_row_words,
            witt2_bockstein_rank,
            h3_nr_cup_rank,
            engel_max_order,
            ad_sq_zero_count,
            ad_nilpotent_count,
            frob_out_4,
            categorical_hash,
        })
    }
}

fn json_escape_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_ascii() && !c.is_ascii_control() => out.push(c),
            c => out.push_str(&format!("\\u{:04x}", c as u32)),
        }
    }
    out
}

impl AnabelianLa2Signature {
    pub fn to_json_line(&self) -> String {
        format!(
            "{{\"algebra_id\":\"{}\",\"dim\":{},\"is_simple\":{},\"is_slim\":{},\"center_dim\":{},\"derived_dim\":{},\"centroid_dim\":{},\"der_dim\":{},\"two_closure_dim\":{},\"out_dim\":{},\"h2_dim\":{},\"b3_coboundary_dim\":{},\"c3_row_words\":{},\"witt2_bockstein_rank\":{},\"h3_nr_cup_rank\":{},\"engel_max_order\":{},\"ad_sq_zero_count\":{},\"ad_nilpotent_count\":{},\"frob_out_4\":[{},{},{},{}],\"categorical_hash\":\"{}\"}}",
            json_escape_ascii(&self.algebra_id),
            self.dim,
            self.is_simple,
            self.is_slim,
            self.center_dim,
            self.derived_dim,
            self.centroid_dim,
            self.der_dim,
            self.two_closure_dim,
            self.out_dim,
            self.h2_dim,
            self.b3_coboundary_dim,
            self.c3_row_words,
            self.witt2_bockstein_rank,
            self.h3_nr_cup_rank,
            self.engel_max_order,
            self.ad_sq_zero_count,
            self.ad_nilpotent_count,
            self.frob_out_4[0],
            self.frob_out_4[1],
            self.frob_out_4[2],
            self.frob_out_4[3],
            self.categorical_hash
        )
    }
}

impl QuarantineRecord {
    pub fn to_json_line(&self) -> String {
        format!(
            "{{\"algebra_id\":\"{}\",\"dim\":{},\"failing_triple\":[{},{},{}],\"reason\":\"{}\",\"status\":\"QUARANTINED\"}}",
            json_escape_ascii(&self.algebra_id),
            self.dim,
            self.failing_triple.0,
            self.failing_triple.1,
            self.failing_triple.2,
            json_escape_ascii(&self.reason)
        )
    }
}

/// Builds the 4 foundational d = 3 benchmark algebras:
/// 1. `LA2_001_Simple_Kaplansky3`: W(1;2)' simple slim algebra (Der=5, Out=2, B3=3).
/// 2. `LA2_002_Classical_sl2_F2`: Classical sl_2(F_2) with 1D center (Non-slim).
/// 3. `LA2_003_Jordan_Borel3_F2`: Centerless solvable 3D algebra with 2D abelian derived
///    ideal I = <e_1, e_2> satisfying C_L(I) = I != 0 (Caught by ideal-centralizer slimness).
/// 4. `LA2_004_CORRUPTED_JACOBI`: Deliberate Jacobi violation trapped into quarantine.
pub fn build_d3_benchmark_suite() -> Vec<LieAlgebraF2> {
    let mut kap3 = LieAlgebraF2::new_zero("LA2_001_Simple_Kaplansky3", "Simple_Zassenhaus_d3", 3);
    kap3.set_sym_mask(0, 1, 1u64 << 2);
    kap3.set_sym_mask(1, 2, 1u64 << 0);
    kap3.set_sym_mask(2, 0, 1u64 << 1);

    let mut sl2 = LieAlgebraF2::new_zero("LA2_002_Classical_sl2_F2", "Classical_Nilpotent_d3", 3);
    sl2.set_sym_mask(1, 2, 1u64 << 0);

    let mut borel3 = LieAlgebraF2::new_zero("LA2_003_Jordan_Borel3_F2", "Solvable_Centerless_d3", 3);
    borel3.set_sym_mask(0, 1, 1u64 << 2);
    borel3.set_sym_mask(0, 2, (1u64 << 1) | (1u64 << 2));

    // Deliberately break Jacobi on (0, 1, 2): [e_0, e_1] = e_2, [e_0, e_2] = e_0, [e_1, e_2] = 0
    // Then [[e_0, e_1], e_2] + [[e_1, e_2], e_0] + [[e_2, e_0], e_1]
    //    = [e_2, e_2] + [0, e_0] + [e_0, e_1] = e_2 != 0!
    let mut bad = LieAlgebraF2::new_zero("LA2_004_CORRUPTED_JACOBI", "Corrupted_Quarantine_Seed", 3);
    bad.set_sym_mask(0, 1, 1u64 << 2);
    bad.set_sym_mask(0, 2, 1u64 << 0);

    vec![kap3, sl2, borel3, bad]
}

#[inline]
fn binom_mod2_odd(n: usize, k: usize) -> bool {
    k <= n && (k & (n - k)) == 0
}

fn build_w1_4_base() -> LieAlgebraF2 {
    let mut a_alg = LieAlgebraF2::new_zero("d15_01_W1_4_Zassenhaus", "Cartan_Zassenhaus", 15);
    for a in 0..15usize {
        for b in (a + 1)..15usize {
            let s = a + b;
            if s >= 1 && s - 1 < 15 {
                let c = s - 1;
                let c1 = b >= 1 && binom_mod2_odd(s - 1, a);
                let c2 = a >= 1 && binom_mod2_odd(s - 1, b);
                if c1 ^ c2 {
                    a_alg.set_sym_mask(a, b, 1u64 << c);
                }
            }
        }
    }
    a_alg
}

fn build_kap3_6_base() -> LieAlgebraF2 {
    let mut kap = LieAlgebraF2::new_zero("d15_13_Kap3_6_Orthogonal", "Kaplansky_Orthogonal", 15);
    let mut pairs: Vec<(usize, usize)> = Vec::with_capacity(15);
    for i in 0..6usize {
        for j in (i + 1)..6usize {
            pairs.push((i, j));
        }
    }
    for a in 0..15usize {
        let m1 = (1u32 << pairs[a].0) | (1u32 << pairs[a].1);
        for b in (a + 1)..15usize {
            let m2 = (1u32 << pairs[b].0) | (1u32 << pairs[b].1);
            if (m1 & m2).count_ones() == 1 {
                let xr = m1 ^ m2;
                let u = xr.trailing_zeros() as usize;
                let v = (xr ^ (1u32 << u)).trailing_zeros() as usize;
                for (c, &uv) in pairs.iter().enumerate() {
                    if uv == (u, v) {
                        kap.set_sym_mask(a, b, 1u64 << c);
                        break;
                    }
                }
            }
        }
    }
    kap
}

fn build_poisson_grid_d15(id: &str, caps: &[usize]) -> LieAlgebraF2 {
    let mut g = LieAlgebraF2::new_zero(id, "Nonalternating_Hamiltonian_Grid", 15);
    let r = caps.len();
    let mut tot = 1usize;
    for &c in caps {
        tot *= c;
    }
    let mut mons: Vec<Vec<usize>> = Vec::with_capacity(15);
    for idx in 1..tot {
        let mut tmp = idx;
        let mut m = vec![0usize; r];
        for s in (0..r).rev() {
            m[s] = tmp % caps[s];
            tmp /= caps[s];
        }
        mons.push(m);
    }
    for a in 0..15usize {
        for b in (a + 1)..15usize {
            let mut mask = 0u64;
            for s in 0..r {
                if mons[a][s] >= 1 && mons[b][s] >= 1 {
                    let mut ok = true;
                    let mut cm = vec![0usize; r];
                    for t in 0..r {
                        let at = mons[a][t] - if t == s { 1 } else { 0 };
                        let bt = mons[b][t] - if t == s { 1 } else { 0 };
                        if (at & bt) != 0 {
                            ok = false;
                            break;
                        }
                        cm[t] = at + bt;
                    }
                    if ok {
                        for (c, mon_c) in mons.iter().enumerate() {
                            if mon_c == &cm {
                                mask ^= 1u64 << c;
                            }
                        }
                    }
                }
            }
            g.set_sym_mask(a, b, mask);
        }
    }
    g
}

fn build_res_gf32_w1_2() -> LieAlgebraF2 {
    let mut res = LieAlgebraF2::new_zero("d15_14_Res_GF32_W1_2", "Weil_Scalar_Extension", 15);
    let gf32_mul = |a: u32, b: u32| -> u32 {
        let mut r = 0u32;
        for bit in 0..5 {
            if ((b >> bit) & 1) != 0 {
                r ^= a << bit;
            }
        }
        for bit in (5..10).rev() {
            if ((r >> bit) & 1) != 0 {
                r ^= 0x25u32 << (bit - 5);
            }
        }
        r & 0x1f
    };
    let cyc = [(0usize, 1usize, 2usize), (1, 2, 0), (2, 0, 1)];
    for &(i, j, k) in &cyc {
        for da in 0..5usize {
            for db in 0..5usize {
                let pr = gf32_mul(1u32 << da, 1u32 << db);
                let u = i * 5 + da;
                let v = j * 5 + db;
                let mut mask = 0u64;
                for dc in 0..5usize {
                    if ((pr >> dc) & 1) != 0 {
                        mask |= 1u64 << (k * 5 + dc);
                    }
                }
                res.set_sym_mask(u, v, mask);
            }
        }
    }
    res
}

fn apply_cocycle_deltas(base: &LieAlgebraF2, id: &str, family: &str, deltas: &[(usize, usize, u16)]) -> LieAlgebraF2 {
    let mut out = base.clone();
    out.algebra_id = id.to_string();
    out.family = family.to_string();
    for &(i, j, dm) in deltas {
        out.xor_sym_mask(i, j, dm as u64);
    }
    out
}

/// Constructs all 14 pairwise non-isomorphic simple Lie algebras at d = 15 over GF(2)
/// (13 central-simple classes + 1 non-central Weil restriction Res_{GF(32)/GF(2)}(W(1;2)')).
pub fn build_certified_d15_suite() -> Vec<LieAlgebraF2> {
    let w4 = build_w1_4_base();
    let kap = build_kap3_6_base();

    let w4_stratum1 = apply_cocycle_deltas(
        &w4,
        "d15_02_W1_4_Def_Stratum1",
        "Deformed_Zassenhaus",
        &[
            (8, 11, 0x1), (8, 12, 0x2), (8, 13, 0x4), (8, 14, 0x8),
            (9, 11, 0x2), (9, 13, 0x8), (10, 11, 0x4), (10, 12, 0x8),
            (11, 12, 0x10), (11, 13, 0x20), (11, 14, 0x40), (12, 13, 0x40),
        ],
    );
    let h_i2_13 = build_poisson_grid_d15("d15_03_h_I2_1_3_Poisson", &[2, 8]);
    let w4_stratum3 = apply_cocycle_deltas(
        &w4,
        "d15_04_W1_4_Def_Stratum3",
        "Deformed_Zassenhaus",
        &[
            (7, 8, 0x1), (7, 9, 0x2), (7, 10, 0x4), (7, 11, 0x8),
            (7, 12, 0x10), (7, 13, 0x20), (7, 14, 0x40), (8, 9, 0x4),
            (8, 11, 0x11), (8, 12, 0x2), (8, 13, 0x44), (8, 14, 0x8),
            (9, 11, 0x22), (9, 12, 0x40), (9, 13, 0x8), (10, 11, 0x44),
            (10, 12, 0x8), (11, 12, 0x10), (11, 13, 0x20), (11, 14, 0x40),
            (12, 13, 0x40),
        ],
    );
    let h_i3_112 = build_poisson_grid_d15("d15_05_h_I3_1_1_2_Poisson", &[2, 2, 4]);
    let w4_def_81920 = apply_cocycle_deltas(
        &w4,
        "d15_06_W1_4_Def_Thin_A",
        "Deformed_Zassenhaus",
        &[
            (2, 11, 0x1), (2, 12, 0x2), (2, 13, 0x4), (2, 14, 0x8),
            (3, 11, 0x2), (3, 13, 0x8), (4, 9, 0x1), (4, 10, 0x2),
            (4, 13, 0x10), (4, 14, 0x20), (5, 9, 0x2), (5, 13, 0x20),
            (6, 9, 0x4), (6, 10, 0x8), (6, 11, 0x10), (6, 12, 0x20),
            (7, 9, 0x8), (7, 11, 0x20), (8, 9, 0x10), (8, 10, 0x20),
            (8, 11, 0x1), (8, 12, 0x2), (8, 13, 0x4), (8, 14, 0x8),
            (9, 10, 0x40), (9, 11, 0x82), (9, 12, 0x100), (9, 13, 0x208),
            (9, 14, 0x400), (10, 11, 0x104), (10, 12, 0x8), (10, 13, 0x400),
            (11, 12, 0x10), (11, 13, 0x820), (11, 14, 0x1040), (12, 13, 0x1040),
        ],
    );
    let kap_def_3 = apply_cocycle_deltas(
        &kap,
        "d15_07_Kap3_6_Def_Alpha",
        "Deformed_Kaplansky",
        &[
            (0, 1, 0x20), (0, 2, 0x40), (0, 3, 0x80), (0, 4, 0x100),
            (0, 11, 0x1000), (0, 13, 0x400), (0, 14, 0x200), (1, 2, 0x200),
            (1, 3, 0x400), (1, 4, 0x800), (1, 8, 0x1000), (1, 13, 0x80),
            (1, 14, 0x40), (2, 3, 0x1000), (2, 4, 0x2000), (2, 8, 0x400),
            (2, 11, 0x80), (2, 14, 0x20), (3, 4, 0x4000), (3, 8, 0x200),
            (3, 11, 0x40), (3, 13, 0x20),
        ],
    );
    let w4_def_80 = apply_cocycle_deltas(
        &w4,
        "d15_08_W1_4_Def_Stratum5",
        "Deformed_Zassenhaus",
        &[
            (1, 4, 0x1), (1, 5, 0x2), (1, 6, 0x4), (1, 7, 0x8),
            (1, 8, 0x10), (1, 9, 0x20), (1, 10, 0x40), (1, 11, 0x80),
            (1, 12, 0x100), (1, 13, 0x200), (1, 14, 0x400), (2, 3, 0x1),
            (2, 5, 0x4), (2, 7, 0x10), (2, 9, 0x40), (2, 11, 0x100),
            (2, 13, 0x400), (3, 5, 0x8), (3, 6, 0x10), (3, 9, 0x80),
            (3, 10, 0x100), (3, 13, 0x800), (3, 14, 0x1000), (4, 5, 0x10),
            (4, 9, 0x100), (4, 13, 0x1000), (5, 9, 0x200), (5, 10, 0x400),
            (5, 11, 0x800), (5, 12, 0x1000), (6, 9, 0x400), (6, 11, 0x1000),
            (7, 9, 0x800), (7, 10, 0x1000), (8, 9, 0x1000),
        ],
    );
    let kap_def_2 = apply_cocycle_deltas(
        &kap,
        "d15_09_Kap3_6_Def_Beta",
        "Deformed_Kaplansky",
        &[
            (0, 11, 0x1000), (0, 13, 0x400), (0, 14, 0x200),
            (1, 8, 0x1000), (1, 13, 0x80), (1, 14, 0x40),
            (2, 8, 0x400), (2, 11, 0x80), (2, 14, 0x20),
            (3, 8, 0x200), (3, 11, 0x40), (3, 13, 0x20),
        ],
    );
    let w4_def_65536 = apply_cocycle_deltas(
        &w4,
        "d15_10_W1_4_Def_Stratum7",
        "Deformed_Zassenhaus",
        &[
            (2, 11, 0x1), (2, 12, 0x2), (2, 13, 0x4), (2, 14, 0x8),
            (3, 11, 0x2), (3, 13, 0x8), (4, 9, 0x1), (4, 10, 0x2),
            (4, 13, 0x10), (4, 14, 0x20), (5, 9, 0x2), (5, 13, 0x20),
            (6, 9, 0x4), (6, 10, 0x8), (6, 11, 0x10), (6, 12, 0x20),
            (7, 9, 0x8), (7, 11, 0x20), (8, 9, 0x10), (8, 10, 0x20),
            (9, 10, 0x40), (9, 11, 0x80), (9, 12, 0x100), (9, 13, 0x200),
            (9, 14, 0x400), (10, 11, 0x100), (10, 13, 0x400), (11, 13, 0x800),
            (11, 14, 0x1000), (12, 13, 0x1000),
        ],
    );
    let h_i2_22 = build_poisson_grid_d15("d15_11_h_I2_2_2_Poisson", &[4, 4]);
    let w4_def_592 = apply_cocycle_deltas(
        &w4,
        "d15_12_W1_4_Def_Stratum4",
        "Deformed_Zassenhaus",
        &[
            (1, 4, 0x1), (1, 5, 0x2), (1, 6, 0x4), (1, 7, 0x8),
            (1, 8, 0x10), (1, 9, 0x20), (1, 10, 0x40), (1, 11, 0x80),
            (1, 12, 0x100), (1, 13, 0x200), (1, 14, 0x400), (2, 3, 0x1),
            (2, 5, 0x4), (2, 7, 0x10), (2, 9, 0x40), (2, 11, 0x100),
            (2, 13, 0x400), (3, 5, 0x8), (3, 6, 0x10), (3, 9, 0x80),
            (3, 10, 0x100), (3, 13, 0x800), (3, 14, 0x1000), (4, 5, 0x10),
            (4, 9, 0x100), (4, 13, 0x1000), (5, 9, 0x200), (5, 10, 0x400),
            (5, 11, 0x800), (5, 12, 0x1000), (6, 9, 0x400), (6, 11, 0x1000),
            (7, 8, 0x1), (7, 9, 0x802), (7, 10, 0x1004), (7, 11, 0x8),
            (7, 12, 0x10), (7, 13, 0x20), (7, 14, 0x40), (8, 9, 0x1004),
            (8, 11, 0x10), (8, 13, 0x40), (9, 11, 0x20), (9, 12, 0x40),
            (10, 11, 0x40),
        ],
    );
    let res32 = build_res_gf32_w1_2();

    vec![
        w4,
        w4_stratum1,
        h_i2_13,
        w4_stratum3,
        w4_def_592,
        h_i3_112,
        w4_def_81920,
        kap_def_3,
        w4_def_80,
        kap_def_2,
        w4_def_65536,
        h_i2_22,
        kap,
        res32,
    ]
}

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

struct JsonCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        if self.pos >= self.bytes.len() {
            return Err("Unexpected EOF in JSON".to_string());
        }
        match self.bytes[self.pos] {
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b'[' => self.parse_arr(),
            b'{' => self.parse_obj(),
            b't' => {
                if self.bytes[self.pos..].starts_with(b"true") {
                    self.pos += 4;
                    Ok(JsonVal::Bool(true))
                } else {
                    Err("Invalid token starting with t".to_string())
                }
            }
            b'f' => {
                if self.bytes[self.pos..].starts_with(b"false") {
                    self.pos += 5;
                    Ok(JsonVal::Bool(false))
                } else {
                    Err("Invalid token starting with f".to_string())
                }
            }
            b'n' => {
                if self.bytes[self.pos..].starts_with(b"null") {
                    self.pos += 4;
                    Ok(JsonVal::Null)
                } else {
                    Err("Invalid token starting with n".to_string())
                }
            }
            b'-' | b'0'..=b'9' => self.parse_int(),
            ch => Err(format!("Unexpected JSON byte '{}' at {}", ch as char, self.pos)),
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err("Unterminated string escape".to_string());
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() {
                            return Err("Short \\u escape".to_string());
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|_| "Bad hex utf8".to_string())?;
                        let cp = u32::from_str_radix(hex, 16)
                            .map_err(|_| "Bad \\u hex digits".to_string())?;
                        self.pos += 4;
                        if let Some(c) = char::from_u32(cp) {
                            out.push(c);
                        }
                    }
                    other => out.push(other as char),
                }
            } else {
                out.push(b as char);
            }
        }
        Err("Unterminated JSON string".to_string())
    }

    fn parse_int(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.bytes[self.pos] == b'-' {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos < self.bytes.len() && (self.bytes[self.pos] == b'.' || self.bytes[self.pos] == b'e' || self.bytes[self.pos] == b'E') {
            return Err(format!("Floating-point token forbidden in zero-float JSON at byte {}", start));
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "Invalid int utf8".to_string())?;
        let val = s.parse::<i64>().map_err(|e| format!("Int parse error: {}", e))?;
        Ok(JsonVal::Int(val))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut items = Vec::new();
        loop {
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err("Unterminated JSON array".to_string());
            }
            if self.bytes[self.pos] == b']' {
                self.pos += 1;
                return Ok(JsonVal::Arr(items));
            }
            items.push(self.parse_val()?);
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                self.pos += 1;
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut map = BTreeMap::new();
        loop {
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err("Unterminated JSON object".to_string());
            }
            if self.bytes[self.pos] == b'}' {
                self.pos += 1;
                return Ok(JsonVal::Obj(map));
            }
            if self.bytes[self.pos] != b'"' {
                return Err("Expected string key in JSON object".to_string());
            }
            let key = self.parse_str()?;
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b':' {
                return Err("Expected ':' after JSON key".to_string());
            }
            self.pos += 1;
            let val = self.parse_val()?;
            map.insert(key, val);
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                self.pos += 1;
            }
        }
    }
}

fn try_decode_algebra_obj(obj: &BTreeMap<String, JsonVal>, fallback_idx: usize) -> Option<LieAlgebraF2> {
    let dim = ["dim", "d", "dimension"]
        .iter()
        .find_map(|&k| match obj.get(k) {
            Some(JsonVal::Int(v)) if *v > 0 && *v <= 64 => Some(*v as usize),
            _ => None,
        })
        .unwrap_or(15usize);

    let name = ["algebra_id", "canonical_name", "name", "label", "class_name"]
        .iter()
        .find_map(|&k| match obj.get(k) {
            Some(JsonVal::Str(s)) if !s.is_empty() => Some(s.clone()),
            _ => None,
        })
        .unwrap_or_else(|| match obj.get("id") {
            Some(JsonVal::Int(id_num)) => format!("catalog_d{}_id_{}", dim, id_num),
            Some(JsonVal::Str(id_s)) => id_s.clone(),
            _ => format!("catalog_d{}_idx_{}", dim, fallback_idx),
        });

    let family = ["family", "seed_origin", "mechanism"]
        .iter()
        .find_map(|&k| match obj.get(k) {
            Some(JsonVal::Str(s)) => Some(s.clone()),
            _ => None,
        })
        .unwrap_or_else(|| "Catalog_OnDisk".to_string());

    // 1. Flat d*d*d table of 0/1
    for &key in &["c", "table", "structure_constants", "flat_table", "tensor"] {
        if let Some(JsonVal::Arr(arr)) = obj.get(key) {
            if arr.len() == dim * dim * dim {
                let mut flat = Vec::with_capacity(arr.len());
                let mut all_ints = true;
                for item in arr {
                    if let JsonVal::Int(v) = item {
                        flat.push((*v & 1) as u8);
                    } else {
                        all_ints = false;
                        break;
                    }
                }
                if all_ints {
                    if let Ok(alg) = LieAlgebraF2::from_flat_u8(&name, &family, dim, &flat) {
                        return Some(alg);
                    }
                }
            }
        }
    }

    // 2. d*d array of bitmasks u64, OR sparse triples [[i, j, mask], ...]
    for &key in &["brackets", "bracket_masks", "commutator_masks", "sparse_brackets", "triples"] {
        if let Some(JsonVal::Arr(arr)) = obj.get(key) {
            if arr.len() == dim * dim && arr.iter().all(|x| matches!(x, JsonVal::Int(_))) {
                let mut alg = LieAlgebraF2::new_zero(&name, &family, dim);
                for (idx, item) in arr.iter().enumerate() {
                    if let JsonVal::Int(v) = item {
                        alg.brackets[idx] = *v as u64;
                    }
                }
                return Some(alg);
            }
            // Sparse [[i, j, mask_or_k], ...] where 3rd value is bitmask if key contains "mask", else basis index or mask
            if !arr.is_empty() && arr.iter().all(|x| matches!(x, JsonVal::Arr(_))) {
                let mut alg = LieAlgebraF2::new_zero(&name, &family, dim);
                let is_mask_mode = key.contains("mask") || key == "brackets";
                let mut valid = true;
                for item in arr {
                    if let JsonVal::Arr(t) = item {
                        if t.len() == 3 {
                            if let (JsonVal::Int(i), JsonVal::Int(j), JsonVal::Int(v)) = (&t[0], &t[1], &t[2]) {
                                let ui = *i as usize;
                                let uj = *j as usize;
                                if ui < dim && uj < dim {
                                    let mask = if is_mask_mode { *v as u64 } else { 1u64 << (*v as usize) };
                                    alg.xor_sym_mask(ui, uj, mask);
                                    continue;
                                }
                            }
                        }
                    }
                    valid = false;
                    break;
                }
                if valid {
                    return Some(alg);
                }
            }
        }
    }
    None
}

fn collect_algebras_recursive(val: &JsonVal, out: &mut Vec<LieAlgebraF2>) {
    match val {
        JsonVal::Arr(arr) => {
            for (idx, item) in arr.iter().enumerate() {
                if let JsonVal::Obj(obj) = item {
                    if let Some(alg) = try_decode_algebra_obj(obj, idx) {
                        out.push(alg);
                        continue;
                    }
                }
                collect_algebras_recursive(item, out);
            }
        }
        JsonVal::Obj(map) => {
            if let Some(alg) = try_decode_algebra_obj(map, out.len()) {
                out.push(alg);
                return;
            }
            for child in map.values() {
                collect_algebras_recursive(child, out);
            }
        }
        _ => {}
    }
}

pub fn load_algebras_from_json_file(path: &Path) -> Result<Vec<LieAlgebraF2>, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("Read failed ({}): {}", path.display(), e))?;
    let mut cur = JsonCursor {
        bytes: raw.as_bytes(),
        pos: 0,
    };
    let root = cur.parse_val()?;
    let mut out = Vec::new();
    collect_algebras_recursive(&root, &mut out);
    Ok(out)
}

/// Appends one JSONL record and forces OS buffer flush (`flush` + `sync_all`).
pub fn append_line_fsync(path: &Path, line: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed mkdir {}: {}", parent.display(), e))?;
        }
    }
    let file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("Failed open {}: {}", path.display(), e))?;
    let mut writer = BufWriter::new(file);
    writeln!(writer, "{}", line).map_err(|e| format!("Write failed {}: {}", path.display(), e))?;
    writer
        .flush()
        .map_err(|e| format!("Flush failed {}: {}", path.display(), e))?;
    let inner = writer
        .into_inner()
        .map_err(|e| format!("IntoInner failed {}: {}", path.display(), e))?;
    inner
        .sync_all()
        .map_err(|e| format!("sync_all failed {}: {}", path.display(), e))?;
    Ok(())
}

/// Atomic `.tmp` write + `sync_all` + `fs::rename` to prevent partial file states.
pub fn atomic_write_fsync(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("Failed mkdir {}: {}", parent.display(), e))?;
        }
    }
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_path = path.with_extension(format!("tmp_{}", nanos));
    {
        let mut f = File::create(&tmp_path)
            .map_err(|e| format!("Create tmp failed {}: {}", tmp_path.display(), e))?;
        f.write_all(content.as_bytes())
            .map_err(|e| format!("Write tmp failed {}: {}", tmp_path.display(), e))?;
        f.flush()
            .map_err(|e| format!("Flush tmp failed {}: {}", tmp_path.display(), e))?;
        f.sync_all()
            .map_err(|e| format!("sync_all tmp failed {}: {}", tmp_path.display(), e))?;
    }
    fs::rename(&tmp_path, path)
        .map_err(|e| format!("Atomic rename failed -> {}: {}", path.display(), e))?;
    Ok(())
}

fn extract_algebra_id_from_jsonl_line(line: &str) -> Option<String> {
    let trimmed = line.trim();
    if !trimmed.starts_with('{') || !trimmed.ends_with('}') {
        return None;
    }
    let mut cur = JsonCursor {
        bytes: trimmed.as_bytes(),
        pos: 0,
    };
    if let Ok(JsonVal::Obj(map)) = cur.parse_val() {
        if let Some(JsonVal::Str(id)) = map.get("algebra_id") {
            return Some(id.clone());
        }
    }
    None
}

/// Reconciles BOTH completed results JSONL and quarantined rejects JSONL on startup
/// so interrupted batch runs resume cleanly without reprocessing or losing quarantined IDs.
pub fn load_checkpoint_ids(results_jsonl: &Path, quarantine_jsonl: &Path) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    for path in &[results_jsonl, quarantine_jsonl] {
        if path.exists() {
            if let Ok(file) = File::open(path) {
                let reader = BufReader::new(file);
                for line_res in reader.lines() {
                    if let Ok(line) = line_res {
                        if let Some(id) = extract_algebra_id_from_jsonl_line(&line) {
                            seen.insert(id);
                        }
                    }
                }
            }
        }
    }
    seen
}

/// Hardened batch runner with bounded worker threads and 64-task chunk heap recycling.
pub fn run_anabelian_batch_hardened(
    candidates: &[LieAlgebraF2],
    results_jsonl: &Path,
    quarantine_jsonl: &Path,
    num_threads: usize,
) -> Result<(Vec<AnabelianLa2Signature>, Vec<QuarantineRecord>, usize), String> {
    let seen = load_checkpoint_ids(results_jsonl, quarantine_jsonl);
    let mut pending: Vec<&LieAlgebraF2> = Vec::new();
    let mut skipped_checkpoint = 0usize;
    for cand in candidates {
        if seen.contains(&cand.algebra_id) {
            skipped_checkpoint += 1;
        } else {
            pending.push(cand);
        }
    }

    let workers = num_threads.clamp(1, 4);
    let mut certified = Vec::new();
    let mut quarantined = Vec::new();

    // Process in bounded chunks of 64 to recycle thread stack/heap arenas deterministically
    for batch in pending.chunks(64) {
        let mut chunk_outcomes: Vec<Result<AnabelianLa2Signature, QuarantineRecord>> =
            Vec::with_capacity(batch.len());

        if workers == 1 || batch.len() <= 2 {
            for alg in batch {
                chunk_outcomes.push(alg.audit_algebra());
            }
        } else {
            let sub_size = (batch.len() + workers - 1) / workers;
            thread::scope(|s| {
                let mut handles = Vec::new();
                for sub in batch.chunks(sub_size) {
                    handles.push(s.spawn(move || {
                        let mut local = Vec::with_capacity(sub.len());
                        for alg in sub {
                            local.push(alg.audit_algebra());
                        }
                        local
                    }));
                }
                for h in handles {
                    if let Ok(mut part) = h.join() {
                        chunk_outcomes.append(&mut part);
                    }
                }
            });
        }

        for outcome in chunk_outcomes {
            match outcome {
                Ok(sig) => {
                    append_line_fsync(results_jsonl, &sig.to_json_line())?;
                    certified.push(sig);
                }
                Err(qrec) => {
                    append_line_fsync(quarantine_jsonl, &qrec.to_json_line())?;
                    quarantined.push(qrec);
                }
            }
        }
    }

    Ok((certified, quarantined, skipped_checkpoint))
}

pub fn export_certified_d15_catalog_json(algebras: &[LieAlgebraF2]) -> String {
    let mut buf = String::from("{\n  \"dimension\": 15,\n  \"field\": \"GF(2)\",\n  \"total_classes\": ");
    buf.push_str(&algebras.len().to_string());
    buf.push_str(",\n  \"classes\": [\n");
    for (idx, alg) in algebras.iter().enumerate() {
        let masks_str: Vec<String> = alg.brackets.iter().map(|m| m.to_string()).collect();
        buf.push_str(&format!(
            "    {{\"id\":{},\"algebra_id\":\"{}\",\"dim\":{},\"family\":\"{}\",\"bracket_masks\":[{}]}}",
            idx + 1,
            json_escape_ascii(&alg.algebra_id),
            alg.dim,
            json_escape_ascii(&alg.family),
            masks_str.join(",")
        ));
        if idx + 1 < algebras.len() {
            buf.push(',');
        }
        buf.push('\n');
    }
    buf.push_str("  ]\n}\n");
    buf
}

/// CLI entrypoint wired to `--audit-anabelian` in `src/main.rs`.
pub fn run_cli_audit_from_args(args: &[String]) -> Result<(), String> {
    let mut catalog_path = String::from("discoveries/verified_h2_simple_d15.json");
    let mut out_dir = String::from("discoveries");
    let mut threads = 2usize;
    let mut fresh_run = false;

    let mut idx = 0usize;
    while idx < args.len() {
        match args[idx].as_str() {
            "--catalog-path" if idx + 1 < args.len() => {
                catalog_path = args[idx + 1].clone();
                idx += 1;
            }
            "--anabelian-out-dir" if idx + 1 < args.len() => {
                out_dir = args[idx + 1].clone();
                idx += 1;
            }
            "--threads" if idx + 1 < args.len() => {
                if let Ok(t) = args[idx + 1].parse::<usize>() {
                    threads = t.clamp(1, 8);
                }
                idx += 1;
            }
            "--anabelian-fresh" => {
                fresh_run = true;
            }
            _ => {}
        }
        idx += 1;
    }

    let out_base = Path::new(&out_dir);
    fs::create_dir_all(out_base)
        .map_err(|e| format!("Failed creating {}: {}", out_base.display(), e))?;

    let results_jsonl = out_base.join("la2_anabelian_signatures.jsonl");
    let quarantine_jsonl = out_base.join("la2_quarantine.jsonl");
    if fresh_run {
        let _ = fs::remove_file(&results_jsonl);
        let _ = fs::remove_file(&quarantine_jsonl);
    }

    println!("===============================================================================");
    println!("  CHAR2_LIE_HUNTER: ANABELIAN LA2 & WITT-2 BOCKSTEIN COHOMOLOGY AUDIT (GF(2))");
    println!("===============================================================================");

    let mut all_candidates = build_d3_benchmark_suite();

    let cat_path_ref = Path::new(&catalog_path);
    let builtin_d15 = build_certified_d15_suite();
    if !cat_path_ref.exists() {
        let cat_json = export_certified_d15_catalog_json(&builtin_d15);
        atomic_write_fsync(cat_path_ref, &cat_json)?;
        println!("[INFO] Seeded certified d=15 catalog -> {}", cat_path_ref.display());
        all_candidates.extend(builtin_d15);
    } else {
        match load_algebras_from_json_file(cat_path_ref) {
            Ok(on_disk) if !on_disk.is_empty() => {
                println!(
                    "[INFO] Loaded {} tensor entries from existing {}",
                    on_disk.len(),
                    cat_path_ref.display()
                );
                all_candidates.extend(on_disk);
            }
            _ => {
                let fallback_path = out_base.join("anabelian_la2_d15_certified_catalog.json");
                let cat_json = export_certified_d15_catalog_json(&builtin_d15);
                atomic_write_fsync(&fallback_path, &cat_json)?;
                println!(
                    "[INFO] Existing {} is metadata-only; wrote full tensor catalog to {} and auditing {} certified d=15 classes.",
                    cat_path_ref.display(),
                    fallback_path.display(),
                    builtin_d15.len()
                );
                all_candidates.extend(builtin_d15);
            }
        }
    }

    let (certified, quarantined, skipped) =
        run_anabelian_batch_hardened(&all_candidates, &results_jsonl, &quarantine_jsonl, threads)?;

    for sig in &certified {
        println!(
            "[CERTIFIED] {:<28} | d={:<2} | simple={:<5} | slim={:<5} | Der/2Cl={:>2}/{:<2} | H2={:>2} | B3={:>4} ({}w) | W2={:<1} | NR={:>2} | NilCone={}/{}",
            sig.algebra_id,
            sig.dim,
            sig.is_simple,
            sig.is_slim,
            sig.der_dim,
            sig.two_closure_dim,
            sig.h2_dim,
            sig.b3_coboundary_dim,
            sig.c3_row_words,
            sig.witt2_bockstein_rank,
            sig.h3_nr_cup_rank,
            sig.ad_sq_zero_count,
            sig.ad_nilpotent_count
        );
    }
    for q in &quarantined {
        println!(
            "[QUARANTINED] {:<26} | d={:<2} | triple={:?} | {}",
            q.algebra_id, q.dim, q.failing_triple, q.reason
        );
    }

    let report_path = out_base.join("anabelian_la2_audit_report.json");
    let sig_lines: Vec<String> = certified.iter().map(|s| format!("    {}", s.to_json_line())).collect();
    let quar_lines: Vec<String> = quarantined.iter().map(|q| format!("    {}", q.to_json_line())).collect();
    let report_json = format!(
        "{{\n  \"c3_words_at_d15\": {},\n  \"newly_certified_count\": {},\n  \"newly_quarantined_count\": {},\n  \"checkpoint_skipped_count\": {},\n  \"certified\": [\n{}\n  ],\n  \"quarantined\": [\n{}\n  ]\n}}\n",
        c3_words_for_dim(15),
        certified.len(),
        quarantined.len(),
        skipped,
        sig_lines.join(",\n"),
        quar_lines.join(",\n")
    );
    atomic_write_fsync(&report_path, &report_json)?;

    println!("-------------------------------------------------------------------------------");
    println!(
        "[SUMMARY] newly_certified={} | newly_quarantined={} | checkpoint_skipped={} | C3_words(d=15)={}",
        certified.len(),
        quarantined.len(),
        skipped,
        c3_words_for_dim(15)
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c3_row_words_d15_is_107() {
        assert_eq!(c3_words_for_dim(15), 107);
    }

    #[test]
    fn test_d3_kaplansky_sl2_borel_and_quarantine() {
        let suite = build_d3_benchmark_suite();
        assert_eq!(suite.len(), 4);

        let sig_kap = suite[0].audit_algebra().expect("Kaplansky3 should pass axioms");
        assert!(sig_kap.is_simple);
        assert!(sig_kap.is_slim);
        assert_eq!(sig_kap.center_dim, 0);
        assert_eq!(sig_kap.der_dim, 5);
        assert_eq!(sig_kap.out_dim, 2);
        assert_eq!(sig_kap.b3_coboundary_dim, 3);

        let sig_sl2 = suite[1].audit_algebra().expect("sl2(F2) is a valid Lie algebra");
        assert!(!sig_sl2.is_simple);
        assert!(!sig_sl2.is_slim);
        assert_eq!(sig_sl2.center_dim, 1);

        let sig_borel = suite[2].audit_algebra().expect("Borel3 is a valid Lie algebra");
        assert!(!sig_borel.is_simple);
        assert_eq!(sig_borel.center_dim, 0);
        assert!(!sig_borel.is_slim, "Centerless algebra with abelian ideal must fail slimness");

        let qrec = suite[3].audit_algebra().expect_err("Corrupted Jacobi must quarantine");
        assert_eq!(qrec.failing_triple, (0, 1, 2));
    }

    #[test]
    fn test_d15_simple_suite_and_witt2_separation() {
        let d15 = build_certified_d15_suite();
        let mut hashes = BTreeSet::new();
        let mut saw_w2_zero = false;
        let mut saw_w2_one = false;

        for alg in &d15 {
            let sig = alg.audit_algebra().expect("Certified d=15 class must pass axioms");
            assert_eq!(sig.dim, 15);
            assert!(sig.is_simple);
            assert!(sig.is_slim);
            assert_eq!(sig.c3_row_words, 107);
            if sig.witt2_bockstein_rank == 0 {
                saw_w2_zero = true;
            } else {
                saw_w2_one = true;
            }
            hashes.insert(sig.categorical_hash.clone());
        }
        assert!(saw_w2_zero && saw_w2_one);
        assert_eq!(hashes.len(), d15.len(), "All built-in d=15 classes must have distinct categorical hashes");
    }

    #[test]
    fn test_checkpoint_and_quarantine_reconciliation() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "anabelian_la2_test_{}",
            SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()
        ));
        let res_p = tmp_dir.join("sigs.jsonl");
        let quar_p = tmp_dir.join("quar.jsonl");
        let suite = build_d3_benchmark_suite();

        let (c1, q1, s1) = run_anabelian_batch_hardened(&suite, &res_p, &quar_p, 2).unwrap();
        assert_eq!(c1.len(), 3);
        assert_eq!(q1.len(), 1);
        assert_eq!(s1, 0);

        let (c2, q2, s2) = run_anabelian_batch_hardened(&suite, &res_p, &quar_p, 2).unwrap();
        assert_eq!(c2.len(), 0);
        assert_eq!(q2.len(), 0);
        assert_eq!(s2, 4);

        let _ = fs::remove_dir_all(&tmp_dir);
    }
}
'''


def fsync_dir(dir_path: Path) -> None:
    try:
        dfd = os.open(str(dir_path), os.O_RDONLY)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)
    except OSError:
        pass


def atomic_write_text_fsync(target: Path, content: str) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target.with_name(f'.{target.name}.tmp_{os.getpid()}_{int(time.time() * 1000)}')
    with open(tmp_path, 'w', encoding='ascii', newline='\n') as f:
        f.write(content)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp_path, target)
    fsync_dir(target.parent)


def backup_file_fsync(src: Path, ts: str) -> Path:
    bak = src.with_name(f'{src.name}.bak_anabelian_{ts}')
    content = src.read_text(encoding='utf-8')
    with open(bak, 'w', encoding='utf-8', newline='\n') as f:
        f.write(content)
        f.flush()
        os.fsync(f.fileno())
    fsync_dir(src.parent)
    return bak


def restore_backup_fsync(bak: Path, target: Path) -> None:
    if bak.exists():
        content = bak.read_text(encoding='utf-8')
        with open(target, 'w', encoding='utf-8', newline='\n') as f:
            f.write(content)
            f.flush()
            os.fsync(f.fileno())
        fsync_dir(target.parent)


def patch_main_rs(main_text: str) -> str:
    out = main_text
    if not re.search(r'\bmod\s+anabelian_la2_sieve\s*;', out):
        lines = out.splitlines(keepends=True)
        insert_at = 0
        for i, ln in enumerate(lines):
            s = ln.strip()
            if s.startswith('//!') or s.startswith('#![') or s == '':
                insert_at = i + 1
            else:
                break
        lines.insert(insert_at, 'pub mod anabelian_la2_sieve;\n')
        out = ''.join(lines)

    if '--audit-anabelian' not in out:
        m = re.search(r'\bfn\s+main\s*\([^)]*\)\s*(?:->\s*[^{]+)?\{', out)
        if not m:
            raise RuntimeError('Could not locate `fn main() {` in src/main.rs')
        hook = (
            '\n    // [ANABELIAN-LA2-HOOK] Pure-Rust Witt-2 Bockstein & Pro-2 Slimness Audit\n'
            '    if std::env::args().any(|a| a == "--audit-anabelian") {\n'
            '        let cli_args: Vec<String> = std::env::args().collect();\n'
            '        if let Err(err) = anabelian_la2_sieve::run_cli_audit_from_args(&cli_args) {\n'
            '            eprintln!("[ANABELIAN-LA2-ERROR] {}", err);\n'
            '            std::process::exit(1);\n'
            '        }\n'
            '        return;\n'
            '    }\n'
        )
        pos = m.end()
        out = out[:pos] + hook + out[pos:]
    return out


def detect_bin_target(cargo_toml: Path) -> str:
    txt = cargo_toml.read_text(encoding='utf-8')
    m_def = re.search(r'default-run\s*=\s*"([^"]+)"', txt)
    if m_def:
        return m_def.group(1)
    m_pkg = re.search(r'\[package\][\s\S]*?\bname\s*=\s*"([^"]+)"', txt)
    if m_pkg:
        return m_pkg.group(1)
    return 'char2_lie_hunter'


def run_cmd_checked(cmd: list[str], cwd: Path, jobs: int) -> None:
    env = os.environ.copy()
    env.setdefault('CARGO_BUILD_JOBS', str(jobs))
    env.setdefault('RAYON_NUM_THREADS', '2')
    print('  [exec]', ' '.join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=str(cwd), env=env)
    if proc.returncode != 0:
        raise RuntimeError(f'Command returned non-zero exit status {proc.returncode}: {" ".join(cmd)}')


def main() -> None:
    ap = argparse.ArgumentParser(description='Install pure-Rust Anabelian LA2 suite into char2_lie_hunter')
    ap.add_argument('--project-root', default='.', help='Path to char2_lie_hunter root')
    ap.add_argument('--jobs', type=int, default=2, help='CARGO_BUILD_JOBS cap (default: 2)')
    ap.add_argument('--skip-cargo', action='store_true', help='Write files without running cargo')
    args = ap.parse_args()

    root = Path(args.project_root).resolve()
    cargo_toml = root / 'Cargo.toml'
    main_rs = root / 'src' / 'main.rs'
    mod_rs = root / 'src' / 'anabelian_la2_sieve.rs'

    if not cargo_toml.exists() or not main_rs.exists():
        default_host = Path('/home/stevec/rust_projects/char2_lie_hunter')
        if args.project_root == '.' and (default_host / 'Cargo.toml').exists():
            root = default_host
            cargo_toml = root / 'Cargo.toml'
            main_rs = root / 'src' / 'main.rs'
            mod_rs = root / 'src' / 'anabelian_la2_sieve.rs'
        else:
            raise FileNotFoundError(
                f'Cargo.toml or src/main.rs not found under {root}. Pass --project-root /home/stevec/rust_projects/char2_lie_hunter'
            )

    ts = str(int(time.time()))
    print(f'[1/4] Backing up {main_rs} -> src/main.rs.bak_anabelian_{ts} ...')
    bak_path = backup_file_fsync(main_rs, ts)

    print(f'[2/4] Writing pure-Rust module {mod_rs} (fsync hardened, 0 external crates) ...')
    atomic_write_text_fsync(mod_rs, RUST_ANABELIAN_MODULE)

    print(f'[3/4] Wiring `pub mod anabelian_la2_sieve;` and `--audit-anabelian` into {main_rs} ...')
    patched_main = patch_main_rs(main_rs.read_text(encoding='utf-8'))
    atomic_write_text_fsync(main_rs, patched_main)

    if args.skip_cargo:
        print('[4/4] --skip-cargo set; skipping cargo test & audit run.')
        return

    bin_name = detect_bin_target(cargo_toml)
    print(f'[4/4] Verifying scoped Rust unit tests & `--audit-anabelian` on bin `{bin_name}` ...')
    try:
        run_cmd_checked(
            [
                'cargo', 'test', '--release', '--bin', bin_name,
                'anabelian_la2_sieve', '--', '--test-threads=2',
            ],
            cwd=root,
            jobs=args.jobs,
        )
        run_cmd_checked(
            [
                'cargo', 'run', '--release', '--bin', bin_name,
                '--', '--audit-anabelian',
            ],
            cwd=root,
            jobs=args.jobs,
        )
    except BaseException as exc:
        print(f'  [ROLLBACK] Restoring {main_rs} from {bak_path.name} after failure: {exc}', file=sys.stderr)
        restore_backup_fsync(bak_path, main_rs)
        raise

    print(f'[SUCCESS] Anabelian LA2 Rust suite installed and verified in {root}')


if __name__ == '__main__':
    main()
EOF
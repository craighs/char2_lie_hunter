#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 1 (Entries 1, 2-Khan, 7-Majid) -- Part B
# Pure `python3 << 'EOF'` chunk installer -- 100% of math/DB logic is pure Rust.
# Usage on stevec@steve-imac131 (/home/stevec/rust_projects/char2_lie_hunter):
#   bash stage18_chunk1b_adj_qrg.sh
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse
import hashlib
import os
import sys
from pathlib import Path

REL_TARGET = "src/future_adj_qrg_sieve.rs"
MODE = "append_part_b"
EXPECTED_FULL_SHA256 = "1e8299a0471f89f406cd4afe444e12a94ad1210607a4a9ab5d1e499c533618ee"

RUST_CHUNK = r'''    if j_sq != *j_op || j_op == &id {
        return Err(QuarantineError::IrreducibleQuadraticFieldExtension);
    }
    Ok((j_op.clone(), id.add_xor(j_op)?))
}

/// 10-bit Plucker exterior wedge mask `w ^ v` in `Lambda^2(GF(2)^5)` (`0 <=> w ^ v == 0`).
#[inline]
pub fn wedge5_plucker_mask(w: [u8; 5], v: [u8; 5]) -> u16 {
    let mut mask = 0u16;
    let mut bit = 0u32;
    for p in 0..5 {
        for q in (p + 1)..5 {
            if (((w[p] & v[q]) ^ (w[q] & v[p])) & 1) != 0 {
                mask |= 1u16 << bit;
            }
            bit += 1;
        }
    }
    mask
}

/// Tests `W in span{I_3, D^2}` via 5D exterior wedge `w(W) ^ v(D) == 0` over `GF(2)`.
pub fn is_persymmetric_in_span_i_d2(
    w_mat: &[[u8; 3]; 3],
    d_cert: &KhanPersymmetricCubeCert,
) -> bool {
    let (p, q, r, qp, s, rp) = (
        w_mat[0][0] & 1,
        w_mat[0][1] & 1,
        w_mat[0][2] & 1,
        w_mat[1][0] & 1,
        w_mat[1][1] & 1,
        w_mat[2][0] & 1,
    );
    if (w_mat[2][2] & 1) != p || (w_mat[1][2] & 1) != q || (w_mat[2][1] & 1) != qp {
        return false;
    }
    wedge5_plucker_mask([q, qp, r, rp, p ^ s], d_cert.v_vec5) == 0
}

/// Bitwise RREF Non-Derogatory Polynomial Centralizer Sieve over `GF(2)^{d^2}`.
#[derive(Clone, Debug)]
pub struct NonDerogatoryCentralizerSieve {
    pub dim: usize,
    pub flat_words: usize,
    pub min_poly_degree: usize,
    pub is_strictly_non_derogatory: bool,
    pub rref_rows: Vec<Vec<u64>>,
    pub pivot_cols: Vec<usize>,
}

impl NonDerogatoryCentralizerSieve {
    fn flatten_mat(m: &BitMat2048) -> Vec<u64> {
        let d = m.dim;
        let mut flat = vec![0u64; (d * d + 63) / 64];
        let w_cnt = m.words();
        for r in 0..d {
            m.rows[r].for_each_one(w_cnt, d, |c| {
                let idx = r * d + c;
                flat[idx >> 6] |= 1u64 << (idx & 63);
            });
        }
        flat
    }

    pub fn build(d_op: &BitMat2048, max_k: usize) -> Result<Self, QuarantineError> {
        let d = d_op.dim;
        let cap = max_k.min(d).max(1);
        let flat_words = (d * d + 63) / 64;
        let mut rref_rows: Vec<Vec<u64>> = Vec::new();
        let mut pivot_cols: Vec<usize> = Vec::new();
        let mut curr = BitMat2048::identity(d)?;

        for step in 0..cap {
            if step > 0 {
                curr = curr.mul(d_op)?;
            }
            let mut vec_flat = Self::flatten_mat(&curr);
            for (r_idx, &piv_col) in pivot_cols.iter().enumerate() {
                if ((vec_flat[piv_col >> 6] >> (piv_col & 63)) & 1) != 0 {
                    for w in 0..flat_words {
                        vec_flat[w] ^= rref_rows[r_idx][w];
                    }
                }
            }
            let new_piv = vec_flat.iter().enumerate().find_map(|(w_idx, &word)| {
                (word != 0).then(|| (w_idx << 6) + (word.trailing_zeros() as usize))
            });
            if let Some(p_col) = new_piv {
                for row in &mut rref_rows {
                    if ((row[p_col >> 6] >> (p_col & 63)) & 1) != 0 {
                        for w in 0..flat_words {
                            row[w] ^= vec_flat[w];
                        }
                    }
                }
                let pos = pivot_cols.partition_point(|&c| c < p_col);
                pivot_cols.insert(pos, p_col);
                rref_rows.insert(pos, vec_flat);
            } else {
                break;
            }
        }

        let min_poly_degree = rref_rows.len();
        Ok(Self {
            dim: d,
            flat_words,
            min_poly_degree,
            is_strictly_non_derogatory: min_poly_degree == d && cap == d,
            rref_rows,
            pivot_cols,
        })
    }

    pub fn in_polynomial_span(&self, y: &BitMat2048) -> Result<bool, QuarantineError> {
        if y.dim != self.dim {
            return Err(QuarantineError::DimensionMismatch { left: self.dim, right: y.dim });
        }
        let mut vec_flat = Self::flatten_mat(y);
        for (r_idx, &piv_col) in self.pivot_cols.iter().enumerate() {
            if ((vec_flat[piv_col >> 6] >> (piv_col & 63)) & 1) != 0 {
                for w in 0..self.flat_words {
                    vec_flat[w] ^= self.rref_rows[r_idx][w];
                }
            }
        }
        Ok(vec_flat.iter().all(|&w| w == 0))
    }
}

// ============================================================================
// ENTRY 7: SHAHN MAJID ([arXiv:2611.39915](https://arxiv.org/pdf/2611.39915), F2QRG)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitGraph {
    pub n: usize,
    pub adj: Vec<BitRow2048>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MajidQrgCertificate {
    pub n: usize,
    pub num_edges: usize,
    pub connected_components: usize,
    pub is_connected: bool,
    pub is_eulerian: bool,
    pub is_co_eulerian: bool,
    pub a_sq_is_zero: bool,
    pub a_sq_is_identity: bool,
    pub d_star: usize,
    pub d_full: usize,
    pub s_split: usize,
    pub laplacian_rank: usize,
    pub l_sq_is_zero: bool,
    pub jordan_size1_blocks: usize,
    pub edge_bicycle_dim: usize,
    pub is_flat_eulerian: bool,
    pub is_flat_co_eulerian: bool,
}

impl BitGraph {
    pub fn new(n: usize) -> Result<Self, QuarantineError> {
        if n < 2 || n > MAX_DIM {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: n,
                min_allowed: 2,
                max_allowed: MAX_DIM,
            });
        }
        Ok(Self { n, adj: vec![BitRow2048::zero(); n] })
    }

    #[inline]
    pub fn words(&self) -> usize {
        active_words(self.n)
    }

    #[inline]
    pub fn add_edge(&mut self, u: usize, v: usize) -> Result<(), QuarantineError> {
        if u >= self.n || v >= self.n {
            return Err(QuarantineError::IndexOutOfBounds { index: u.max(v), dim: self.n });
        }
        if u == v {
            return Err(QuarantineError::GraphSelfLoopDetected { vertex: u });
        }
        self.adj[u].set_bit(v);
        self.adj[v].set_bit(u);
        Ok(())
    }

    pub fn validate(&self) -> Result<(), QuarantineError> {
        if self.n < 2 || self.n > MAX_DIM || self.adj.len() != self.n {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: self.n,
                min_allowed: 2,
                max_allowed: MAX_DIM,
            });
        }
        for u in 0..self.n {
            if self.adj[u].has_stray_bits_above(self.n) {
                return Err(QuarantineError::GraphStrayBitsAboveOrder { vertex: u, n: self.n });
            }
            if self.adj[u].get_bit(u) != 0 {
                return Err(QuarantineError::GraphSelfLoopDetected { vertex: u });
            }
            for v in (u + 1)..self.n {
                if self.adj[u].get_bit(v) != self.adj[v].get_bit(u) {
                    return Err(QuarantineError::GraphAsymmetricAdjacency { u, v });
                }
            }
        }
        Ok(())
    }

    /// Even-order de Morgan complement `A_bar = J + I + A` (Majid Corollary 3.12).
    pub fn demorgan_complement(&self) -> Result<Self, QuarantineError> {
        let mut comp = Self::new(self.n)?;
        for u in 0..self.n {
            for v in (u + 1)..self.n {
                if self.adj[u].get_bit(v) == 0 {
                    comp.add_edge(u, v)?;
                }
            }
        }
        Ok(comp)
    }

    pub fn connected_components_count(&self) -> usize {
        let w_cnt = self.words();
        let mut visited = BitRow2048::zero();
        let mut components = 0usize;

        for start in 0..self.n {
            if visited.get_bit(start) == 1 {
                continue;
            }
            components += 1;
            visited.set_bit(start);
            let mut frontier = BitRow2048::zero();
            frontier.set_bit(start);

            while !frontier.is_zero_words(w_cnt) {
                let mut next_frontier = BitRow2048::zero();
                frontier.for_each_one(w_cnt, self.n, |u| {
                    for k in 0..w_cnt {
                        next_frontier.words[k] |= self.adj[u].words[k];
                    }
                });
                for k in 0..w_cnt {
                    frontier.words[k] = next_frontier.words[k] & !visited.words[k];
                    visited.words[k] |= frontier.words[k];
                }
            }
        }
        components
    }

    pub fn bare_laplacian_rank_and_sq_zero(&self) -> Result<(usize, bool), QuarantineError> {
        let w_cnt = self.words();
        let mut lap = BitMat2048 { dim: self.n, rows: self.adj.clone() };
        for u in 0..self.n {
            let deg_mod2 = (self.adj[u].popcnt_words(w_cnt) & 1) as u8;
            lap.rows[u].xor_bit(u, deg_mod2);
        }
        Ok((lap.rank_gf2(), lap.is_square_zero()))
    }

    #[inline]
    fn dsu_find16(parent: &mut [u16], mut x: u16) -> u16 {
        while parent[x as usize] != x {
            let p = parent[x as usize];
            parent[x as usize] = parent[p as usize];
            x = p;
        }
        x
    }

    #[inline]
    fn dsu_union16(parent: &mut [u16], a: u16, b: u16) {
        let (ra, rb) = (Self::dsu_find16(parent, a), Self::dsu_find16(parent, b));
        if ra != rb {
            if ra < rb {
                parent[rb as usize] = ra;
            } else {
                parent[ra as usize] = rb;
            }
        }
    }

    /// Zero-heap stack Disjoint Set Union fast path for `n <= 128` (`0` heap allocations!),
    /// computing `(d_star, d_full, s_split)` for `D_*(G)` and its double cover `D(G)`.
    fn compute_triangle_moduli_stack128(&self) -> (usize, usize, usize) {
        let mut edge_id = [u16::MAX; MAX_STACK_DSU_N * MAX_STACK_DSU_N];
        let mut num_edges = 0usize;
        let w_cnt = self.words();

        for u in 0..self.n {
            let mut row = self.adj[u];
            row.clear_prefix_inclusive(u);
            row.for_each_one(w_cnt, self.n, |v| {
                edge_id[u * MAX_STACK_DSU_N + v] = num_edges as u16;
                edge_id[v * MAX_STACK_DSU_N + u] = num_edges as u16;
                num_edges += 1;
            });
        }
        if num_edges == 0 {
            return (0, 0, 0);
        }

        let mut parent = [0u16; 2 * MAX_STACK_DSU_EDGES];
        let mut in_tri = [false; MAX_STACK_DSU_EDGES];
        let total_dir = 2 * num_edges;
        for (i, slot) in parent.iter_mut().take(total_dir).enumerate() {
            *slot = i as u16;
        }
        let dir = |tbl: &[u16; MAX_STACK_DSU_N * MAX_STACK_DSU_N], x: usize, y: usize| -> u16 {
            let eid = tbl[x * MAX_STACK_DSU_N + y];
            if x < y { 2 * eid } else { 2 * eid + 1 }
        };

        for u in 0..self.n {
            let mut v_row = self.adj[u];
            v_row.clear_prefix_inclusive(u);
            v_row.for_each_one(w_cnt, self.n, |v| {
                let mut w_row = BitRow2048::zero();
                for k in 0..w_cnt {
                    w_row.words[k] = self.adj[u].words[k] & self.adj[v].words[k];
                }
                w_row.clear_prefix_inclusive(v);
                w_row.for_each_one(w_cnt, self.n, |w| {
                    in_tri[edge_id[u * MAX_STACK_DSU_N + v] as usize] = true;
                    in_tri[edge_id[v * MAX_STACK_DSU_N + w] as usize] = true;
                    in_tri[edge_id[u * MAX_STACK_DSU_N + w] as usize] = true;
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, u, v), dir(&edge_id, v, w));
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, v, w), dir(&edge_id, w, u));
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, u, w), dir(&edge_id, w, v));
                    Self::dsu_union16(&mut parent[..total_dir], dir(&edge_id, w, v), dir(&edge_id, v, u));
                });
            });
        }

        let mut d_full = 0usize;
        for (e, &tri) in in_tri.iter().take(num_edges).enumerate() {
            if tri {
                for d_idx in [(2 * e) as u16, (2 * e + 1) as u16] {
                    if Self::dsu_find16(&mut parent[..total_dir], d_idx) == d_idx {
                        d_full += 1;
                    }
                }
            }
        }
        for (e, &tri) in in_tri.iter().take(num_edges).enumerate() {
            if tri {
                Self::dsu_union16(&mut parent[..total_dir], (2 * e) as u16, (2 * e + 1) as u16);
            }
        }
        let mut d_star = 0usize;
        for (e, &tri) in in_tri.iter().take(num_edges).enumerate() {
            if tri {
                for d_idx in [(2 * e) as u16, (2 * e + 1) as u16] {
                    if Self::dsu_find16(&mut parent[..total_dir], d_idx) == d_idx {
                        d_star += 1;
                    }
                }
            }
        }
        (d_star, d_full, d_full.saturating_sub(d_star))
    }

    pub fn compute_triangle_moduli(&self) -> (usize, usize, usize) {
        if self.n <= MAX_STACK_DSU_N {
            return self.compute_triangle_moduli_stack128();
        }
        let (n, w_cnt) = (self.n, self.words());
        let mut edge_id = vec![u32::MAX; n * n];
        let mut num_edges = 0usize;
        for u in 0..n {
            let mut row = self.adj[u];
            row.clear_prefix_inclusive(u);
            row.for_each_one(w_cnt, n, |v| {
                edge_id[u * n + v] = num_edges as u32;
                edge_id[v * n + u] = num_edges as u32;
                num_edges += 1;
            });
        }
        if num_edges == 0 {
            return (0, 0, 0);
        }
        let mut parent: Vec<u32> = (0..(2 * num_edges) as u32).collect();
        let mut in_tri = vec![false; num_edges];
        fn find32(p: &mut [u32], mut x: u32) -> u32 {
            while p[x as usize] != x {
                p[x as usize] = p[p[x as usize] as usize];
                x = p[x as usize];
            }
            x
        }
        fn union32(p: &mut [u32], a: u32, b: u32) {
            let (ra, rb) = (find32(p, a), find32(p, b));
            if ra != rb {
                if ra < rb { p[rb as usize] = ra; } else { p[ra as usize] = rb; }
            }
        }
        let dir32 = |tbl: &[u32], x: usize, y: usize| -> u32 {
            let eid = tbl[x * n + y];
            if x < y { 2 * eid } else { 2 * eid + 1 }
        };
        for u in 0..n {
            let mut v_row = self.adj[u];
            v_row.clear_prefix_inclusive(u);
            v_row.for_each_one(w_cnt, n, |v| {
                let mut w_row = BitRow2048::zero();
                for k in 0..w_cnt {
                    w_row.words[k] = self.adj[u].words[k] & self.adj[v].words[k];
                }
                w_row.clear_prefix_inclusive(v);
                w_row.for_each_one(w_cnt, n, |w| {
                    in_tri[edge_id[u * n + v] as usize] = true;
                    in_tri[edge_id[v * n + w] as usize] = true;
                    in_tri[edge_id[u * n + w] as usize] = true;
                    union32(&mut parent, dir32(&edge_id, u, v), dir32(&edge_id, v, w));
                    union32(&mut parent, dir32(&edge_id, v, w), dir32(&edge_id, w, u));
                    union32(&mut parent, dir32(&edge_id, u, w), dir32(&edge_id, w, v));
                    union32(&mut parent, dir32(&edge_id, w, v), dir32(&edge_id, v, u));
                });
            });
        }
        let mut d_full = 0usize;
        for (e, &tri) in in_tri.iter().enumerate() {
            if tri {
                for d_idx in [(2 * e) as u32, (2 * e + 1) as u32] {
                    if find32(&mut parent, d_idx) == d_idx {
                        d_full += 1;
                    }
                }
            }
        }
        for (e, &tri) in in_tri.iter().enumerate() {
            if tri {
                union32(&mut parent, (2 * e) as u32, (2 * e + 1) as u32);
            }
        }
        let mut d_star = 0usize;
        for (e, &tri) in in_tri.iter().enumerate() {
            if tri {
                for d_idx in [(2 * e) as u32, (2 * e + 1) as u32] {
                    if find32(&mut parent, d_idx) == d_idx {
                        d_star += 1;
                    }
                }
            }
        }
        (d_star, d_full, d_full.saturating_sub(d_star))
    }

    /// Majid Lemma 4.2 & Prop 4.3/4.4 exact co-Eulerian flatness & braid-relation parity sieve.
    pub fn check_lemma_4_2_co_eulerian_flatness(&self, is_co_eulerian: bool) -> bool {
        if !is_co_eulerian {
            return false;
        }
        let w_cnt = self.words();
        let r = self.adj[0].popcnt_words(w_cnt) as usize;
        if (1..self.n).any(|u| (self.adj[u].popcnt_words(w_cnt) as usize) != r) {
            return false;
        }
        if (r & 1) == 0 && r > 2 * (self.n / 4) {
            return false;
        }

        for x in 0..self.n {
            for b in 0..self.n {
                let mut nx_cap_nb = BitRow2048::zero();
                let mut cap_cnt = 0u32;
                for k in 0..w_cnt {
                    nx_cap_nb.words[k] = self.adj[x].words[k] & self.adj[b].words[k];
                    cap_cnt += nx_cap_nb.words[k].count_ones();
                }
                if cap_cnt <= 1 {
                    continue;
                }
                let mut ok = true;
                self.adj[x].for_each_one(w_cnt, self.n, |y| {
                    if !ok {
                        return;
                    }
                    self.adj[b].for_each_one(w_cnt, self.n, |c| {
                        if !ok {
                            return;
                        }
                        let a_xc = self.adj[x].get_bit(c) as u32;
                        let mut first_val: Option<u32> = None;
                        nx_cap_nb.for_each_one(w_cnt, self.n, |v| {
                            let delta_vy = u32::from(v == y);
                            let one_plus_delta_vc = u32::from(v != c);
                            let t_vyc = self.adj[v].triple_and_popcnt_words(
                                &self.adj[y],
                                &self.adj[c],
                                w_cnt,
                            ) & 1;
                            let val = (delta_vy ^ (one_plus_delta_vc & (t_vyc ^ a_xc))) & 1;
                            if let Some(exp) = first_val {
                                if val != exp {
                                    ok = false;
                                }
                            } else {
                                first_val = Some(val);
                            }
                        });
                    });
                });
                if !ok {
                    return false;
                }
            }
        }
        true
    }

    pub fn analyze(&self) -> Result<MajidQrgCertificate, QuarantineError> {
        self.validate()?;
        let w_cnt = self.words();
        let connected_components = self.connected_components_count();
        let is_connected = connected_components == 1;

        let mut total_deg = 0usize;
        let mut is_eulerian = true;
        let mut all_deg_odd = true;
        let mut all_deg_two = true;

        for u in 0..self.n {
            let deg = self.adj[u].popcnt_words(w_cnt) as usize;
            total_deg += deg;
            if (deg & 1) != 0 {
                is_eulerian = false;
            } else {
                all_deg_odd = false;
            }
            if deg != 2 {
                all_deg_two = false;
            }
        }
        let num_edges = total_deg / 2;

        let mut is_co_eulerian = true;
        'co: for u in 0..self.n {
            for v in (u + 1)..self.n {
                if (self.adj[u].and_popcnt_words(&self.adj[v], w_cnt) & 1) != 0 {
                    is_co_eulerian = false;
                    break 'co;
                }
            }
        }

        let a_sq_is_zero = is_co_eulerian && is_eulerian;
        let a_sq_is_identity = is_co_eulerian && all_deg_odd;
        let (d_star, d_full, s_split) = self.compute_triangle_moduli();
        let (laplacian_rank, l_sq_is_zero) = self.bare_laplacian_rank_and_sq_zero()?;
        let jordan_size1_blocks = self.n.saturating_sub(2 * laplacian_rank);
        let edge_bicycle_dim = (self.n - connected_components).saturating_sub(laplacian_rank);
        let is_flat_eulerian = is_connected && self.n >= 3 && all_deg_two;
        let is_flat_co_eulerian =
            is_connected && self.check_lemma_4_2_co_eulerian_flatness(is_co_eulerian);

        Ok(MajidQrgCertificate {
            n: self.n,
            num_edges,
            connected_components,
            is_connected,
            is_eulerian,
            is_co_eulerian,
            a_sq_is_zero,
            a_sq_is_identity,
            d_star,
            d_full,
            s_split,
            laplacian_rank,
            l_sq_is_zero,
            jordan_size1_blocks,
            edge_bicycle_dim,
            is_flat_eulerian,
            is_flat_co_eulerian,
        })
    }

    pub fn cycle(n: usize) -> Result<Self, QuarantineError> {
        let mut g = Self::new(n)?;
        for u in 0..n {
            g.add_edge(u, (u + 1) % n)?;
        }
        Ok(g)
    }

    pub fn complete(n: usize) -> Result<Self, QuarantineError> {
        let mut g = Self::new(n)?;
        for u in 0..n {
            for v in (u + 1)..n {
                g.add_edge(u, v)?;
            }
        }
        Ok(g)
    }

    pub fn hypercube(r: usize) -> Result<Self, QuarantineError> {
        if r == 0 || r > 11 {
            return Err(QuarantineError::DimensionOutOfBounds {
                found: 1usize << r,
                min_allowed: 2,
                max_allowed: MAX_DIM,
            });
        }
        let n = 1usize << r;
        let mut g = Self::new(n)?;
        for u in 0..n {
            for bit in 0..r {
                let v = u ^ (1usize << bit);
                if u < v {
                    g.add_edge(u, v)?;
                }
            }
        }
        Ok(g)
    }
}

/// Explicit graph adapter modes guarding against naive `[e_i, e_j] != 0` basis-dependence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphAdapterMode {
    CanonicalRootGridCommutation,
    SymmetrizedZ2MutualAnnihilation,
    GlCanonicalProjectiveZ2 { max_dim: usize },
    GlCanonicalSandwichConeZ2 { max_dim: usize },
}

impl GraphAdapterMode {
    pub const fn is_strictly_gl_invariant(&self) -> bool {
        matches!(self, Self::GlCanonicalProjectiveZ2 { .. } | Self::GlCanonicalSandwichConeZ2 { .. })
    }
}

pub fn adapt_lie_to_bitgraph(
    alg: &Char2LieAlgebra,
    z2_basis: Option<&Z2AdjointReport>,
    mode: GraphAdapterMode,
) -> Result<BitGraph, QuarantineError> {
    let d = alg.dim;
    match mode {
        GraphAdapterMode::CanonicalRootGridCommutation => {
            let mut g = BitGraph::new(d)?;
            for i in 0..d {
                for j in (i + 1)..d {
                    if (0..d).any(|k| alg.ad_mats[i].get(k, j) == 1) {
                        g.add_edge(i, j)?;
                    }
                }
            }
            Ok(g)
        }
        GraphAdapterMode::SymmetrizedZ2MutualAnnihilation => {
            let owned_z2;
            let z2 = if let Some(r) = z2_basis {
                r
            } else {
                owned_z2 = compute_z2_adjoint_graph(alg)?;
                &owned_z2
            };
            let mut g = BitGraph::new(d)?;
            for i in 0..d {
                for j in (i + 1)..d {
                    if z2.z2_rows.get(i, j) == 1 && z2.z2_rows.get(j, i) == 1 {
                        g.add_edge(i, j)?;
                    }
                }
            }
            Ok(g)
        }
        GraphAdapterMode::GlCanonicalProjectiveZ2 { max_dim } => {
            let cap = max_dim.min(11);
            if d > cap {
                return Err(QuarantineError::ProjectiveAdapterDimensionTooLarge { dim: d, max_dim: cap });
            }
            let total = (1usize << d) - 1;
            let mut ops = Vec::with_capacity(total);
            for mask in 1..=(total as u64) {
                let mut v = BitRow2048::zero();
                v.words[0] = mask;
                ops.push(alg.ad_of_vector(&v)?);
            }
            let mut g = BitGraph::new(total)?;
            for u in 0..total {
                for v in (u + 1)..total {
                    if ops[u].mul(&ops[v])?.is_square_zero() && ops[v].mul(&ops[u])?.is_square_zero() {
                        g.add_edge(u, v)?;
                    }
                }
            }
            Ok(g)
        }
        GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim } => {
            let cap = max_dim.min(11);
            if d > cap {
                return Err(QuarantineError::ProjectiveAdapterDimensionTooLarge { dim: d, max_dim: cap });
            }
            let mut sandwiches = Vec::new();
            for mask in 1..(1u64 << d) {
                let mut v = BitRow2048::zero();
                v.words[0] = mask;
                let op = alg.ad_of_vector(&v)?;
                if op.is_square_zero() {
                    sandwiches.push(op);
                    if sandwiches.len() == MAX_DIM {
                        break;
                    }
                }
            }
            if sandwiches.len() < 2 {
                return Err(QuarantineError::InsufficientDerivedGraphVertices { count: sandwiches.len() });
            }
            let n = sandwiches.len();
            let mut g = BitGraph::new(n)?;
            for u in 0..n {
                for v in (u + 1)..n {
                    if sandwiches[u].mul(&sandwiches[v])?.is_square_zero()
                        && sandwiches[v].mul(&sandwiches[u])?.is_square_zero()
                    {
                        g.add_edge(u, v)?;
                    }
                }
            }
            Ok(g)
        }
    }
}

// ============================================================================
// UNIFIED CERTIFICATE, PURE-STD JSON SERIALIZER & ATOMIC CHECKPOINT BATCH I/O
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FutureAdjQrgCertificate {
    pub algebra_name: String,
    pub dim: usize,
    pub z2_total_pairs: usize,
    pub z2_chirality_count: usize,
    pub z2_sorted_degree_triples: Vec<(u16, u16, u16)>,
    pub env_deg2_input_count: usize,
    pub env_deg2_unique_count: usize,
    pub lemma23_nilpotent_a4_count: usize,
    pub lemma23_o_words_rejected: usize,
    pub lemma23_rank1_nilpotent_count: usize,
    pub khan_triples_scanned: usize,
    pub khan_persymmetric_blocks: usize,
    pub khan_delta0_nilpotent_blocks: usize,
    pub khan_delta1_semisimple_blocks: usize,
    pub khan_max_basis_minpoly_deg: usize,
    pub khan_has_strictly_nonderogatory_basis_ad: bool,
    pub qrg_adapter_label: &'static str,
    pub qrg_strictly_gl_invariant: bool,
    pub qrg_cert: MajidQrgCertificate,
}

fn json_escape_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            _ => out.push('?'),
        }
    }
    out
}

impl FutureAdjQrgCertificate {
    pub fn to_json_line(&self) -> String {
        let mut triples_buf = String::from("[");
        for (idx, &(o, i, s)) in self.z2_sorted_degree_triples.iter().enumerate() {
            if idx > 0 {
                triples_buf.push(',');
            }
            triples_buf.push_str(&format!("[{},{},{}]", o, i, s));
        }
        triples_buf.push(']');

        let q = &self.qrg_cert;
        let mut out = String::with_capacity(640);
        out.push('{');
        out.push_str(&format!(
            "\"algebra_name\":\"{}\",\"dim\":{},",
            json_escape_ascii(&self.algebra_name),
            self.dim
        ));
        out.push_str(&format!(
            "\"z2_total_pairs\":{},\"z2_chirality_count\":{},\"z2_sorted_degree_triples\":{},",
            self.z2_total_pairs, self.z2_chirality_count, triples_buf
        ));
        out.push_str(&format!(
            "\"env_deg2_input_count\":{},\"env_deg2_unique_count\":{},",
            self.env_deg2_input_count, self.env_deg2_unique_count
        ));
        out.push_str(&format!(
            "\"lemma23_nilpotent_a4_count\":{},\"lemma23_o_words_rejected\":{},\"lemma23_rank1_nilpotent_count\":{},",
            self.lemma23_nilpotent_a4_count,
            self.lemma23_o_words_rejected,
            self.lemma23_rank1_nilpotent_count
        ));
        out.push_str(&format!(
            "\"khan_triples_scanned\":{},\"khan_persymmetric_blocks\":{},\"khan_delta0_nilpotent_blocks\":{},\"khan_delta1_semisimple_blocks\":{},",
            self.khan_triples_scanned,
            self.khan_persymmetric_blocks,
            self.khan_delta0_nilpotent_blocks,
            self.khan_delta1_semisimple_blocks
        ));
        out.push_str(&format!(
            "\"khan_max_basis_minpoly_deg\":{},\"khan_has_strictly_nonderogatory_basis_ad\":{},",
            self.khan_max_basis_minpoly_deg, self.khan_has_strictly_nonderogatory_basis_ad
        ));
        out.push_str(&format!(
            "\"qrg_adapter_label\":\"{}\",\"qrg_strictly_gl_invariant\":{},",
            self.qrg_adapter_label, self.qrg_strictly_gl_invariant
        ));
        out.push_str(&format!(
            "\"qrg_n\":{},\"qrg_edges\":{},\"qrg_components\":{},\"qrg_is_connected\":{},",
            q.n, q.num_edges, q.connected_components, q.is_connected
        ));
        out.push_str(&format!(
            "\"qrg_is_eulerian\":{},\"qrg_is_co_eulerian\":{},\"qrg_a_sq_is_zero\":{},\"qrg_a_sq_is_identity\":{},",
            q.is_eulerian, q.is_co_eulerian, q.a_sq_is_zero, q.a_sq_is_identity
        ));
        out.push_str(&format!(
            "\"qrg_d_star\":{},\"qrg_d_full\":{},\"qrg_s_split\":{},",
            q.d_star, q.d_full, q.s_split
        ));
        out.push_str(&format!(
            "\"qrg_laplacian_rank\":{},\"qrg_l_sq_is_zero\":{},\"qrg_jordan_size1_blocks\":{},\"qrg_edge_bicycle_dim\":{},",
            q.laplacian_rank, q.l_sq_is_zero, q.jordan_size1_blocks, q.edge_bicycle_dim
        ));
        out.push_str(&format!(
            "\"qrg_is_flat_eulerian\":{},\"qrg_is_flat_co_eulerian\":{}",
            q.is_flat_eulerian, q.is_flat_co_eulerian
        ));
        out.push('}');
        out
    }
}

pub fn audit_lie_algebra_full(
    alg: &Char2LieAlgebra,
    max_khan_triples: usize,
) -> Result<FutureAdjQrgCertificate, QuarantineError> {
    alg.validate_lie_axioms()?;
    if alg.dim < 3 {
        return Err(QuarantineError::DimensionTooSmallForLemma23 { dim: alg.dim });
    }
    let z2_basis = compute_z2_adjoint_graph(alg)?;
    let (uniq_env, dedup_summary) = expand_and_dedup_envelope_deg2(alg)?;
    let z2_env = compute_z2_operator_table(&uniq_env)?;
    let lemma23 = probe_lemma23_rank1_nilpotents(&uniq_env, &z2_env)?;

    let khan_scan = scan_lie_persymmetric_3x3_blocks(alg, max_khan_triples)?;
    let mut max_minpoly_deg = 0usize;
    let mut has_strict_nonderog = false;
    for ad_i in &alg.ad_mats {
        let sieve = NonDerogatoryCentralizerSieve::build(ad_i, alg.dim)?;
        max_minpoly_deg = max_minpoly_deg.max(sieve.min_poly_degree);
        has_strict_nonderog |= sieve.is_strictly_non_derogatory;
    }

    let (qrg_label, qrg_gl_inv, qrg_graph) = if alg.dim <= 5 {
        let g = adapt_lie_to_bitgraph(
            alg,
            Some(&z2_basis),
            GraphAdapterMode::GlCanonicalProjectiveZ2 { max_dim: 5 },
        )?;
        ("gl_projective_z2", true, g)
    } else if alg.dim <= 10 {
        match adapt_lie_to_bitgraph(
            alg,
            Some(&z2_basis),
            GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim: 10 },
        ) {
            Ok(g) => ("gl_sandwich_cone_z2", true, g),
            Err(_) => (
                "symmetrized_basis_z2",
                false,
                adapt_lie_to_bitgraph(alg, Some(&z2_basis), GraphAdapterMode::SymmetrizedZ2MutualAnnihilation)?,
            ),
        }
    } else {
        (
            "symmetrized_basis_z2",
            false,
            adapt_lie_to_bitgraph(alg, Some(&z2_basis), GraphAdapterMode::SymmetrizedZ2MutualAnnihilation)?,
        )
    };
    let qrg_cert = qrg_graph.analyze()?;

    Ok(FutureAdjQrgCertificate {
        algebra_name: alg.name.clone(),
        dim: alg.dim,
        z2_total_pairs: z2_basis.total_square_zero_pairs,
        z2_chirality_count: z2_basis.chirality_count,
        z2_sorted_degree_triples: z2_basis.sorted_degree_triples,
        env_deg2_input_count: dedup_summary.input_generators,
        env_deg2_unique_count: dedup_summary.unique_generators,
        lemma23_nilpotent_a4_count: lemma23.nilpotent_a4_zero_count,
        lemma23_o_words_rejected: lemma23.rejected_by_o_words_mask,
        lemma23_rank1_nilpotent_count: lemma23.certified_rank1_nilpotent_indices.len(),
        khan_triples_scanned: khan_scan.triples_scanned,
        khan_persymmetric_blocks: khan_scan.non_zero_persymmetric_blocks,
        khan_delta0_nilpotent_blocks: khan_scan.delta_zero_nilpotent_blocks,
        khan_delta1_semisimple_blocks: khan_scan.delta_one_semisimple_blocks,
        khan_max_basis_minpoly_deg: max_minpoly_deg,
        khan_has_strictly_nonderogatory_basis_ad: has_strict_nonderog,
        qrg_adapter_label: qrg_label,
        qrg_strictly_gl_invariant: qrg_gl_inv,
        qrg_cert,
    })
}

/// Atomic `.tmp` + `flush()` + `sync_all()` + `fs::rename()` persistence.
pub fn atomic_write_bytes(target: &Path, payload: &[u8]) -> io::Result<()> {
    let mut tmp_os = target.as_os_str().to_owned();
    tmp_os.push(".tmp");
    let tmp_path = PathBuf::from(tmp_os);
    {
        let mut f = OpenOptions::new().create(true).write(true).truncate(true).open(&tmp_path)?;
        f.write_all(payload)?;
        f.flush()?;
        f.sync_all()?;
    }
    fs::rename(&tmp_path, target)?;
    if let Some(parent) = target.parent() {
        if !parent.as_os_str().is_empty() {
            if let Ok(dir_file) = File::open(parent) {
                let _ = dir_file.sync_all();
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchRunStats {
    pub resumed_from_idx: usize,
    pub newly_certified: usize,
    pub newly_quarantined: usize,
    pub final_next_idx: usize,
}

/// Crash-safe checkpoint/resume batch runner with isolated `QuarantineError` JSONL logging.
pub fn run_checkpointed_lie_audit_batch(
    candidates: &[Result<Char2LieAlgebra, QuarantineError>],
    max_khan_triples: usize,
    checkpoint_path: &Path,
    certified_jsonl_path: &Path,
    quarantine_jsonl_path: &Path,
) -> io::Result<BatchRunStats> {
    let mut start_idx = 0usize;
    if checkpoint_path.exists() {
        let reader = BufReader::new(File::open(checkpoint_path)?);
        for line in reader.lines().map_while(Result::ok) {
            if let Some(rest) = line.trim().strip_prefix("NEXT_IDX=") {
                if let Ok(parsed) = rest.trim().parse::<usize>() {
                    start_idx = parsed;
                }
            }
        }
    }
    let mut cert_file = OpenOptions::new().create(true).append(true).open(certified_jsonl_path)?;
    let mut quar_file = OpenOptions::new().create(true).append(true).open(quarantine_jsonl_path)?;
    let (mut newly_certified, mut newly_quarantined) = (0usize, 0usize);

    for (idx, item) in candidates.iter().enumerate().skip(start_idx) {
        let outcome = match item {
            Ok(alg) => audit_lie_algebra_full(alg, max_khan_triples),
            Err(pre_err) => Err(pre_err.clone()),
        };
        match outcome {
            Ok(cert) => {
                let mut line = cert.to_json_line();
                line.push('\n');
                cert_file.write_all(line.as_bytes())?;
                cert_file.flush()?;
                cert_file.sync_all()?;
                newly_certified += 1;
            }
            Err(err) => {
                let mut qline = String::from("{");
                qline.push_str(&format!(
                    "\"idx\":{},\"quarantine_reason\":\"{}\"",
                    idx,
                    json_escape_ascii(&err.to_string())
                ));
                qline.push_str("}\n");
                quar_file.write_all(qline.as_bytes())?;
                quar_file.flush()?;
                quar_file.sync_all()?;
                newly_quarantined += 1;
            }
        }
        let ckpt = format!(
            "NEXT_IDX={}\nNEW_CERTIFIED={}\nNEW_QUARANTINED={}\n",
            idx + 1,
            newly_certified,
            newly_quarantined
        );
        atomic_write_bytes(checkpoint_path, ckpt.as_bytes())?;
    }

    Ok(BatchRunStats {
        resumed_from_idx: start_idx,
        newly_certified,
        newly_quarantined,
        final_next_idx: candidates.len().max(start_idx),
    })
}

// ============================================================================
// EXHAUSTIVE UNIT TEST SUITE
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_entry1_w1_2_psl3_w1_4_and_chiral7() {
        let w12 = Char2LieAlgebra::w1_derived(2).expect("W(1;2)' valid");
        assert_eq!(w12.dim, 3);
        let z_w12 = compute_z2_adjoint_graph(&w12).unwrap();
        assert_eq!(z_w12.total_square_zero_pairs, 6);
        assert_eq!(z_w12.chirality_count, 0);
        assert_eq!(z_w12.sorted_degree_triples, vec![(2, 2, 2), (2, 2, 2), (2, 2, 2)]);
        for op in &w12.ad_mats {
            assert_eq!(op.is_square_zero(), op.is_square_zero_via_right_kernel_cols());
        }
        let (env_w12, dedup_w12) = expand_and_dedup_envelope_deg2(&w12).unwrap();
        assert_eq!(dedup_w12.input_generators, 12);
        assert_eq!(dedup_w12.unique_generators, 11);
        assert_eq!(dedup_w12.duplicates_eliminated, 1);
        let z_env_w12 = compute_z2_operator_table(&env_w12).unwrap();
        assert_eq!(z_env_w12.chirality_count, 8);
        let l23_w12 = probe_lemma23_rank1_nilpotents(&env_w12, &z_env_w12).unwrap();
        assert_eq!(l23_w12.certified_rank1_nilpotent_indices.len(), 6);

        let psl3 = Char2LieAlgebra::psl3_f2().expect("psl_3(F_2) valid");
        let z_psl3 = compute_z2_adjoint_graph(&psl3).unwrap();
        assert_eq!(z_psl3.total_square_zero_pairs, 42);
        assert_eq!(z_psl3.chirality_count, 0);
        assert_eq!(
            z_psl3.sorted_degree_triples,
            vec![(5, 5, 5), (5, 5, 5), (5, 5, 5), (5, 5, 5), (5, 5, 5), (5, 5, 5), (6, 6, 6), (6, 6, 6)]
        );
        let (env_psl3, dedup_psl3) = expand_and_dedup_envelope_deg2(&psl3).unwrap();
        assert_eq!((dedup_psl3.input_generators, dedup_psl3.unique_generators), (66, 53));
        let z_env_psl3 = compute_z2_operator_table(&env_psl3).unwrap();
        assert_eq!(z_env_psl3.chirality_count, 176);
        let l23_psl3 = probe_lemma23_rank1_nilpotents(&env_psl3, &z_env_psl3).unwrap();
        assert_eq!(l23_psl3.certified_rank1_nilpotent_indices.len(), 0);
        assert!(l23_psl3.rejected_by_o_words_mask > 0);

        let w14 = Char2LieAlgebra::w1_derived(4).expect("W(1;4)' valid");
        assert_eq!(w14.dim, 15);
        let z_w14 = compute_z2_adjoint_graph(&w14).unwrap();
        assert_eq!((z_w14.total_square_zero_pairs, z_w14.chirality_count), (217, 0));
        assert_eq!(z_w14.sorted_degree_triples[0], (11, 11, 11));
        assert_eq!(z_w14.sorted_degree_triples[1], (14, 14, 14));
        assert_eq!(z_w14.sorted_degree_triples[5], (15, 15, 15));
        let (env_w14, dedup_w14) = expand_and_dedup_envelope_deg2(&w14).unwrap();
        assert_eq!((dedup_w14.input_generators, dedup_w14.unique_generators), (132, 47));
        let z_env_w14 = compute_z2_operator_table(&env_w14).unwrap();
        assert_eq!(z_env_w14.chirality_count, 4);
        let l23_w14 = probe_lemma23_rank1_nilpotents(&env_w14, &z_env_w14).unwrap();
        assert_eq!(l23_w14.certified_rank1_nilpotent_indices.len(), 3);

        let ch7 = Char2LieAlgebra::chiral7_semidirect().unwrap();
        let z_ch7 = compute_z2_adjoint_graph(&ch7).unwrap();
        assert_eq!((z_ch7.total_square_zero_pairs, z_ch7.chirality_count), (47, 2));
        assert_eq!((z_ch7.z2_rows.get(3, 4), z_ch7.z2_rows.get(4, 3)), (1, 0));
    }

    #[test]
    fn test_entry2_khan_persymmetric_artin_schreier_and_centralizer() {
        for bits in 0u8..8u8 {
            let (delta, eps, eps_p) = (bits & 1, (bits >> 1) & 1, (bits >> 2) & 1);
            let blk = Persymmetric3x3Block::from_params(delta, eps, eps_p);
            let cert = blk.audit_cube_sieve().unwrap();
            assert!(cert.cube_identity_holds);
            if delta == 0 {
                assert!(cert.is_nilpotent_cube_zero && cert.rank_d2 <= 1);
            } else {
                assert!(cert.is_2_semisimple_step);
            }
            let expected_span = if bits == 0 { 1 } else if bits == 1 { 2 } else { 3 };
            assert_eq!(cert.power_span_dim, expected_span);

            if bits != 0 {
                let d2 = mul_3x3_f2(&blk.mat, &blk.mat);
                let i3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
                for w_bits in 0u8..64u8 {
                    let (p, q, qp, r, rp, s) = (
                        w_bits & 1,
                        (w_bits >> 1) & 1,
                        (w_bits >> 2) & 1,
                        (w_bits >> 3) & 1,
                        (w_bits >> 4) & 1,
                        (w_bits >> 5) & 1,
                    );
                    let w_mat = [[p, q, r], [qp, s, q], [rp, qp, p]];
                    let mut in_span = false;
                    for a in 0u8..2u8 {
                        for g in 0u8..2u8 {
                            let mut cand = [[0u8; 3]; 3];
                            for rr in 0..3 {
                                for cc in 0..3 {
                                    cand[rr][cc] = (a & i3[rr][cc]) ^ (g & d2[rr][cc]);
                                }
                            }
                            in_span |= cand == w_mat;
                        }
                    }
                    assert_eq!(is_persymmetric_in_span_i_d2(&w_mat, &cert), in_span);
                }
            }
        }

        let ta = Toeplitz3F2::new(1, 0, 1, 1, 0);
        let tc = Toeplitz3F2::new(0, 1, 1, 0, 1);
        assert!(ta.commutator_with(&tc).audit_cube_sieve().unwrap().cube_identity_holds);

        let as_split = audit_two_lane_quadratic_generator(1, 0).unwrap();
        assert!(as_split.verified_orthogonal_split);
        assert!(matches!(
            audit_two_lane_quadratic_generator(0, 1),
            Err(QuarantineError::DualNumberNilpotentTrap { .. })
        ));
        assert!(matches!(
            audit_two_lane_quadratic_generator(1, 1),
            Err(QuarantineError::IrreducibleQuadraticFieldExtension)
        ));

        let mut trap_j = BitMat2048::identity(3).unwrap();
        trap_j.set(0, 2, 1);
        assert!(matches!(
            split_operator_artin_schreier(&trap_j),
            Err(QuarantineError::DualNumberNilpotentTrap { .. })
        ));
        let mut idem_j = BitMat2048::zero(3).unwrap();
        idem_j.set(0, 0, 1);
        idem_j.set(2, 2, 1);
        let (ep, em) = split_operator_artin_schreier(&idem_j).unwrap();
        assert_eq!(ep.mul(&ep).unwrap(), ep);
        assert_eq!(em.mul(&em).unwrap(), em);
        assert!(ep.mul(&em).unwrap().is_zero());
        assert_eq!(ep.add_xor(&em).unwrap(), BitMat2048::identity(3).unwrap());

        let w14 = Char2LieAlgebra::w1_derived(4).unwrap();
        let d_reg = &w14.ad_mats[0];
        let c_sieve = NonDerogatoryCentralizerSieve::build(d_reg, 15).unwrap();
        assert_eq!(c_sieve.min_poly_degree, 15);
        assert!(c_sieve.is_strictly_non_derogatory);
        let poly_cand = BitMat2048::identity(15).unwrap().add_xor(&d_reg.mul(d_reg).unwrap()).unwrap();
        assert!(c_sieve.in_polynomial_span(&poly_cand).unwrap());
        assert!(!c_sieve.in_polynomial_span(&w14.ad_mats[1]).unwrap());
    }

    #[test]
    fn test_entry7_majid_c4_vs_k4_k3_q3_demorgan_and_gl_invariance() {
        let c4 = BitGraph::cycle(4).unwrap();
        let cert_c4 = c4.analyze().unwrap();
        assert!(cert_c4.is_connected && cert_c4.is_eulerian && cert_c4.is_co_eulerian);
        assert!(cert_c4.a_sq_is_zero && !cert_c4.a_sq_is_identity);
        assert_eq!((cert_c4.d_star, cert_c4.d_full, cert_c4.s_split), (0, 0, 0));
        assert_eq!((cert_c4.laplacian_rank, cert_c4.jordan_size1_blocks, cert_c4.edge_bicycle_dim), (2, 0, 1));
        assert!(cert_c4.is_flat_eulerian && cert_c4.is_flat_co_eulerian);

        let k4 = BitGraph::complete(4).unwrap();
        let cert_k4 = k4.analyze().unwrap();
        assert!(cert_k4.is_connected && !cert_k4.is_eulerian && cert_k4.is_co_eulerian);
        assert!(!cert_k4.a_sq_is_zero && cert_k4.a_sq_is_identity);
        assert_eq!((cert_k4.d_star, cert_k4.d_full, cert_k4.s_split), (1, 1, 0));
        assert_eq!((cert_k4.laplacian_rank, cert_k4.jordan_size1_blocks, cert_k4.edge_bicycle_dim), (1, 2, 2));
        assert!(!cert_k4.is_flat_eulerian && cert_k4.is_flat_co_eulerian);

        // Even-order De Morgan duality (Cor 3.12): K_4 (A^2 = I) <-> K_4_bar (A^2 = 0),
        // and C_4 (A^2 = 0) <-> C_4_bar = 2 * K_2 (A^2 = I).
        let cert_k4_bar = k4.demorgan_complement().unwrap().analyze().unwrap();
        assert!(cert_k4_bar.a_sq_is_zero && !cert_k4_bar.a_sq_is_identity);
        let cert_c4_bar = c4.demorgan_complement().unwrap().analyze().unwrap();
        assert!(cert_c4_bar.a_sq_is_identity && !cert_c4_bar.a_sq_is_zero);

        let cert_k3 = BitGraph::complete(3).unwrap().analyze().unwrap();
        assert!(cert_k3.is_eulerian && !cert_k3.is_co_eulerian);
        assert_eq!((cert_k3.d_star, cert_k3.d_full, cert_k3.s_split), (1, 2, 1));
        assert_eq!((cert_k3.laplacian_rank, cert_k3.edge_bicycle_dim), (2, 0));
        assert!(cert_k3.is_flat_eulerian && !cert_k3.is_flat_co_eulerian);

        let cert_q3 = BitGraph::hypercube(3).unwrap().analyze().unwrap();
        assert_eq!((cert_q3.n, cert_q3.num_edges), (8, 12));
        assert!(!cert_q3.is_eulerian && cert_q3.is_co_eulerian && cert_q3.a_sq_is_identity);
        assert_eq!((cert_q3.d_star, cert_q3.d_full, cert_q3.s_split), (0, 0, 0));
        assert_eq!((cert_q3.laplacian_rank, cert_q3.jordan_size1_blocks, cert_q3.edge_bicycle_dim), (4, 0, 3));
        assert!(!cert_q3.is_flat_eulerian && cert_q3.is_flat_co_eulerian);

        let psl3 = Char2LieAlgebra::psl3_f2().unwrap();
        let mut s8 = BitMat2048::identity(8).unwrap();
        s8.set(0, 6, 1);
        s8.set(2, 7, 1);
        s8.set(1, 3, 1);
        let psl3_sheared = psl3.apply_basis_change(&s8, &s8, "psl_3_sheared").unwrap();

        let g_raw_std = adapt_lie_to_bitgraph(&psl3, None, GraphAdapterMode::CanonicalRootGridCommutation).unwrap();
        let g_raw_shr = adapt_lie_to_bitgraph(&psl3_sheared, None, GraphAdapterMode::CanonicalRootGridCommutation).unwrap();
        assert_eq!(g_raw_std.analyze().unwrap().num_edges, 17);
        assert_eq!(g_raw_shr.analyze().unwrap().num_edges, 22);

        let c_sand_std = adapt_lie_to_bitgraph(&psl3, None, GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim: 8 })
            .unwrap()
            .analyze()
            .unwrap();
        let c_sand_shr = adapt_lie_to_bitgraph(&psl3_sheared, None, GraphAdapterMode::GlCanonicalSandwichConeZ2 { max_dim: 8 })
            .unwrap()
            .analyze()
            .unwrap();
        assert_eq!(c_sand_std, c_sand_shr);
        assert_eq!((c_sand_std.n, c_sand_std.num_edges), (21, 42));
        assert!(c_sand_std.is_eulerian);
        assert_eq!((c_sand_std.d_star, c_sand_std.d_full, c_sand_std.s_split), (14, 28, 14));
        assert_eq!(c_sand_std.edge_bicycle_dim, 8);
    }

    #[test]
    fn test_checkpoint_resume_and_quarantine_persistence() {
        let dir = std::env::temp_dir().join("char2_future_adj_qrg_sieve_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let (ckpt, cert_p, quar_p) = (dir.join("batch.ckpt"), dir.join("certified.jsonl"), dir.join("quarantine.jsonl"));

        let cands = vec![
            Char2LieAlgebra::w1_derived(2),
            Err(QuarantineError::DualNumberNilpotentTrap { description: "synthetic j^2 = 1 trap" }),
            Char2LieAlgebra::psl3_f2(),
        ];

        let stats1 = run_checkpointed_lie_audit_batch(&cands[..2], 32, &ckpt, &cert_p, &quar_p).unwrap();
        assert_eq!((stats1.resumed_from_idx, stats1.newly_certified, stats1.newly_quarantined, stats1.final_next_idx), (0, 1, 1, 2));

        let stats2 = run_checkpointed_lie_audit_batch(&cands, 32, &ckpt, &cert_p, &quar_p).unwrap();
        assert_eq!((stats2.resumed_from_idx, stats2.newly_certified, stats2.newly_quarantined, stats2.final_next_idx), (2, 1, 0, 3));

        let _ = fs::remove_dir_all(&dir);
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
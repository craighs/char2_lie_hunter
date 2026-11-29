// char2_lie_hunter.rs
// Compile & run:
// rustc -C opt-level=3 -C target-cpu=native char2_lie_hunter.rs -o char2_lie_hunter && ./char2_lie_hunter

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::thread;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BitMatrix64 {
    pub rows: [u64; 64],
    pub nrows: usize,
    pub ncols: usize,
}

impl BitMatrix64 {
    #[inline]
    pub const fn zero(nrows: usize, ncols: usize) -> Self {
        Self { rows: [0; 64], nrows, ncols }
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> bool {
        ((self.rows[r] >> c) & 1) != 0
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, val: bool) {
        if val {
            self.rows[r] |= 1u64 << c;
        } else {
            self.rows[r] &= !(1u64 << c);
        }
    }

    #[inline]
    pub fn mul_vec(&self, x: u64) -> u64 {
        let mut y = 0u64;
        for r in 0..self.nrows {
            let dot = (self.rows[r] & x).count_ones() & 1;
            y |= (dot as u64) << r;
        }
        y
    }

    pub fn mul_mat(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.ncols, rhs.nrows);
        let mut out = Self::zero(self.nrows, rhs.ncols);
        for r in 0..self.nrows {
            let mut row_val = self.rows[r];
            let mut acc = 0u64;
            while row_val != 0 {
                let k = row_val.trailing_zeros() as usize;
                acc ^= rhs.rows[k];
                row_val &= row_val - 1;
            }
            out.rows[r] = acc;
        }
        out
    }

    pub fn transpose(&self) -> Self {
        let mut t = Self::zero(self.ncols, self.nrows);
        for r in 0..self.nrows {
            let mut v = self.rows[r];
            while v != 0 {
                let c = v.trailing_zeros() as usize;
                t.rows[c] |= 1u64 << r;
                v &= v - 1;
            }
        }
        t
    }

    #[inline]
    pub fn trace(&self) -> u8 {
        let mut tr = 0u8;
        let n = self.nrows.min(self.ncols);
        for i in 0..n {
            tr ^= ((self.rows[i] >> i) & 1) as u8;
        }
        tr
    }

    pub fn rref(&mut self) -> (usize, u64) {
        let mut rank = 0usize;
        let mut pivot_mask = 0u64;

        for col in 0..self.ncols {
            let bit = 1u64 << col;
            let mut pivot_row = None;
            for r in rank..self.nrows {
                if (self.rows[r] & bit) != 0 {
                    pivot_row = Some(r);
                    break;
                }
            }
            if let Some(pr) = pivot_row {
                self.rows.swap(rank, pr);
                let prow_val = self.rows[rank];
                for r in 0..self.nrows {
                    if r != rank && (self.rows[r] & bit) != 0 {
                        self.rows[r] ^= prow_val;
                    }
                }
                pivot_mask |= bit;
                rank += 1;
                if rank == self.nrows {
                    break;
                }
            }
        }
        (rank, pivot_mask)
    }

    #[inline]
    pub fn rank(&self) -> usize {
        let mut copy = *self;
        copy.rref().0
    }

    pub fn right_nullspace(&self) -> (usize, [u64; 64]) {
        let mut rref_mat = *self;
        let (rank, pivot_mask) = rref_mat.rref();

        let mut pivot_cols = [0usize; 64];
        let mut p_idx = 0;
        let mut pm = pivot_mask;
        while pm != 0 {
            pivot_cols[p_idx] = pm.trailing_zeros() as usize;
            p_idx += 1;
            pm &= pm - 1;
        }

        let mut basis = [0u64; 64];
        let mut nullity = 0usize;

        for free_col in 0..self.ncols {
            if (pivot_mask & (1u64 << free_col)) == 0 {
                let mut vec = 1u64 << free_col;
                for r in 0..rank {
                    if ((rref_mat.rows[r] >> free_col) & 1) != 0 {
                        vec |= 1u64 << pivot_cols[r];
                    }
                }
                basis[nullity] = vec;
                nullity += 1;
            }
        }
        (nullity, basis)
    }
}

pub struct StreamingLinearSolver64 {
    pub basis: [u64; 64],
    pub nvars: usize,
    pub rank: usize,
}

impl StreamingLinearSolver64 {
    pub const fn new(nvars: usize) -> Self {
        Self { basis: [0; 64], nvars, rank: 0 }
    }

    #[inline]
    pub fn add_equation(&mut self, mut eq: u64) -> bool {
        eq &= if self.nvars == 64 { !0u64 } else { (1u64 << self.nvars) - 1 };
        while eq != 0 {
            let p = eq.trailing_zeros() as usize;
            if self.basis[p] != 0 {
                eq ^= self.basis[p];
            } else {
                self.basis[p] = eq;
                self.rank += 1;
                return true;
            }
        }
        false
    }

    pub fn extract_clean_subspace_basis(&self) -> (usize, [u64; 64], [usize; 64]) {
        let mut mat = BitMatrix64::zero(self.rank, self.nvars);
        let mut r = 0;
        for c in 0..self.nvars {
            if self.basis[c] != 0 {
                mat.rows[r] = self.basis[c];
                r += 1;
            }
        }
        let (rank, pivot_mask) = mat.rref();
        let mut basis_vecs = [0u64; 64];
        let mut pivots = [0usize; 64];
        let mut pm = pivot_mask;
        for i in 0..rank {
            basis_vecs[i] = mat.rows[i];
            pivots[i] = pm.trailing_zeros() as usize;
            pm &= pm - 1;
        }
        (rank, basis_vecs, pivots)
    }

    pub fn extract_nullspace(&self) -> (usize, [u64; 64]) {
        let mut mat = BitMatrix64::zero(self.rank, self.nvars);
        let mut r = 0;
        for c in 0..self.nvars {
            if self.basis[c] != 0 {
                mat.rows[r] = self.basis[c];
                r += 1;
            }
        }
        mat.right_nullspace()
    }
}

pub type InvariantSig = Vec<((u8, u8, u8), u32)>;

#[derive(Clone)]
pub struct LieAlgebraF2 {
    pub dim: usize,
    pub ad: Vec<BitMatrix64>,
    pub p_map: [u64; 64],
}

impl LieAlgebraF2 {
    #[inline]
    pub fn ad_of(&self, mut x: u64) -> BitMatrix64 {
        let mut m = BitMatrix64::zero(self.dim, self.dim);
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            for r in 0..self.dim {
                m.rows[r] ^= self.ad[i].rows[r];
            }
            x &= x - 1;
        }
        m
    }

    #[inline]
    pub fn bracket(&self, x: u64, y: u64) -> u64 {
        self.ad_of(x).mul_vec(y)
    }

    pub fn p_of(&self, mut x: u64) -> u64 {
        let mut acc_p = 0u64;
        let mut seen = 0u64;
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            let bit = 1u64 << i;
            acc_p ^= self.p_map[i];
            if seen != 0 {
                acc_p ^= self.bracket(seen, bit);
            }
            seen |= bit;
            x &= x - 1;
        }
        acc_p
    }

    pub fn center_nullspace(&self) -> (usize, [u64; 64]) {
        let mut solver = StreamingLinearSolver64::new(self.dim);
        for j in 0..self.dim {
            for r in 0..self.dim {
                let mut eq = 0u64;
                for i in 0..self.dim {
                    if self.ad[i].get(r, j) {
                        eq |= 1u64 << i;
                    }
                }
                solver.add_equation(eq);
            }
        }
        solver.extract_nullspace()
    }

    #[inline]
    pub fn center_dim(&self) -> usize {
        self.center_nullspace().0
    }

    pub fn derived_dim(&self) -> usize {
        let mut solver = StreamingLinearSolver64::new(self.dim);
        for i in 0..self.dim {
            for j in (i + 1)..self.dim {
                let mut bracket = 0u64;
                for r in 0..self.dim {
                    if self.ad[i].get(r, j) {
                        bracket |= 1u64 << r;
                    }
                }
                solver.add_equation(bracket);
            }
        }
        solver.rank
    }

    /// Restricts the Lie algebra to a subalgebra spanned by `sub_solver`
    pub fn restrict_to_subalgebra(&self, sub_solver: &StreamingLinearSolver64) -> Self {
        let (sub_dim, sub_basis, pivots) = sub_solver.extract_clean_subspace_basis();
        if sub_dim == 0 {
            return Self { dim: 0, ad: Vec::new(), p_map: [0; 64] };
        }

        let project = |vec: u64| -> u64 {
            let mut coords = 0u64;
            for b in 0..sub_dim {
                if ((vec >> pivots[b]) & 1) != 0 {
                    coords |= 1u64 << b;
                }
            }
            coords
        };

        let mut new_ad = vec![BitMatrix64::zero(sub_dim, sub_dim); sub_dim];
        let mut new_p = [0u64; 64];

        for a in 0..sub_dim {
            let va = sub_basis[a];
            new_p[a] = project(self.p_of(va));
            for b in 0..sub_dim {
                let vb = sub_basis[b];
                let comm = self.bracket(va, vb);
                let coords = project(comm);
                for k in 0..sub_dim {
                    if ((coords >> k) & 1) != 0 {
                        new_ad[a].set(k, b, true);
                    }
                }
            }
        }
        Self { dim: sub_dim, ad: new_ad, p_map: new_p }
    }

    /// Quotients the Lie algebra by ANY ideal I spanned by `ideal_solver`: returns g / I.
    pub fn quotient_by_ideal(&self, ideal_solver: &StreamingLinearSolver64) -> Self {
        let (i_dim, i_rref, i_pivots) = ideal_solver.extract_clean_subspace_basis();
        if i_dim == 0 {
            return self.clone();
        }
        if i_dim >= self.dim {
            return Self { dim: 0, ad: Vec::new(), p_map: [0; 64] };
        }

        let mut i_pivot_mask = 0u64;
        for k in 0..i_dim {
            i_pivot_mask |= 1u64 << i_pivots[k];
        }

        let q_dim = self.dim - i_dim;
        let mut q_cols = [0usize; 64];
        let mut idx = 0;
        for c in 0..self.dim {
            if (i_pivot_mask & (1u64 << c)) == 0 {
                q_cols[idx] = c;
                idx += 1;
            }
        }

        let reduce_mod_i = |mut vec: u64| -> u64 {
            for k in 0..i_dim {
                if ((vec >> i_pivots[k]) & 1) != 0 {
                    vec ^= i_rref[k];
                }
            }
            let mut coords = 0u64;
            for b in 0..q_dim {
                if ((vec >> q_cols[b]) & 1) != 0 {
                    coords |= 1u64 << b;
                }
            }
            coords
        };

        let mut new_ad = vec![BitMatrix64::zero(q_dim, q_dim); q_dim];
        let mut new_p = [0u64; 64];

        for a in 0..q_dim {
            let va = 1u64 << q_cols[a];
            new_p[a] = reduce_mod_i(self.p_of(va));
            for b in 0..q_dim {
                let vb = 1u64 << q_cols[b];
                let comm = self.bracket(va, vb);
                let coords = reduce_mod_i(comm);
                for k in 0..q_dim {
                    if ((coords >> k) & 1) != 0 {
                        new_ad[a].set(k, b, true);
                    }
                }
            }
        }
        Self { dim: q_dim, ad: new_ad, p_map: new_p }
    }

    pub fn derived_subalgebra(&self) -> Self {
        let mut solver = StreamingLinearSolver64::new(self.dim);
        for i in 0..self.dim {
            for j in (i + 1)..self.dim {
                let mut bracket = 0u64;
                for r in 0..self.dim {
                    if self.ad[i].get(r, j) {
                        bracket |= 1u64 << r;
                    }
                }
                solver.add_equation(bracket);
            }
        }
        self.restrict_to_subalgebra(&solver)
    }

    pub fn quotient_by_center(&self) -> Self {
        let (z_dim, z_basis) = self.center_nullspace();
        if z_dim == 0 {
            return self.clone();
        }
        let mut solver = StreamingLinearSolver64::new(self.dim);
        for k in 0..z_dim {
            solver.add_equation(z_basis[k]);
        }
        self.quotient_by_ideal(&solver)
    }

    /// Spins up the minimal ideal containing `seed_vec` under `generators`, returning the solver.
    fn spin_submodule_solver(
        seed_vec: u64,
        generators: &[BitMatrix64],
        dim: usize,
    ) -> StreamingLinearSolver64 {
        let mut basis = StreamingLinearSolver64::new(dim);
        let mut queue = [0u64; 64];
        let mut q_head = 0usize;
        let mut q_tail = 0usize;

        if basis.add_equation(seed_vec) {
            queue[q_tail] = seed_vec;
            q_tail += 1;
        }

        while q_head < q_tail {
            let v = queue[q_head];
            q_head += 1;
            for gen in generators {
                let img = gen.mul_vec(v);
                if basis.add_equation(img) {
                    if basis.rank == dim {
                        return basis;
                    }
                    queue[q_tail] = img;
                    q_tail += 1;
                }
            }
        }
        basis
    }

    /// Attempts to find a proper non-zero ideal I of g using MeatAxe.
    /// If found, returns Some(ideal_solver); if g is simple, returns None.
    pub fn find_proper_ideal_meataxe(
        &self,
        trials: usize,
        mut rng_state: u64,
    ) -> Option<StreamingLinearSolver64> {
        let ad_t: Vec<BitMatrix64> = self.ad.iter().map(|m| m.transpose()).collect();

        // Deterministic fast check on basis elements first
        for i in 0..self.dim {
            let sub = Self::spin_submodule_solver(1u64 << i, &self.ad, self.dim);
            if sub.rank > 0 && sub.rank < self.dim {
                return Some(sub);
            }
        }

        let mut xorshift = || -> u64 {
            rng_state ^= rng_state << 13;
            rng_state ^= rng_state >> 7;
            rng_state ^= rng_state << 17;
            rng_state
        };

        let mask = if self.dim == 64 { !0u64 } else { (1u64 << self.dim) - 1 };

        for t in 0..trials {
            let x1 = (xorshift() & mask).max(1);
            let x2 = (xorshift() & mask).max(1);
            let m1 = self.ad_of(x1);
            let m2 = self.ad_of(x2);

            let env_elem = if t % 2 == 0 {
                let mut prod = m1.mul_mat(&m2);
                for r in 0..self.dim {
                    prod.rows[r] ^= m1.rows[r];
                }
                prod
            } else {
                m1
            };

            let (nullity, ns_basis) = env_elem.right_nullspace();
            if nullity > 0 && nullity < self.dim {
                for k in 0..nullity {
                    let sub = Self::spin_submodule_solver(ns_basis[k], &self.ad, self.dim);
                    if sub.rank > 0 && sub.rank < self.dim {
                        return Some(sub);
                    }
                }
                // If transpose finds a proper submodule W of g^*, its orthogonal complement W^\perp is an ideal of g!
                let env_t = env_elem.transpose();
                let (t_nullity, t_basis) = env_t.right_nullspace();
                for k in 0..t_nullity {
                    let co_sub = Self::spin_submodule_solver(t_basis[k], &ad_t, self.dim);
                    if co_sub.rank > 0 && co_sub.rank < self.dim {
                        let (ortho_dim, ortho_basis) = co_sub.extract_nullspace();
                        if ortho_dim > 0 && ortho_dim < self.dim {
                            let mut ideal_solver = StreamingLinearSolver64::new(self.dim);
                            for b in 0..ortho_dim {
                                ideal_solver.add_equation(ortho_basis[b]);
                            }
                            return Some(ideal_solver);
                        }
                    }
                }
            }
        }
        None
    }

    /// Recursively decomposes `self` by stripping derived series, centers, and splitting
    /// across any proper ideal I into BOTH I and g / I (Jordan-Holder simple factor extraction).
    pub fn extract_simple_factors(&self, out: &mut Vec<Self>) {
        let mut curr = self.clone();
        loop {
            if curr.dim < 3 {
                return;
            }
            let d_dim = curr.derived_dim();
            if d_dim == 0 {
                return;
            }
            if d_dim < curr.dim {
                curr = curr.derived_subalgebra();
                continue;
            }
            let z_dim = curr.center_dim();
            if z_dim > 0 {
                curr = curr.quotient_by_center();
                continue;
            }
            break;
        }
        if curr.dim < 3 {
            return;
        }

        if let Some(ideal_solver) = curr.find_proper_ideal_meataxe(48, 0x9E3779B97F4A7C15) {
            let sub_ideal = curr.restrict_to_subalgebra(&ideal_solver);
            let quot_alg = curr.quotient_by_ideal(&ideal_solver);
            sub_ideal.extract_simple_factors(out);
            quot_alg.extract_simple_factors(out);
        } else {
            out.push(curr);
        }
    }

    /// Computes exact GL(n, F_2) histogram for dim <= 14, or a canonical Killing/rank spectrum for dim > 14.
    pub fn compute_invariant_signature(&self) -> InvariantSig {
        let mut counts = BTreeMap::new();
        if self.dim <= 14 {
            let total = 1u64 << self.dim;
            for x in 0..total {
                let ad_x = self.ad_of(x);
                let r1 = ad_x.rank() as u8;
                let ad_x2 = ad_x.mul_mat(&ad_x);
                let r2 = ad_x2.rank() as u8;
                let tr = ad_x.trace();
                *counts.entry((r1, r2, tr)).or_insert(0) += 1;
            }
        } else {
            let mut gram = BitMatrix64::zero(self.dim, self.dim);
            for i in 0..self.dim {
                for j in i..self.dim {
                    let tr = self.ad[i].mul_mat(&self.ad[j]).trace();
                    if tr != 0 {
                        gram.set(i, j, true);
                        gram.set(j, i, true);
                    }
                }
            }
            let killing_rank = gram.rank() as u8;
            let mut sq_trace_nonzeros = 0u8;
            for i in 0..self.dim {
                if self.ad[i].mul_mat(&self.ad[i]).trace() != 0 {
                    sq_trace_nonzeros = 1;
                    break;
                }
            }
            counts.insert((self.dim as u8, killing_rank, sq_trace_nonzeros), 1);
        }
        counts.into_iter().collect()
    }
}

pub fn derive_lie_algebra(m: usize, mult_table: &[[u8; 8]; 8]) -> LieAlgebraF2 {
    assert!(m <= 8, "m <= 8 required so End(A) fits in 64 bits");
    let nvars = m * m;
    let mut solver = StreamingLinearSolver64::new(nvars);

    for i in 0..m {
        for j in 0..m {
            let prod_ij = mult_table[i][j];
            for r in 0..m {
                let mut eq = 0u64;
                for k in 0..m {
                    if ((prod_ij >> k) & 1) != 0 {
                        eq ^= 1u64 << (r * m + k);
                    }
                }
                for k in 0..m {
                    if ((mult_table[i][k] >> r) & 1) != 0 {
                        eq ^= 1u64 << (k * m + j);
                    }
                }
                for k in 0..m {
                    if ((mult_table[k][j] >> r) & 1) != 0 {
                        eq ^= 1u64 << (k * m + i);
                    }
                }
                solver.add_equation(eq);
            }
        }
    }

    let (dim, basis_masks) = solver.extract_nullspace();
    if dim == 0 {
        return LieAlgebraF2 { dim: 0, ad: Vec::new(), p_map: [0; 64] };
    }

    let mut der_mats = Vec::with_capacity(dim);
    for b in 0..dim {
        let mut d_mat = BitMatrix64::zero(m, m);
        let mask = basis_masks[b];
        for r in 0..m {
            for c in 0..m {
                if ((mask >> (r * m + c)) & 1) != 0 {
                    d_mat.set(r, c, true);
                }
            }
        }
        der_mats.push(d_mat);
    }

    let mat_to_mask = |mat: &BitMatrix64| -> u64 {
        let mut mask = 0u64;
        for r in 0..m {
            for c in 0..m {
                if mat.get(r, c) {
                    mask |= 1u64 << (r * m + c);
                }
            }
        }
        mask
    };

    let mut pivot_bits = [0usize; 64];
    for b in 0..dim {
        for bit in 0..nvars {
            if ((basis_masks[b] >> bit) & 1) != 0 {
                let mut unique = true;
                for other in 0..dim {
                    if other != b && ((basis_masks[other] >> bit) & 1) != 0 {
                        unique = false;
                        break;
                    }
                }
                if unique {
                    pivot_bits[b] = bit;
                    break;
                }
            }
        }
    }

    let project_to_basis = |mask: u64| -> u64 {
        let mut coords = 0u64;
        for b in 0..dim {
            if ((mask >> pivot_bits[b]) & 1) != 0 {
                coords |= 1u64 << b;
            }
        }
        coords
    };

    let mut ad = vec![BitMatrix64::zero(dim, dim); dim];
    let mut p_map = [0u64; 64];

    for a in 0..dim {
        let d_a_sq = der_mats[a].mul_mat(&der_mats[a]);
        p_map[a] = project_to_basis(mat_to_mask(&d_a_sq));

        for b in 0..dim {
            let ab = der_mats[a].mul_mat(&der_mats[b]);
            let ba = der_mats[b].mul_mat(&der_mats[a]);
            let mut comm = BitMatrix64::zero(m, m);
            for r in 0..m {
                comm.rows[r] = ab.rows[r] ^ ba.rows[r];
            }
            let coords = project_to_basis(mat_to_mask(&comm));
            for k in 0..dim {
                if ((coords >> k) & 1) != 0 {
                    ad[a].set(k, b, true);
                }
            }
        }
    }

    LieAlgebraF2 { dim, ad, p_map }
}

/// Family 1: Deformed Divided-Power / Tensor Product Algebras (m = 6 or 7)
/// Allows derivations to move both UP and DOWN the filtration (cyclic/Frobenius wraps + cross products)
pub fn build_frobenius_deformed_algebra(m: usize, seed: u64) -> [[u8; 8]; 8] {
    let mut mult = [[0u8; 8]; 8];
    let mask = ((1u64 << m) - 1) as u8;
    // e0 = 1 (unit)
    for i in 0..m {
        mult[0][i] = 1 << i;
        mult[i][0] = 1 << i;
    }

    let family = seed & 3;
    let payload = seed >> 2;

    match family {
        0 => {
            // Deformed F_2[x, y] / (x^3 + a, y^2 + b) of dim 6: basis {1, x, x^2, y, xy, x^2y}
            // x = 1, x^2 = 2, y = 3, xy = 4, x^2y = 5
            mult[1][1] = 1 << 2; // x * x = x^2
            mult[1][3] = 1 << 4; // x * y = xy
            mult[3][1] = 1 << 4;
            mult[2][3] = 1 << 5; // x^2 * y = x^2y
            mult[3][2] = 1 << 5;
            mult[1][4] = 1 << 5; // x * xy = x^2y
            mult[4][1] = 1 << 5;

            // Deform x^3 (prod of 1 & 2), y^2 (prod of 3 & 3), and higher cross terms
            let a = (payload as u8) & mask;
            let b = ((payload >> 6) as u8) & mask;
            let c = ((payload >> 12) as u8) & mask;
            mult[1][2] = a;
            mult[2][1] = a;
            mult[2][2] = ((payload >> 18) as u8) & mask; // x^4
            mult[3][3] = b;
            mult[4][4] = c; // (xy)^2
            mult[2][4] = ((payload >> 24) as u8) & mask; // x^3 y
            mult[4][2] = mult[2][4];
            mult[3][4] = ((payload >> 30) as u8) & mask; // x y^2
            mult[4][3] = mult[3][4];
        }
        1 => {
            // Deformed Divided Power / Flag Algebra O_m(2) with non-commutative / cyclic feedback
            // e_1^2 = a, e_2^2 = b, e_3^2 = c, with standard binary index XOR/OR products
            let sq1 = (payload as u8) & mask;
            let sq2 = ((payload >> 6) as u8) & mask;
            let sq3 = ((payload >> 12) as u8) & mask;
            let twist = ((payload >> 18) as u8) & mask;

            for i in 1..m {
                for j in 1..m {
                    if (i & j) == 0 {
                        let k = i | j;
                        if k < m {
                            mult[i][j] ^= 1 << k;
                        } else {
                            mult[i][j] ^= twist;
                        }
                    } else if i == j {
                        mult[i][j] = match i {
                            1 => sq1,
                            2 => sq2,
                            3 => sq3,
                            _ => (sq1 ^ sq2) & mask,
                        };
                    }
                }
            }
        }
        2 => {
            // Non-associative / Lie-admissible or Crossed Frobenius extension of dim m
            // Specifically breaks commutativity on generators to yield non-standard derivation rings
            for i in 1..(m - 1) {
                mult[1][i] = 1 << (i + 1);
                mult[i][1] = (1 << (i + 1)) ^ (((payload >> (i * 4)) as u8) & mask);
            }
            mult[1][m - 1] = (payload as u8) & mask;
            mult[m - 1][1] = ((payload >> 6) as u8) & mask;
            mult[2][2] = ((payload >> 12) as u8) & mask;
            mult[2][3] = ((payload >> 18) as u8) & mask;
            mult[3][2] = ((payload >> 24) as u8) & mask;
        }
        _ => {
            // Tensor product of two 3D/4D local rings with coupled radical feedback
            // Basis: {1, u, u^2, v, v^2, uv}
            mult[1][1] = (1 << 2) ^ ((payload as u8) & mask);
            mult[3][3] = (1 << 4) ^ (((payload >> 6) as u8) & mask);
            mult[1][3] = 1 << 5;
            mult[3][1] = (1 << 5) ^ (((payload >> 12) as u8) & mask);
            mult[2][2] = ((payload >> 18) as u8) & mask;
            mult[4][4] = ((payload >> 24) as u8) & mask;
            mult[5][5] = ((payload >> 30) as u8) & mask;
        }
    }
    mult
}

/// Baseline verification: builds the 3D simple Lie algebra over F_2:
/// [e1, e2] = e3, [e2, e3] = e1, [e3, e1] = e2
pub fn build_simple_3d_f2() -> LieAlgebraF2 {
    let mut ad = vec![BitMatrix64::zero(3, 3); 3];
    // ad(e0): [e0, e1] = e2, [e0, e2] = e1
    ad[0].set(2, 1, true);
    ad[0].set(1, 2, true);
    // ad(e1): [e1, e0] = e2, [e1, e2] = e0
    ad[1].set(2, 0, true);
    ad[1].set(0, 2, true);
    // ad(e2): [e2, e0] = e1, [e2, e1] = e0
    ad[2].set(1, 0, true);
    ad[2].set(0, 1, true);

    LieAlgebraF2 { dim: 3, ad, p_map: [0; 64] }
}

pub fn format_sig(sig: &InvariantSig) -> String {
    let mut s = String::new();
    for (idx, &((r1, r2, tr), count)) in sig.iter().enumerate() {
        if idx > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!("({},{},{}):{}", r1, r2, tr, count));
    }
    s
}




fn build_matrix_subalgebra(m: usize, solver: &StreamingLinearSolver64) -> LieAlgebraF2 {
    let nvars = m * m;
    let (dim, basis_masks) = solver.extract_nullspace();
    if dim == 0 {
        return LieAlgebraF2 { dim: 0, ad: Vec::new(), p_map: [0; 64] };
    }

    let mut mats = Vec::with_capacity(dim);
    for b in 0..dim {
        let mut d_mat = BitMatrix64::zero(m, m);
        let mask = basis_masks[b];
        for r in 0..m {
            for c in 0..m {
                if ((mask >> (r * m + c)) & 1) != 0 {
                    d_mat.set(r, c, true);
                }
            }
        }
        mats.push(d_mat);
    }

    let mat_to_mask = |mat: &BitMatrix64| -> u64 {
        let mut mask = 0u64;
        for r in 0..m {
            for c in 0..m {
                if mat.get(r, c) {
                    mask |= 1u64 << (r * m + c);
                }
            }
        }
        mask
    };

    let mut pivot_bits = [0usize; 64];
    for b in 0..dim {
        for bit in 0..nvars {
            if ((basis_masks[b] >> bit) & 1) != 0 {
                let mut unique = true;
                for other in 0..dim {
                    if other != b && ((basis_masks[other] >> bit) & 1) != 0 {
                        unique = false;
                        break;
                    }
                }
                if unique {
                    pivot_bits[b] = bit;
                    break;
                }
            }
        }
    }

    let project_to_basis = |mask: u64| -> u64 {
        let mut coords = 0u64;
        for b in 0..dim {
            if ((mask >> pivot_bits[b]) & 1) != 0 {
                coords |= 1u64 << b;
            }
        }
        coords
    };

    let mut ad = vec![BitMatrix64::zero(dim, dim); dim];
    let mut p_map = [0u64; 64];

    for a in 0..dim {
        let d_a_sq = mats[a].mul_mat(&mats[a]);
        p_map[a] = project_to_basis(mat_to_mask(&d_a_sq));

        for b in 0..dim {
            let ab = mats[a].mul_mat(&mats[b]);
            let ba = mats[b].mul_mat(&mats[a]);
            let mut comm = BitMatrix64::zero(m, m);
            for r in 0..m {
                comm.rows[r] = ab.rows[r] ^ ba.rows[r];
            }
            let coords = project_to_basis(mat_to_mask(&comm));
            for k in 0..dim {
                if ((coords >> k) & 1) != 0 {
                    ad[a].set(k, b, true);
                }
            }
        }
    }

    LieAlgebraF2 { dim, ad, p_map }
}

pub fn derive_form_preserving_lie_algebra(m: usize, seed: u64) -> LieAlgebraF2 {
    let nvars = m * m;
    let mut solver = StreamingLinearSolver64::new(nvars);

    let mut b_mat = BitMatrix64::zero(m, m);
    let mode = seed & 3;
    let mut bits = seed >> 2;

    match mode {
        0 => {
            for i in 0..(m / 2) {
                b_mat.set(2 * i, 2 * i + 1, true);
                b_mat.set(2 * i + 1, 2 * i, true);
            }
            for i in 0..m {
                if (bits & 1) != 0 {
                    b_mat.set(i, i, true);
                }
                bits >>= 1;
            }
        }
        1 => {
            for i in 0..m {
                for j in i..m {
                    if (bits & 1) != 0 {
                        b_mat.set(i, j, true);
                        b_mat.set(j, i, true);
                    }
                    bits >>= 1;
                }
            }
        }
        _ => {
            for i in 0..m {
                for j in 0..m {
                    if (bits & 1) != 0 {
                        b_mat.set(i, j, true);
                    }
                    bits >>= 1;
                }
            }
        }
    }

    for r in 0..m {
        for c in 0..m {
            let mut eq = 0u64;
            for k in 0..m {
                if b_mat.get(k, c) {
                    eq ^= 1u64 << (r * m + k);
                }
                if b_mat.get(r, k) {
                    eq ^= 1u64 << (c * m + k);
                }
            }
            solver.add_equation(eq);
        }
    }

    build_matrix_subalgebra(m, &solver)
}

fn main() {
    println!("==================================================================");
    println!(" char2_lie_hunter: Characteristic 2 Simple Lie Algebra Sieve");
    println!("==================================================================");

    let mut catalog: Arc<Mutex<BTreeMap<(usize, InvariantSig), (usize, u64, LieAlgebraF2)>>> =
        Arc::new(Mutex::new(BTreeMap::new()));

    // 1. Seed known simple algebras explicitly
    let l3 = build_simple_3d_f2();
    let mut factors = Vec::new();
    l3.extract_simple_factors(&mut factors);
    {
        let mut global = catalog.lock().unwrap();
        for f in &factors {
            let sig = f.compute_invariant_signature();
            global.insert((f.dim, sig), (1, 0, f.clone()));
        }
    }

    let mut w2_mult = [[0u8; 8]; 8];
    for i in 0..4 {
        for j in 0..4 {
            if (i & j) == 0 {
                w2_mult[i][j] = 1 << (i | j);
            }
        }
    }
    let w2 = derive_lie_algebra(4, &w2_mult);
    factors.clear();
    w2.extract_simple_factors(&mut factors);
    {
        let mut global = catalog.lock().unwrap();
        for f in &factors {
            let sig = f.compute_invariant_signature();
            global.insert((f.dim, sig), (1, 1, f.clone()));
        }
    }

    // 2. Parallel Sieve across 16384 randomized seeds
    let num_threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let total_seeds: u64 = 16_384;
    println!("Launching {} worker threads across {} deformed algebra seeds...", num_threads, total_seeds);

    let handles: Vec<_> = (0..num_threads).map(|t_id| {
        let start_seed = (t_id as u64) * ((total_seeds + num_threads as u64 - 1) / num_threads as u64);
        let end_seed = ((t_id as u64 + 1) * ((total_seeds + num_threads as u64 - 1) / num_threads as u64)).min(total_seeds);
        let cat_ref = Arc::clone(&catalog);

        thread::spawn(move || {
            let mut local_map = BTreeMap::new();
            let mut local_factors = Vec::new();

            for s in start_seed..end_seed {
                let m_dim = 4 + ((s as usize) % 4);
                let seed = s.wrapping_mul(0x9E3779B97F4A7C15);

                let g = if (s & 1) == 0 {
                    let mult = build_frobenius_deformed_algebra(m_dim, seed >> 28);
                    derive_lie_algebra(m_dim, &mult)
                } else {
                    derive_form_preserving_lie_algebra(m_dim, seed >> 28)
                };

                if g.dim < 3 {
                    continue;
                }

                local_factors.clear();
                g.extract_simple_factors(&mut local_factors);

                for f in &local_factors {
                    let sig = f.compute_invariant_signature();
                    let entry = local_map.entry((f.dim, sig)).or_insert((0, s, f.clone()));
                    entry.0 += 1;
                }
            }

            let mut global = cat_ref.lock().unwrap();
            for (k, (cnt, first_seed, sample_alg)) in local_map {
                let entry = global.entry(k).or_insert((0, first_seed, sample_alg));
                entry.0 += cnt;
                if first_seed < entry.1 {
                    entry.1 = first_seed;
                }
            }
        })
    }).collect();

    for h in handles {
        h.join().unwrap();
    }

    let final_cat = catalog.lock().unwrap();
    println!("==================================================================");
    println!(" Sieve Complete: Discovered {} distinct simple Lie algebra isomorphism classes", final_cat.len());
    println!("==================================================================");

    for ((dim, sig), (hits, example_seed, alg)) in final_cat.iter() {
        println!(
            "  * dim = {:2} | hits = {:5} | seed = {:5} | p_map_nonzero = {} | sig = [{}]",
            dim,
            hits,
            example_seed,
            alg.p_map[0..*dim].iter().filter(|&&p| p != 0).count(),
            format_sig(sig)
        );
    }
}

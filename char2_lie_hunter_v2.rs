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

    /// Reduces ` basis ` into full RREF so each basis vector has a unique isolated pivot bit,
    /// returning `(rank, basis_vectors, pivot_cols)`.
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

    /// Computes [x, y] for bitmask vectors x, y in F_2^dim
    #[inline]
    pub fn bracket(&self, x: u64, y: u64) -> u64 {
        self.ad_of(x).mul_vec(y)
    }

    /// Evaluates x^{[2]} using Jacobson's char-2 rule: (u + v)^{[2]} = u^{[2]} + v^{[2]} + [u, v]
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

    /// Projects the Lie algebra onto its derived subalgebra g^{(1)} = [g, g].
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
        let (sub_dim, sub_basis, pivots) = solver.extract_clean_subspace_basis();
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
            // Note: [g, g] is a Lie ideal, though not necessarily closed under [2];
            // we project p_of(va) if it lands in [g, g].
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

    /// Quotients the Lie algebra by its center: g / Z(g).
    pub fn quotient_by_center(&self) -> Self {
        let (z_dim, z_basis) = self.center_nullspace();
        if z_dim == 0 {
            return self.clone();
        }
        if z_dim == self.dim {
            return Self { dim: 0, ad: Vec::new(), p_map: [0; 64] };
        }

        let mut z_solver = StreamingLinearSolver64::new(self.dim);
        for k in 0..z_dim {
            z_solver.add_equation(z_basis[k]);
        }
        let (_, z_rref, z_pivots) = z_solver.extract_clean_subspace_basis();

        let mut z_pivot_mask = 0u64;
        for k in 0..z_dim {
            z_pivot_mask |= 1u64 << z_pivots[k];
        }

        // Complementary basis consists of standard basis vectors e_c for c not in z_pivots
        let q_dim = self.dim - z_dim;
        let mut q_cols = [0usize; 64];
        let mut idx = 0;
        for c in 0..self.dim {
            if (z_pivot_mask & (1u64 << c)) == 0 {
                q_cols[idx] = c;
                idx += 1;
            }
        }

        // Canonical reduction modulo Z(g): clear all z_pivot bits using z_rref rows
        let reduce_mod_z = |mut vec: u64| -> u64 {
            for k in 0..z_dim {
                if ((vec >> z_pivots[k]) & 1) != 0 {
                    vec ^= z_rref[k];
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
            new_p[a] = reduce_mod_z(self.p_of(va));
            for b in 0..q_dim {
                let vb = 1u64 << q_cols[b];
                let comm = self.bracket(va, vb);
                let coords = reduce_mod_z(comm);
                for k in 0..q_dim {
                    if ((coords >> k) & 1) != 0 {
                        new_ad[a].set(k, b, true);
                    }
                }
            }
        }
        Self { dim: q_dim, ad: new_ad, p_map: new_p }
    }

    /// Iteratively passes to [g, g] and g / Z(g) until either dim < 3 or
    /// the algebra stabilizes at a perfect, centerless core.
    pub fn extract_simple_core(&self) -> Option<Self> {
        let mut curr = self.clone();
        loop {
            if curr.dim < 3 {
                return None;
            }
            let d_dim = curr.derived_dim();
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
        if curr.is_simple_meataxe(48, 0x9E3779B97F4A7C15) {
            Some(curr)
        } else {
            None
        }
    }

    fn spin_submodule(seed_vec: u64, generators: &[BitMatrix64], dim: usize) -> usize {
        let mut basis = StreamingLinearSolver64::new(dim);
        let mut queue = [0u64; 64];
        let mut q_head = 0usize;
        let mut q_tail = 0usize;

        basis.add_equation(seed_vec);
        queue[q_tail] = seed_vec;
        q_tail += 1;

        while q_head < q_tail {
            let v = queue[q_head];
            q_head += 1;
            for gen in generators {
                let img = gen.mul_vec(v);
                if basis.add_equation(img) {
                    if basis.rank == dim {
                        return dim;
                    }
                    queue[q_tail] = img;
                    q_tail += 1;
                }
            }
        }
        basis.rank
    }

    pub fn is_simple_meataxe(&self, trials: usize, mut rng_state: u64) -> bool {
        if self.dim <= 2 || self.center_dim() != 0 || self.derived_dim() != self.dim {
            return false;
        }

        let ad_t: Vec<BitMatrix64> = self.ad.iter().map(|m| m.transpose()).collect();

        let mut xorshift = || -> u64 {
            rng_state ^= rng_state << 13;
            rng_state ^= rng_state >> 7;
            rng_state ^= rng_state << 17;
            rng_state
        };

        let mask = if self.dim == 64 { !0u64 } else { (1u64 << self.dim) - 1 };

        for _ in 0..trials {
            let x1 = (xorshift() & mask).max(1);
            let x2 = (xorshift() & mask).max(1);
            let m1 = self.ad_of(x1);
            let m2 = self.ad_of(x2);

            let mut env_elem = m1.mul_mat(&m2);
            for r in 0..self.dim {
                env_elem.rows[r] ^= m1.rows[r];
            }

            let (nullity, ns_basis) = env_elem.right_nullspace();
            if nullity > 0 && nullity < self.dim {
                for k in 0..nullity {
                    let sub_dim = Self::spin_submodule(ns_basis[k], &self.ad, self.dim);
                    if sub_dim > 0 && sub_dim < self.dim {
                        return false;
                    }
                }
                let env_t = env_elem.transpose();
                let (t_nullity, t_basis) = env_t.right_nullspace();
                for k in 0..t_nullity {
                    let sub_dim = Self::spin_submodule(t_basis[k], &ad_t, self.dim);
                    if sub_dim > 0 && sub_dim < self.dim {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn compute_invariant_histogram(&self) -> InvariantSig {
        assert!(self.dim <= 16, "Exact 2^n histogram requires dim <= 16");
        let mut counts = BTreeMap::new();
        let total = 1u64 << self.dim;

        for x in 0..total {
            let ad_x = self.ad_of(x);
            let r1 = ad_x.rank() as u8;
            let ad_x2 = ad_x.mul_mat(&ad_x);
            let r2 = ad_x2.rank() as u8;
            let tr = ad_x.trace();
            *counts.entry((r1, r2, tr)).or_insert(0) += 1;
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

/// Generates a deformed 6-dimensional commutative algebra A over F_2 from a seed
/// (extending the divided-power / Frobenius structure with cross-terms in the maximal ideal)
fn build_deformed_commutative_algebra_m6(seed: u64) -> [[u8; 8]; 8] {
    let mut mult = [[0u8; 8]; 8];
    // e0 = 1 (unit)
    for i in 0..6 {
        mult[0][i] = 1 << i;
        mult[i][0] = 1 << i;
    }
    // Parameterize symmetric products among maximal ideal generators {e1, e2, e3, e4, e5}
    // landing in higher filtration layers {e3, e4, e5} to preserve associativity more often
    let mut bit_cursor = 0;
    for i in 1..=4 {
        for j in i..=4 {
            let mut prod = 0u8;
            for k in (j.max(3))..6 {
                if ((seed >> bit_cursor) & 1) != 0 {
                    prod |= 1 << k;
                }
                bit_cursor += 1;
            }
            mult[i][j] = prod;
            mult[j][i] = prod;
        }
    }
    mult
}

fn main() {
    println!("=== Testing Core Extraction on Non-Perfect / Central Extensions ===");
    // Build gl(3, F_2) / Z(gl(3, F_2)) = sl(3, F_2) = psl(3, F_2) (Simple of dim 8 over F_2, since I_3 has trace 1 != 0)
    // And test an algebra with outer derivations:
    let mut mult_w2 = [[0u8; 8]; 8];
    for i in 0..4 {
        mult_w2[0][i] = 1 << i;
        mult_w2[i][0] = 1 << i;
    }
    mult_w2[1][2] = 1 << 3;
    mult_w2[2][1] = 1 << 3;
    let w2 = derive_lie_algebra(4, &mult_w2);
    if let Some(core) = w2.extract_simple_core() {
        println!("W(2; 1) Simple Core Dim: {} | Signature: {:?}", core.dim, core.compute_invariant_histogram());
    }

    // Parallel Multi-Core Sieve across deformed 6D algebras (End(A) = 36 vars)
    let num_threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let total_seeds: u64 = 1 << 18; // 262,144 deformed algebras
    println!(
        "\n=== Launching Multi-Core Derivation Sieve ({} threads, {} algebras) ===",
        num_threads, total_seeds
    );

    let discovered: Arc<Mutex<BTreeMap<(usize, InvariantSig), (u64, usize)>>> =
        Arc::new(Mutex::new(BTreeMap::new()));

    let chunk_size = total_seeds / (num_threads as u64);
    let mut handles = Vec::new();

    for t in 0..num_threads {
        let start = (t as u64) * chunk_size;
        let end = if t == num_threads - 1 { total_seeds } else { start + chunk_size };
        let disc_clone = Arc::clone(&discovered);

        handles.push(thread::spawn(move || {
            for seed in start..end {
                let mult = build_deformed_commutative_algebra_m6(seed);
                let der_g = derive_lie_algebra(6, &mult);
                if der_g.dim >= 3 {
                    if let Some(core) = der_g.extract_simple_core() {
                        if core.dim <= 16 {
                            let sig = core.compute_invariant_histogram();
                            let mut map = disc_clone.lock().unwrap();
                            let entry = map.entry((core.dim, sig)).or_insert((seed, 0));
                            entry.1 += 1;
                        } else {
                            let mut map = disc_clone.lock().unwrap();
                            let entry = map.entry((core.dim, Vec::new())).or_insert((seed, 0));
                            entry.1 += 1;
                        }
                    }
                }
            }
        }));
    }

    for h in handles {
        h.join().unwrap();
    }

    let results = discovered.lock().unwrap();
    println!("\n=== Sieve Complete: Found {} Distinct Non-Isomorphic Simple Cores ===", results.len());
    for ((dim, sig), (example_seed, hits)) in results.iter() {
        println!(
            "-> Simple Core Dim: {:2} | Hits: {:6} | Example Seed: 0x{:05X} | Sig: {:?}",
            dim, hits, example_seed, sig
        );
    }
}

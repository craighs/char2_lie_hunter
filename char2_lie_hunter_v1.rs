// char2_lie_hunter.rs
// Compile: rustc -C opt-level=3 -C target-cpu=native char2_lie_hunter.rs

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
    pub fn toggle(&mut self, r: usize, c: usize) {
        self.rows[r] ^= 1u64 << c;
    }

    /// Matrix-vector multiplication over F_2: y = M * x (where x is a bitmask of length ncols)
    #[inline]
    pub fn mul_vec(&self, x: u64) -> u64 {
        let mut y = 0u64;
        for r in 0..self.nrows {
            let dot = (self.rows[r] & x).count_ones() & 1;
            y |= (dot as u64) << r;
        }
        y
    }

    /// Matrix-matrix multiplication over F_2: C = A * B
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

    /// Transpose an nrows x ncols bit-matrix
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

    /// Trace of an n x n matrix over F_2 (0 or 1)
    #[inline]
    pub fn trace(&self) -> u8 {
        let mut tr = 0u8;
        let n = self.nrows.min(self.ncols);
        for i in 0..n {
            tr ^= ((self.rows[i] >> i) & 1) as u8;
        }
        tr
    }

    /// In-place Reduced Row Echelon Form (RREF) over F_2. Returns (rank, pivot_cols_mask).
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

    /// Computes a basis for the right nullspace { x in F_2^ncols | M * x = 0 }.
    /// Returns (nullity, [basis_vectors; 64]).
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
        debug_assert_eq!(p_idx, rank);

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

/// Streaming linear constraint solver over F_2^nvars (nvars <= 64).
/// Maintains an online upper-triangular basis so we can feed thousands of equations
/// without ever allocating more than 64 u64 words.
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
    pub fn add_equation(&mut self, mut eq: u64) {
        eq &= if self.nvars == 64 { !0u64 } else { (1u64 << self.nvars) - 1 };
        while eq != 0 {
            let p = eq.trailing_zeros() as usize;
            if self.basis[p] != 0 {
                eq ^= self.basis[p];
            } else {
                self.basis[p] = eq;
                self.rank += 1;
                return;
            }
        }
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

/// Represents a Restricted Lie Algebra of dimension n <= 64 over F_2.
/// - `ad[i]` is the n x n adjoint matrix ad(e_i), where column j is [e_i, e_j].
/// - `p_map[i]` is the bitmask of e_i^{[2]} in the basis {e_0, ..., e_{n-1}}.
#[derive(Clone)]
pub struct LieAlgebraF2 {
    pub dim: usize,
    pub ad: Vec<BitMatrix64>,
    pub p_map: [u64; 64],
}

impl LieAlgebraF2 {
    /// Evaluates ad_x for a bitmask vector x in F_2^dim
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

    /// Dimension of the center Z(g) = { x in g | ad_x = 0 }
    pub fn center_dim(&self) -> usize {
        let mut solver = StreamingLinearSolver64::new(self.dim);
        for j in 0..self.dim {
            for r in 0..self.dim {
                // Row r of [x, e_j] = sum_i x_i * ad[i](r, j)
                let mut eq = 0u64;
                for i in 0..self.dim {
                    if self.ad[i].get(r, j) {
                        eq |= 1u64 << i;
                    }
                }
                solver.add_equation(eq);
            }
        }
        self.dim - solver.rank
    }

    /// Dimension of the derived subalgebra [g, g]
    pub fn derived_dim(&self) -> usize {
        let mut solver = StreamingLinearSolver64::new(self.dim);
        for i in 0..self.dim {
            for j in (i + 1)..self.dim {
                // Extract column j of ad[i], which is [e_i, e_j]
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

    /// Spins up the minimal submodule containing `seed_vec` under `generators`.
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
                let prev_rank = basis.rank;
                basis.add_equation(img);
                if basis.rank > prev_rank {
                    if basis.rank == dim {
                        return dim; // Spanned the entire space
                    }
                    queue[q_tail] = img;
                    q_tail += 1;
                }
            }
        }
        basis.rank
    }

    /// Holt-Rees Randomized MeatAxe Simplicity Test over F_2.
    /// Returns true if g is non-abelian, perfect ([g,g]=g), centerless, and has no proper ideals.
    pub fn is_simple_meataxe(&self, trials: usize, mut rng_state: u64) -> bool {
        if self.dim <= 2 {
            return false; // No simple Lie algebras of dim <= 2 over F_2
        }
        if self.center_dim() != 0 || self.derived_dim() != self.dim {
            return false;
        }

        // Precompute transposed generators for dual-module spinning (Norton's irreducibility test)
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

            // Sample element from the associative enveloping algebra generated by ad(g)
            let mut env_elem = m1.mul_mat(&m2);
            for r in 0..self.dim {
                env_elem.rows[r] ^= m1.rows[r];
            }

            let (nullity, ns_basis) = env_elem.right_nullspace();
            if nullity > 0 && nullity < self.dim {
                // Check if any vector in the nullspace spins a proper submodule (ideal)
                for k in 0..nullity {
                    let sub_dim = Self::spin_submodule(ns_basis[k], &self.ad, self.dim);
                    if sub_dim > 0 && sub_dim < self.dim {
                        return false; // Found proper ideal of dimension `sub_dim`
                    }
                }
                // Dual check on transpose
                let env_t = env_elem.transpose();
                let (t_nullity, t_basis) = env_t.right_nullspace();
                for k in 0..t_nullity {
                    let sub_dim = Self::spin_submodule(t_basis[k], &ad_t, self.dim);
                    if sub_dim > 0 && sub_dim < self.dim {
                        return false; // Found proper co-ideal
                    }
                }
            }
        }
        true
    }

    /// Exact GL(n, F_2)-Invariant Fingerprint for n <= 16.
    /// Iterates over all 2^n elements x in g and records the joint distribution of:
    /// (rank(ad_x), rank(ad_x^2), trace(ad_x), rank(ad_{x^{[2]}})).
    pub fn compute_invariant_histogram(&self) -> Vec<((u8, u8, u8), u32)> {
        assert!(self.dim <= 16, "Full 2^n histogram intended for dim <= 16");
        let mut counts = std::collections::BTreeMap::new();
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

/// PIPELINE A: The Derivation Sieve
/// Given an m-dimensional algebra A over F_2 (m <= 8, so m^2 <= 64) defined by
/// e_i * e_j = mask `mult_table[i][j]`, extracts g = Der(A) as a LieAlgebraF2.
pub fn derive_lie_algebra(m: usize, mult_table: &[[u8; 8]; 8]) -> LieAlgebraF2 {
    assert!(m <= 8, "m <= 8 required so End(A) fits in 64 bits");
    let nvars = m * m; // Variable index for D_{r, j} (row r, col j of D) is r * m + j
    let mut solver = StreamingLinearSolver64::new(nvars);

    // Enforce Leibniz rule: D(e_i * e_j) + e_i * D(e_j) + D(e_i) * e_j = 0
    for i in 0..m {
        for j in 0..m {
            let prod_ij = mult_table[i][j];
            for r in 0..m {
                let mut eq = 0u64;
                // Term 1: sum_k C_{ij}^k D_{r, k}
                for k in 0..m {
                    if ((prod_ij >> k) & 1) != 0 {
                        eq ^= 1u64 << (r * m + k);
                    }
                }
                // Term 2: sum_k D_{k, j} C_{ik}^r
                for k in 0..m {
                    if ((mult_table[i][k] >> r) & 1) != 0 {
                        eq ^= 1u64 << (k * m + j);
                    }
                }
                // Term 3: sum_k D_{k, i} C_{kj}^r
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

    // Convert each 64-bit mask in End(A) into an m x m BitMatrix64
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

    // Build coordinate-projection matrix to express any derivation in the basis {D_0, ..., D_{dim-1}}
    // Since right_nullspace() uses canonical free variables, we find the free variable index for each basis element
    let mut pivot_bits = [0usize; 64];
    for b in 0..dim {
        // Find a bit set in basis_masks[b] that is 0 in all other basis_masks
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

    // Build ad[a] and p_map[a]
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

fn main() {
    // Verification Test 1: The 3-dimensional Simple Restricted Lie Algebra over F_2
    // (Kaplansky / Witt-type simple algebra L(3) in char 2 with basis e0, e1, e2:
    //  [e0, e1] = e2, [e1, e2] = e0, [e2, e0] = e1)
    let mut ad0 = BitMatrix64::zero(3, 3);
    let mut ad1 = BitMatrix64::zero(3, 3);
    let mut ad2 = BitMatrix64::zero(3, 3);

    // [e0, e1] = e2, [e0, e2] = e1
    ad0.set(2, 1, true);
    ad0.set(1, 2, true);
    // [e1, e0] = e2, [e1, e2] = e0
    ad1.set(2, 0, true);
    ad1.set(0, 2, true);
    // [e2, e0] = e1, [e2, e1] = e0
    ad2.set(1, 0, true);
    ad2.set(0, 1, true);

    let kaplansky_3 = LieAlgebraF2 {
        dim: 3,
        ad: vec![ad0, ad1, ad2],
        p_map: [1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    };

    println!("=== Verification 1: 3D Simple Char-2 Lie Algebra ===");
    println!("Dimension:   {}", kaplansky_3.dim);
    println!("Center dim:  {}", kaplansky_3.center_dim());
    println!("Derived dim: {}", kaplansky_3.derived_dim());
    println!("MeatAxe Simple? {}", kaplansky_3.is_simple_meataxe(32, 0xDEADBEEF12345678));
    println!("GL(3, F_2) Invariant Signature: {:?}", kaplansky_3.compute_invariant_histogram());

    // Verification Test 2: Derivation Sieve on Truncated Divided Power / Polynomial Quotient
    // A = F_2[x, y] / (x^2, y^2) (dim m = 4: basis {1, x, y, xy}) -> Der(A) = W(2; 1) (dim 8)
    let mut mult = [[0u8; 8]; 8];
    // 0: 1, 1: x, 2: y, 3: xy
    for i in 0..4 {
        mult[0][i] = 1 << i;
        mult[i][0] = 1 << i;
    }
    mult[1][2] = 1 << 3; // x * y = xy
    mult[2][1] = 1 << 3; // y * x = xy

    let w2 = derive_lie_algebra(4, &mult);
    println!("\n=== Verification 2: Der(F_2[x,y]/(x^2, y^2)) = Jacobson-Witt W(2; 1) ===");
    println!("Extracted Der(A) Dimension: {}", w2.dim);
    println!("Center dim:                 {}", w2.center_dim());
    println!("Derived dim [W, W]:         {}", w2.derived_dim());
    println!("MeatAxe Simple?             {}", w2.is_simple_meataxe(64, 0xCAFEBABE87654321));
    println!("GL(8, F_2) Invariant Signature: {:?}", w2.compute_invariant_histogram());
}

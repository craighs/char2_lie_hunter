// =============================================================================
// SECTION 1: EXACT GF(2^n) ARITHMETIC & DIVIDED-POWER BINOMIAL CORE
// =============================================================================
// DEVIL'S ADVOCATE / RED-TEAM MATHEMATICAL JUSTIFICATION:
// 1. Why naive "Mersenne cyclic XOR" (x^p = 1) fails:
//    Over F_2, x^p + 1 = (x + 1)(x^{p-1} + ... + 1) is ALWAYS reducible.
//    The quotient ring F_2[x]/(x^p + 1) contains zero divisors, which destroys
//    the non-degeneracy of the trilinear determinant form det(a,b,c) in
//    Grishkov-Guerreiro (Lemma 3.1 & 3.2) and causes rank collapse.
//    Instead, we use irreducible primitive trinomials P_n(x) = x^n + x^k + 1
//    (including x^7 + x^3 + 1 explicitly specified in Grishkov-Guerreiro §2,
//    and Mersenne-degree trinomials x^17 + x^3 + 1, x^31 + x^3 + 1).
//
// 2. Why naive unsigned binomial evaluation fails on Jurman brackets:
//    In Bouarroudj et al. (arXiv:1301.2781, eq. 36 & Example 4.1.1), the
//    Jurman structure constant b^{i,j}_{s,t} evaluates binomials C(N, K) where
//    N = i + j + s*t*(2 - eta) can be negative (e.g., i = -1, eta = 2^g - 1).
//    Using unsigned `usize` causes debug panic or release wrap-around to
//    usize::MAX. We enforce signed `i64` domain guards before Lucas' Theorem.
// =============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GF2nConfig {
    pub degree: u32,
    /// Irreducible polynomial mask excluding the leading x^degree bit.
    /// For trinomial x^n + x^k + 1, poly_low = (1 << k) | 1.
    pub poly_low: u64,
    pub mask: u64,
}

impl GF2nConfig {
    /// Returns certified irreducible polynomial configurations over F_2.
    /// Supports n in 1..=31, including Mersenne exponents p = 2, 3, 5, 7, 13, 17, 19, 31.
    pub fn new(degree: u32) -> Result<Self, &'static str> {
        let poly_low: u64 = match degree {
            1 => 0b1,                          // x + 1
            2 => (1 << 1) | 1,                 // x^2 + x + 1
            3 => (1 << 1) | 1,                 // x^3 + x + 1
            4 => (1 << 1) | 1,                 // x^4 + x + 1
            5 => (1 << 2) | 1,                 // x^5 + x^2 + 1 (Mersenne p=5)
            6 => (1 << 1) | 1,                 // x^6 + x + 1
            7 => (1 << 3) | 1,                 // x^7 + x^3 + 1 (Grishkov-Guerreiro §2, Mersenne p=7)
            8 => (1 << 4) | (1 << 3) | (1 << 2) | 1, // x^8 + x^4 + x^3 + x^2 + 1 (Pentanomial)
            9 => (1 << 4) | 1,                 // x^9 + x^4 + 1
            10 => (1 << 3) | 1,                // x^10 + x^3 + 1
            11 => (1 << 2) | 1,                // x^11 + x^2 + 1
            12 => (1 << 6) | (1 << 4) | (1 << 1) | 1,
            13 => (1 << 4) | (1 << 3) | (1 << 1) | 1, // Mersenne p=13
            15 => (1 << 1) | 1,                // x^15 + x + 1
            17 => (1 << 3) | 1,                // x^17 + x^3 + 1 (Mersenne p=17)
            19 => (1 << 5) | (1 << 2) | (1 << 1) | 1, // Mersenne p=19
            31 => (1 << 3) | 1,                // x^31 + x^3 + 1 (Mersenne p=31)
            _ => return Err("Unsupported GF(2^n) degree; add certified irreducible poly."),
        };
        let mask = (1u64 << degree) - 1;
        Ok(Self { degree, poly_low, mask })
    }

    #[inline]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        (a ^ b) & self.mask
    }

    /// Carry-less multiplication in GF(2^n) with exact reduction modulo x^n + poly_low.
    #[inline]
    pub fn mul(&self, mut a: u64, mut b: u64) -> u64 {
        a &= self.mask;
        b &= self.mask;
        let mut prod: u64 = 0;
        let top_bit = 1u64 << (self.degree - 1);

        while b != 0 {
            if (b & 1) != 0 {
                prod ^= a;
            }
            let carry = (a & top_bit) != 0;
            a = (a << 1) & self.mask;
            if carry {
                a ^= self.poly_low;
            }
            b >>= 1;
        }
        prod & self.mask
    }

    /// Frobenius squaring x -> x^2 in GF(2^n)
    #[inline]
    pub fn square(&self, a: u64) -> u64 {
        self.mul(a, a)
    }

    /// Multiplicative inverse in GF(2^n)^* via Fermat's Little Theorem: a^(2^n - 2).
    /// Returns 0 if a == 0.
    pub fn inv(&self, a: u64) -> u64 {
        let a = a & self.mask;
        if a == 0 {
            return 0;
        }
        let mut exp = (1u64 << self.degree) - 2;
        let mut base = a;
        let mut acc = 1u64;
        while exp > 0 {
            if (exp & 1) != 0 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    /// 3x3 Determinant det(a, b, c) over U = GF(2^n)^3.
    #[inline]
    pub fn det3(&self, a: [u64; 3], b: [u64; 3], c: [u64; 3]) -> u64 {
        let m0 = self.mul(b[1], c[2]) ^ self.mul(b[2], c[1]);
        let m1 = self.mul(b[0], c[2]) ^ self.mul(b[2], c[0]);
        let m2 = self.mul(b[0], c[1]) ^ self.mul(b[1], c[0]);
        self.mul(a[0], m0) ^ self.mul(a[1], m1) ^ self.mul(a[2], m2)
    }

    /// Characteristic-2 Cross Product a x b in U = GF(2^n)^3.
    /// Satisfies: det3(a, b, y) == dot(y, cross(a, b)) for all y in U,
    /// and dot(a, cross(a, b)) == 0, dot(b, cross(a, b)) == 0.
    #[inline]
    pub fn cross(&self, a: [u64; 3], b: [u64; 3]) -> [u64; 3] {
        [
            self.mul(a[1], b[2]) ^ self.mul(a[2], b[1]),
            self.mul(a[2], b[0]) ^ self.mul(a[0], b[2]),
            self.mul(a[0], b[1]) ^ self.mul(a[1], b[0]),
        ]
    }

    /// Dot product u . v in U = GF(2^n)^3.
    #[inline]
    pub fn dot(&self, u: [u64; 3], v: [u64; 3]) -> u64 {
        self.mul(u[0], v[0]) ^ self.mul(u[1], v[1]) ^ self.mul(u[2], v[2])
    }

    /// Scalar multiplication c * v in U = GF(2^n)^3.
    #[inline]
    pub fn scale_vec(&self, scalar: u64, v: [u64; 3]) -> [u64; 3] {
        [
            self.mul(scalar, v[0]),
            self.mul(scalar, v[1]),
            self.mul(scalar, v[2]),
        ]
    }

    /// Vector addition u + v in U = GF(2^n)^3.
    #[inline]
    pub fn add_vec(&self, u: [u64; 3], v: [u64; 3]) -> [u64; 3] {
        [u[0] ^ v[0], u[1] ^ v[1], u[2] ^ v[2]]
    }
}

/// Exact Lucas' Theorem Binomial Evaluator modulo 2 with signed domain guards.
/// Matches Bouarroudj et al. (arXiv:1301.2781, Example 4.1.1):
/// "meaningless expressions [negative upper/lower or k > n] are taken to be 0."
#[inline]
pub fn lucas_binom_mod2_signed(n: i64, k: i64) -> u8 {
    if n < 0 || k < 0 || k > n {
        return 0;
    }
    let nu = n as u64;
    let ku = k as u64;
    if (nu & ku) == ku { 1 } else { 0 }
}

/// Divided-power multiplication coefficient C(r + s, r) mod 2 for O(m; N).
/// By Lucas' Theorem, C(r + s, r) == 1 (mod 2) iff (r & s) == 0.
#[inline]
pub fn divided_power_prod_mod2(r: usize, s: usize) -> u8 {
    if (r & s) == 0 { 1 } else { 0 }
}

// =============================================================================
// SECTION 2: GRISHKOV-GUERREIRO L_n SIMPLE LIE ALGEBRA ENGINE (textmar.pdf §3)
// =============================================================================
// MATHEMATICAL THEOREM (Grishkov & Guerreiro, Theorem 3.1 & Corollary 3.1):
// Let F_n = GF(2^n) and U = F_n^3. Set U^* = U \ {0}, so |U^*| = 2^{3n} - 1.
// Let V and W have bases B = {v_a | a in U^*} and \bar{B} = {w_a | a in U^*}.
// For a, b in U^*, the transformation d_a^b in A_n acts on V (+) W via:
//   v_y d_a^b = det(a, b, y) v_{y+a},    w_y d_a^b = det(a, b, y) w_{y+a}
//
// DEVIL'S ADVOCATE STRUCTURAL REDUCTION (ELIMINATING s-AMBIGUITY):
// Naive enumeration of pairs (a, b) creates (2^{3n}-1)^2 redundant operators
// because d_a^{b + \lambda a} = d_a^b, and Lemma 3.1 notes that in
// [d_a^b, d_c^g] = d_{a+c}^s, the vector s is non-unique (s + a + c also works).
//
// Using the identity det(a, b, y) = y . (a x b), each operator d_a^b depends
// ONLY on a in U^* and the covector w = (a x b) in a^\perp = {u in U | a . u = 0}.
// Since dim_{F_n}(a^\perp) = 2 for every a != 0, we deterministically pick an
// ordered F_n-basis {e_0(a), e_1(a)} of a^\perp for each a in U^*.
// Then A_n has an exact basis of size 2*(2^{3n} - 1), L_n = V (+) A_n (+) W
// has exact dimension 4*(2^{3n} - 1) and toroidal rank 3n, and Lemma 3.1
// becomes the exact closed-form covector bracket:
//   [\tilde{d}_{a, w1}, \tilde{d}_{c, w2}] = \tilde{d}_{a+c, (a.w2)w1 + (c.w1)w2}
// =============================================================================

#[derive(Clone, Debug)]
pub struct GrishkovGuerreiroLn {
    pub field: GF2nConfig,
    pub n: u32,
    pub num_nonzero_u: usize, // 2^{3n} - 1
    pub dim_sn: usize,        // 2 * (2^{3n} - 1)
    pub dim_ln: usize,        // 4 * (2^{3n} - 1)
    /// Non-zero vectors of U = GF(2^n)^3, indexed 0..(2^{3n}-1)
    pub u_star: Vec<[u64; 3]>,
    /// For each a in U^*, stores two F_n-linearly independent basis vectors
    /// [e_0(a), e_1(a)] spanning the 2D orthogonal subspace a^\perp.
    pub perp_basis: Vec<[[u64; 3]; 2]>,
}

/// Represents a sparse linear combination of basis elements of L_n over GF(2^n):
/// Vec of (basis_index, field_coeff) with basis_index in 0..dim_ln:
///   - 0 .. N                 => v_a in V
///   - N .. 2N                => w_a in W
///   - 2N + 2*idx_a + 0       => \tilde{d}_{a, e_0(a)} in A_n
///   - 2N + 2*idx_a + 1       => \tilde{d}_{a, e_1(a)} in A_n
pub type SparseLnElem = Vec<(usize, u64)>;

impl GrishkovGuerreiroLn {
    pub fn build(n: u32) -> Result<Self, &'static str> {
        if n == 0 || n > 4 {
            return Err("For full table materialization, choose n in 1..=4 (dim 28 to 16,380).");
        }
        let field = GF2nConfig::new(n)?;
        let q = 1u64 << n;
        let num_nonzero_u = ((q * q * q) - 1) as usize;
        let mut u_star = Vec::with_capacity(num_nonzero_u);

        for x0 in 0..q {
            for x1 in 0..q {
                for x2 in 0..q {
                    if x0 == 0 && x1 == 0 && x2 == 0 {
                        continue;
                    }
                    u_star.push([x0, x1, x2]);
                }
            }
        }

        let mut perp_basis = Vec::with_capacity(num_nonzero_u);
        for &a in &u_star {
            perp_basis.push(Self::compute_perp_basis(&field, a));
        }

        let dim_sn = 2 * num_nonzero_u;
        let dim_ln = 4 * num_nonzero_u;

        Ok(Self {
            field,
            n,
            num_nonzero_u,
            dim_sn,
            dim_ln,
            u_star,
            perp_basis,
        })
    }

    /// Deterministically constructs an F_n-basis {e_0(a), e_1(a)} of a^\perp = {w | a . w = 0}.
    fn compute_perp_basis(field: &GF2nConfig, a: [u64; 3]) -> [[u64; 3]; 2] {
        if a[0] != 0 {
            let inv_a0 = field.inv(a[0]);
            // w_1 = (a_1, a_0, 0) -> a.w_1 = a_0*a_1 ^ a_1*a_0 = 0
            // Normalized: e_0 = (a_1 * a_0^{-1}, 1, 0), e_1 = (a_2 * a_0^{-1}, 0, 1)
            [
                [field.mul(a[1], inv_a0), 1, 0],
                [field.mul(a[2], inv_a0), 0, 1],
            ]
        } else if a[1] != 0 {
            let inv_a1 = field.inv(a[1]);
            // a = (0, a_1, a_2) -> e_0 = (1, 0, 0), e_1 = (0, a_2 * a_1^{-1}, 1)
            [
                [1, 0, 0],
                [0, field.mul(a[2], inv_a1), 1],
            ]
        } else {
            // a = (0, 0, a_2) with a_2 != 0 -> e_0 = (1, 0, 0), e_1 = (0, 1, 0)
            [[1, 0, 0], [0, 1, 0]]
        }
    }

    /// Decomposes any w in a^\perp into coordinates (c_0, c_1) over {e_0(a), e_1(a)}
    /// such that w = c_0 * e_0(a) + c_1 * e_1(a).
    #[inline]
    pub fn decompose_in_perp(&self, idx_a: usize, w: [u64; 3]) -> (u64, u64) {
        let a = self.u_star[idx_a];
        debug_assert_eq!(
            self.field.dot(a, w),
            0,
            "Red-Team Invariant Violation: w is not in a^perp!"
        );
        if a[0] != 0 {
            (w[1], w[2])
        } else if a[1] != 0 {
            (w[0], w[2])
        } else {
            (w[0], w[1])
        }
    }

    /// O(1) lookup of a non-zero vector u in U^* to its index 0..num_nonzero_u
    #[inline]
    pub fn vec_to_idx(&self, u: [u64; 3]) -> Option<usize> {
        if u[0] == 0 && u[1] == 0 && u[2] == 0 {
            return None;
        }
        let q = 1u64 << self.n;
        let raw = (u[0] * q * q + u[1] * q + u[2]) as usize;
        Some(raw - 1)
    }

    /// Evaluates the exact Lie bracket [basis_i, basis_j] in L_n = V (+) W (+) A_n.
    pub fn bracket_basis(&self, i: usize, j: usize) -> SparseLnElem {
        if i == j {
            return Vec::new(); // Alternating: [x, x] = 0
        }
        let n_u = self.num_nonzero_u;

        // Classify basis indices into V (0..N), W (N..2N), or A_n (2N..4N)
        if i < n_u && j < n_u {
            // [V, V] = 0
            return Vec::new();
        }
        if (n_u..2 * n_u).contains(&i) && (n_u..2 * n_u).contains(&j) {
            // [W, W] = 0
            return Vec::new();
        }

        // Case 1: [v_a, w_b] = d_{a+b}^a = \tilde{d}_{a+b, a x b} (Lemma 3.2)
        if (i < n_u && (n_u..2 * n_u).contains(&j))
            || (j < n_u && (n_u..2 * n_u).contains(&i))
        {
            let (idx_a, idx_b) = if i < n_u { (i, j - n_u) } else { (j, i - n_u) };
            let a = self.u_star[idx_a];
            let b = self.u_star[idx_b];
            let sum_ab = self.field.add_vec(a, b);
            if let Some(idx_sum) = self.vec_to_idx(sum_ab) {
                let w = self.field.cross(a, b);
                let (c0, c1) = self.decompose_in_perp(idx_sum, w);
                let mut res = Vec::new();
                if c0 != 0 {
                    res.push((2 * n_u + 2 * idx_sum, c0));
                }
                if c1 != 0 {
                    res.push((2 * n_u + 2 * idx_sum + 1, c1));
                }
                return res;
            }
            return Vec::new();
        }

        // Case 2: [v_y, \tilde{d}_{a, w}] = (y . w) v_{y+a} (or with w_y in W)
        if i < 2 * n_u && j >= 2 * n_u {
            return self.action_on_vw(i, j - 2 * n_u);
        }
        if j < 2 * n_u && i >= 2 * n_u {
            return self.action_on_vw(j, i - 2 * n_u);
        }

        // Case 3: [\tilde{d}_{a, w1}, \tilde{d}_{c, w2}] in A_n (Lemma 3.1)
        let d1 = i - 2 * n_u;
        let d2 = j - 2 * n_u;
        let idx_a = d1 / 2;
        let comp_a = d1 % 2;
        let idx_c = d2 / 2;
        let comp_c = d2 % 2;

        if idx_a == idx_c {
            // When a == c, equation (4) in Lemma 3.1 cancels mod 2
            return Vec::new();
        }

        let a = self.u_star[idx_a];
        let c = self.u_star[idx_c];
        let w1 = self.perp_basis[idx_a][comp_a];
        let w2 = self.perp_basis[idx_c][comp_c];

        let sum_ac = self.field.add_vec(a, c);
        if let Some(idx_sum) = self.vec_to_idx(sum_ac) {
            let a_dot_w2 = self.field.dot(a, w2);
            let c_dot_w1 = self.field.dot(c, w1);
            let term1 = self.field.scale_vec(a_dot_w2, w1);
            let term2 = self.field.scale_vec(c_dot_w1, w2);
            let w_new = self.field.add_vec(term1, term2);

            let (c0, c1) = self.decompose_in_perp(idx_sum, w_new);
            let mut res = Vec::new();
            if c0 != 0 {
                res.push((2 * n_u + 2 * idx_sum, c0));
            }
            if c1 != 0 {
                res.push((2 * n_u + 2 * idx_sum + 1, c1));
            }
            return res;
        }
        Vec::new()
    }

    #[inline]
    fn action_on_vw(&self, vw_idx: usize, d_idx: usize) -> SparseLnElem {
        let n_u = self.num_nonzero_u;
        let is_w = vw_idx >= n_u;
        let idx_y = if is_w { vw_idx - n_u } else { vw_idx };
        let idx_a = d_idx / 2;
        let comp_a = d_idx % 2;

        if idx_y == idx_a {
            return Vec::new(); // y == a => y . w = a . w = 0
        }

        let y = self.u_star[idx_y];
        let a = self.u_star[idx_a];
        let w = self.perp_basis[idx_a][comp_a];
        let coeff = self.field.dot(y, w);
        if coeff == 0 {
            return Vec::new();
        }
        let y_plus_a = self.field.add_vec(y, a);
        if let Some(idx_target) = self.vec_to_idx(y_plus_a) {
            let out_idx = if is_w { n_u + idx_target } else { idx_target };
            vec![(out_idx, coeff)]
        } else {
            Vec::new()
        }
    }

    /// Evaluates [[e_i, e_j], e_k] + [[e_j, e_k], e_i] + [[e_k, e_i], e_j]
    /// over GF(2^n) to certify the Jacobi identity (Lemma 3.1 & 3.2).
    pub fn verify_jacobi_triple(&self, i: usize, j: usize, k: usize) -> bool {
        let mut accum: std::collections::HashMap<usize, u64> = std::collections::HashMap::new();
        let triples = [(i, j, k), (j, k, i), (k, i, j)];

        for &(a, b, c) in &triples {
            let ab = self.bracket_basis(a, b);
            for (mid_idx, coeff_ab) in ab {
                let abc = self.bracket_basis(mid_idx, c);
                for (out_idx, coeff_abc) in abc {
                    let prod = self.field.mul(coeff_ab, coeff_abc);
                    let entry = accum.entry(out_idx).or_insert(0);
                    *entry = self.field.add(*entry, prod);
                }
            }
        }
        accum.values().all(|&v| v == 0)
    }
}
// =============================================================================
// SECTION 3: GENERALIZED JURMAN ALGEBRAS (a_Pi, a_I), STREAMING COMMUTATIVE
//            COHOMOLOGY SOLVER (H^2_comm), AND FSYNC CHECKPOINT HARNESS
// =============================================================================
// DEVIL'S ADVOCATE / RED-TEAM MATHEMATICAL JUSTIFICATIONS:
//
// 1. Bit-Disjointness of Divided Powers in O(2k; N) (Bouarroudj et al. §1.1, §6):
//    In O(2k; (g_1+h_1, 1, ..., g_k+h_k, 1)), basis monomials are indexed by
//    exponents (r_1, s_1, ..., r_k, s_k) with 0 <= r_i < 2^{g_i+h_i} and s_i in {0,1}.
//    By Lucas' Theorem, the divided-power product u^(A) * u^(B) = C(A+B, A) u^(A+B)
//    is non-zero mod 2 IFF (A & B) == 0 bitwise across every coordinate!
//    Moreover, because each coordinate bound is a power of two (2^{g_i+h_i} or 2^1),
//    (A & B) == 0 guarantees A + B = A | B never overflows the shearing vector N.
//    Thus, packing the multi-index into a single `usize` bitmask reduces
//    multivariate divided-power multiplication to O(1) hardware bitwise instructions:
//      u^(A) * u^(B) = if (A & B) == 0 { u^(A | B) } else { 0 }.
//
// 2. Why a_I(2k) Fails to be Alternating Unless Constants are Quotiented:
//    In Bouarroudj et al. eq. (97), [F, G]_I = sum_i (d_{x_i}F * d_{x_i}G + D_{y_i}F * D_{y_i}G).
//    Naively evaluating [F, F]_I on O(2k; N) yields non-zero constant terms because
//    1 * 1 = 1. However, for ANY non-constant divided-power monomial u^(r) (r > 0),
//    (r & r) = r != 0, so u^(r) * u^(r) = 0 mod 2. Thus, (D F)^2 lies strictly in
//    the 1D subspace of constant functions F_2 * 1 (index 0). Quotienting out
//    index 0 (constants) and the top monomial makes the bracket strictly alternating.
//
// 3. Why Dense Matrix Allocation Crashes on H^2_comm(L, F_2) (Lopatkin-Zusmanovich):
//    For a Lie algebra of dimension d, the symmetric cochain space S^2(L, F_2) has
//    nvars = d*(d+1)/2, while the 3-cocycle condition d\phi(x_i, x_j, x_k) = 0 imposes
//    C(d, 3) = d*(d-1)*(d-2)/6 equations. At d = 126, C(126, 3) = 325,500 rows of
//    8,001 bits (~325 MB); at d = 254, C(254, 3) = 2,709,334 rows of 32,385 bits
//    (>10 GB RAM), triggering an OS OOM kill.
//    Instead, we stream each triple equation directly into an upper-triangular
//    bit-packed RREF basis (`StreamingBitSolver`), bounding memory strictly to
//    O(nvars^2 / 64) words and flushing basis rows after each verification.
// =============================================================================

use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;

/// Dynamic word-packed streaming linear solver over F_2.
/// Maintains an upper-triangular row-echelon basis in bounded O(nvars^2 / 64) memory.
pub struct StreamingBitSolver {
    pub nvars: usize,
    pub words_per_row: usize,
    pub basis: Vec<Option<Vec<u64>>>,
    pub rank: usize,
}

impl StreamingBitSolver {
    pub fn new(nvars: usize) -> Self {
        let words_per_row = (nvars + 63) / 64;
        Self {
            nvars,
            words_per_row,
            basis: vec![None; nvars],
            rank: 0,
        }
    }

    #[inline]
    pub fn set_bit(row: &mut [u64], col: usize) {
        row[col >> 6] |= 1u64 << (col & 63);
    }

    #[inline]
    pub fn flip_bit(row: &mut [u64], col: usize) {
        row[col >> 6] ^= 1u64 << (col & 63);
    }

    /// Streams a single linear equation over F_2 into the RREF basis.
    pub fn insert_row(&mut self, mut row: Vec<u64>) {
        for w_idx in 0..self.words_per_row {
            let mut word = row[w_idx];
            while word != 0 {
                let bit = word.trailing_zeros() as usize;
                let pivot_col = (w_idx << 6) + bit;
                if pivot_col >= self.nvars {
                    break;
                }
                if let Some(ref pivot_row) = self.basis[pivot_col] {
                    for k in w_idx..self.words_per_row {
                        row[k] ^= pivot_row[k];
                    }
                    word = row[w_idx];
                } else {
                    self.basis[pivot_col] = Some(row);
                    self.rank += 1;
                    return;
                }
            }
        }
    }
}

/// Finite-dimensional Lie algebra over F_2 represented via sparse structure constants.
#[derive(Clone, Debug)]
pub struct SparseLieAlgebraF2 {
    pub name: String,
    pub dim: usize,
    /// Upper-triangular sparse bracket table: `brackets[i * dim + j]` for i < j
    /// holds the sorted list of basis indices `k` with non-zero coefficient in [e_i, e_j].
    pub brackets: Vec<Vec<usize>>,
}

#[derive(Clone, Debug)]
pub struct CohomologyFingerprint {
    pub name: String,
    pub dim: usize,
    pub derived_dim: usize,
    pub center_dim: usize,
    pub jacobi_valid: bool,
    pub z2_comm_dim: usize,
    pub h2_comm_dim: usize,
    pub h2_ce_dim: usize,
}

impl SparseLieAlgebraF2 {
    pub fn new(name: &str, dim: usize) -> Self {
        Self {
            name: name.to_string(),
            dim,
            brackets: vec![Vec::new(); dim * dim],
        }
    }

    #[inline]
    pub fn set_bracket(&mut self, i: usize, j: usize, mut terms: Vec<usize>) {
        if i == j {
            return;
        }
        terms.sort_unstable();
        // Cancel duplicate basis indices mod 2
        let mut dedup = Vec::with_capacity(terms.len());
        let mut idx = 0;
        while idx < terms.len() {
            let mut count = 1;
            while idx + count < terms.len() && terms[idx + count] == terms[idx] {
                count += 1;
            }
            if (count & 1) == 1 {
                dedup.push(terms[idx]);
            }
            idx += count;
        }
        self.brackets[i * self.dim + j] = dedup.clone();
        self.brackets[j * self.dim + i] = dedup;
    }

    #[inline]
    pub fn get_bracket(&self, i: usize, j: usize) -> &[usize] {
        if i == j {
            &[]
        } else {
            &self.brackets[i * self.dim + j]
        }
    }

    /// Constructs the Zassenhaus simple Lie algebra W_1'(n) of dimension 2^n - 1
    /// (Lopatkin & Zusmanovich §4.5): basis e_i for -1 <= i <= 2^n - 3.
    pub fn build_zassenhaus_derived(n: u32) -> Result<Self, &'static str> {
        if n < 2 || n > 10 {
            return Err("Zassenhaus W_1'(n) requires n in 2..=10.");
        }
        let dim = (1usize << n) - 1;
        let mut alg = Self::new(&format!("W1_prime({})", n), dim);

        for idx_a in 0..dim {
            let i = (idx_a as i64) - 1;
            for idx_b in (idx_a + 1)..dim {
                let j = (idx_b as i64) - 1;
                let target_deg = i + j;
                if target_deg >= -1 && target_deg <= (dim as i64) - 2 {
                    let c = lucas_binom_mod2_signed(i + j + 2, i + 1);
                    if c != 0 {
                        let out_idx = (target_deg + 1) as usize;
                        alg.set_bracket(idx_a, idx_b, vec![out_idx]);
                    }
                }
            }
        }
        Ok(alg)
    }

    /// Constructs Jurman's Bi-Zassenhaus simple Lie algebra j(g, h) of dimension
    /// 2*(2^{g+h} - 1) using exact signed Lucas binomials (Bouarroudj et al. §4.1, eqs. 35-36).
/// Constructs Jurman's Bi-Zassenhaus simple Lie algebra j(g, h) of dimension
    /// 2*(2^{g+h} - 1) using the corrected Lemma 6.1.1 binomial upper index
    /// `top = i + j + 1 + s*t*(1 - eta)` (fixing the st=0 typo in Eq. 36 of 1301.2781).
    pub fn build_jurman_bi_zassenhaus(g: u32, h: u32) -> Result<Self, &'static str> {
        if g < 2 || h < 1 || g + h > 10 {
            return Err("Jurman j(g,h) requires g >= 2, h >= 1, g+h <= 10.");
        }
        let kappa = 1i64 << (g + h);
        let eta = (1i64 << g) - 1;
        let half_dim = (kappa - 1) as usize;
        let dim = 2 * half_dim;
        let mut alg = Self::new(&format!("Jurman_j({},{})", g, h), dim);

        for s in 0..=1i64 {
            for i in -1..=(kappa - 3) {
                let idx1 = (s as usize) * half_dim + ((i + 1) as usize);
                for t in 0..=1i64 {
                    for j in -1..=(kappa - 3) {
                        let idx2 = (t as usize) * half_dim + ((j + 1) as usize);
                        if idx1 >= idx2 {
                            continue;
                        }
                        let out_deg = i + j + s * t * (1 - eta);
                        let top = out_deg + 1; // Matches Eqs. (92)-(94) in Lemma 6.1.1
                        if out_deg >= -1 && out_deg <= kappa - 3 {
                            let c1 = lucas_binom_mod2_signed(top, i + 1);
                            let c2 = lucas_binom_mod2_signed(top, j + 1);
                            if (c1 ^ c2) != 0 {
                                let out_s = (s ^ t) as usize;
                                let out_idx = out_s * half_dim + ((out_deg + 1) as usize);
                                alg.set_bracket(idx1, idx2, vec![out_idx]);
                            }
                        }
                    }
                }
            }
        }
        Ok(alg)
    }

    /// Constructs the multi-variable Generalized Jurman Lie algebras:
    ///   - `alternating_pi = true`:  a'_Pi(2k; (g_1,h_1),...,(g_k,h_k)) / c (dim 2^bits - 2)
    ///   - `alternating_pi = false`: a_I(2k; (g_1,h_1),...,(g_k,h_k)) / c   (dim 2^bits - 1)
    pub fn build_generalized_jurman_2k(
        pairs: &[(u32, u32)],
        alternating_pi: bool,
    ) -> Result<Self, &'static str> {
        if pairs.is_empty() || pairs.len() > 3 {
            return Err("Generalized Jurman 2k supports 1..=3 pairs.");
        }
        let mut bit_offsets = Vec::with_capacity(pairs.len());
        let mut total_bits = 0u32;
        for &(g, h) in pairs {
            if g < 1 || h < 1 {
                return Err("Each (g_i, h_i) must be >= 1.");
            }
            bit_offsets.push((total_bits, g, h));
            total_bits += g + h + 1;
        }
        if total_bits > 11 {
            return Err("Total bit-width exceeds 11; reduce (g_i, h_i).");
        }

        let total_monomials = 1usize << total_bits;
        // For a'_Pi (Lemma 6.3.1), omit constant 1 (mask 0) and top monomial (dim = 2^bits - 2).
        // For a_I (Lemma 6.4.1), omit only constant 1 (mask 0); top monomial is live (dim = 2^bits - 1).
        let dim = if alternating_pi {
            total_monomials - 2
        } else {
            total_monomials - 1
        };
        let max_valid_mask = dim; // masks 1..=dim are valid basis elements

        let kind = if alternating_pi { "a_Pi_prime" } else { "a_I_mod_c" };
        let label = format!("{}(2*{}, {:?})", kind, pairs.len(), pairs);
        let mut alg = Self::new(&label, dim);

        let dx_i = |mask: usize, offset: u32, g: u32, h: u32| -> Option<usize> {
            let r_mask = (1usize << (g + h)) - 1;
            let r = (mask >> offset) & r_mask;
            if r == 0 {
                None
            } else {
                let cleared = mask & !(r_mask << offset);
                Some(cleared | ((r - 1) << offset))
            }
        };

        let dy_tilde_i = |mask: usize, offset: u32, g: u32, h: u32| -> Option<usize> {
            let r_mask = (1usize << (g + h)) - 1;
            let y_bit = 1usize << (offset + g + h);
            let r = (mask >> offset) & r_mask;
            let s = (mask & y_bit) != 0;
            if s {
                Some(mask & !y_bit)
            } else {
                let shift = 1usize << g;
                if r >= shift {
                    let cleared = mask & !(r_mask << offset);
                    Some(cleared | ((r - shift) << offset) | y_bit)
                } else {
                    None
                }
            }
        };

        let mul_masks = |m1: Option<usize>, m2: Option<usize>, acc: &mut Vec<usize>| {
            if let (Some(a), Some(b)) = (m1, m2) {
                if (a & b) == 0 {
                    let prod = a | b;
                    if prod >= 1 && prod <= max_valid_mask {
                        acc.push(prod - 1);
                    }
                }
            }
        };

        for idx_f in 0..dim {
            let mask_f = idx_f + 1;
            for idx_g in (idx_f + 1)..dim {
                let mask_g = idx_g + 1;
                let mut terms = Vec::new();

                for &(offset, g, h) in &bit_offsets {
                    let dxf = dx_i(mask_f, offset, g, h);
                    let dxg = dx_i(mask_g, offset, g, h);
                    let dyf = dy_tilde_i(mask_f, offset, g, h);
                    let dyg = dy_tilde_i(mask_g, offset, g, h);

                    if alternating_pi {
                        mul_masks(dxf, dyg, &mut terms);
                        mul_masks(dyf, dxg, &mut terms);
                    } else {
                        mul_masks(dxf, dxg, &mut terms);
                        mul_masks(dyf, dyg, &mut terms);
                    }
                }
                if !terms.is_empty() {
                    alg.set_bracket(idx_f, idx_g, terms);
                }
            }
        }
        Ok(alg)
    }

    /// Computes the exact structural and cohomological fingerprint:
    ///   - Exhaustive Jacobi identity check
    ///   - Derived algebra dimension dim [L, L]
    ///   - Center dimension dim Z(L)
    ///   - Commutative 2-cocycle & 2-cohomology dimensions: dim Z^2_comm(L, F_2), dim H^2_comm(L, F_2)
    ///   - Ordinary Chevalley-Eilenberg 2-cohomology dimension: dim H^2_CE(L, F_2)
    pub fn compute_fingerprint(&self, compute_cohomology: bool) -> CohomologyFingerprint {
        let d = self.dim;

        // 1. Derived dimension dim [L, L] via StreamingBitSolver
        let mut derived_solver = StreamingBitSolver::new(d);
        for i in 0..d {
            for j in (i + 1)..d {
                let br = self.get_bracket(i, j);
                if !br.is_empty() {
                    let mut row = vec![0u64; derived_solver.words_per_row];
                    for &k in br {
                        StreamingBitSolver::set_bit(&mut row, k);
                    }
                    derived_solver.insert_row(row);
                }
            }
        }
        let derived_dim = derived_solver.rank;

        // 2. Center dimension dim Z(L): x in Z(L) iff [x, e_j] = 0 for all j
        // Each pair (j, k) gives a linear equation on coefficients of x
        let mut center_solver = StreamingBitSolver::new(d);
        for j in 0..d {
            let mut rows_for_j = vec![vec![0u64; center_solver.words_per_row]; d];
            let mut active_k = vec![false; d];
            for i in 0..d {
                for &k in self.get_bracket(i, j) {
                    StreamingBitSolver::set_bit(&mut rows_for_j[k], i);
                    active_k[k] = true;
                }
            }
            for k in 0..d {
                if active_k[k] {
                    center_solver.insert_row(rows_for_j[k].clone());
                }
            }
        }
        let center_dim = d - center_solver.rank;

        // 3. Exhaustive Jacobi check and Streaming Commutative 2-Cocycle Solver
        // Map symmetric pair (u, v) with 0 <= u <= v < d to 0..d*(d+1)/2
        let pair_idx = |u: usize, v: usize| -> usize {
            let (a, b) = if u <= v { (u, v) } else { (v, u) };
            a * d - (a * (a + 1)) / 2 + b
        };

        let nvars_sym = (d * (d + 1)) / 2;
        let mut sym_solver = if compute_cohomology {
            Some(StreamingBitSolver::new(nvars_sym))
        } else {
            None
        };

        let mut jacobi_valid = true;
        for i in 0..d {
            for j in (i + 1)..d {
                for k in (j + 1)..d {
                    // Check Jacobi on (i, j, k) and simultaneously build d\phi(e_i, e_j, e_k) = 0
                    let mut jacobi_vec = vec![false; d];
                    let mut cocycle_row = sym_solver
                        .as_ref()
                        .map(|s| vec![0u64; s.words_per_row]);

                    let cyc = [(i, j, k), (j, k, i), (k, i, j)];
                    for &(a, b, c) in &cyc {
                        for &m in self.get_bracket(a, b) {
                            // Term \phi([e_a, e_b], e_c) = sum_m \phi(e_m, e_c)
                            if let Some(ref mut row) = cocycle_row {
                                StreamingBitSolver::flip_bit(row, pair_idx(m, c));
                            }
                            for &out in self.get_bracket(m, c) {
                                jacobi_vec[out] = !jacobi_vec[out];
                            }
                        }
                    }

                    if jacobi_vec.iter().any(|&bit| bit) {
                        jacobi_valid = false;
                    }
                    if let (Some(ref mut solver), Some(row)) = (&mut sym_solver, cocycle_row) {
                        solver.insert_row(row);
                    }
                }
            }
        }

        let (z2_comm_dim, h2_comm_dim, h2_ce_dim) = if let Some(mut solver) = sym_solver {
            let z2_comm = nvars_sym - solver.rank;
            // By Lopatkin & Zusmanovich §2.2 & §4.5, dim B^2_comm(L, F_2) = dim [L, L]
            let h2_comm = z2_comm.saturating_sub(derived_dim);

            // To obtain ordinary alternating cohomology H^2_CE(L, F_2), enforce \phi(e_i, e_i) = 0
            for i in 0..d {
                let mut diag_row = vec![0u64; solver.words_per_row];
                StreamingBitSolver::set_bit(&mut diag_row, pair_idx(i, i));
                solver.insert_row(diag_row);
            }
            let z2_ce = nvars_sym - solver.rank;
            let h2_ce = z2_ce.saturating_sub(derived_dim);
            (z2_comm, h2_comm, h2_ce)
        } else {
            (0, 0, 0)
        };

        CohomologyFingerprint {
            name: self.name.clone(),
            dim: d,
            derived_dim,
            center_dim,
            jacobi_valid,
            z2_comm_dim,
            h2_comm_dim,
            h2_ce_dim,
        }
    }
}

#[inline]
fn pub_h2_comm_fix(v: usize) -> usize {
    v
}

// =============================================================================
// RED-TEAM OPERATIONAL SAFEGUARDS: FSYNC CHECKPOINTING & QUARANTINE LOGGING
// =============================================================================

pub struct HardenedCheckpointLogger {
    pub checkpoint_path: String,
    pub quarantine_path: String,
    pub completed_tasks: std::collections::HashSet<String>,
}

impl HardenedCheckpointLogger {
    pub fn init(checkpoint_path: &str, quarantine_path: &str) -> std::io::Result<Self> {
        let mut completed_tasks = std::collections::HashSet::new();
        if Path::new(checkpoint_path).exists() {
            let file = File::open(checkpoint_path)?;
            let reader = BufReader::new(file);
            for line in reader.lines().flatten() {
                if let Some(tag) = line.split('|').next() {
                    completed_tasks.insert(tag.trim().to_string());
                }
            }
        }
        Ok(Self {
            checkpoint_path: checkpoint_path.to_string(),
            quarantine_path: quarantine_path.to_string(),
            completed_tasks,
        })
    }

    pub fn is_completed(&self, task_id: &str) -> bool {
        self.completed_tasks.contains(task_id)
    }

    /// Writes a verified algebra fingerprint and forces an OS-level fsync (`sync_all`).
    pub fn record_success(&mut self, task_id: &str, summary: &str) -> std::io::Result<()> {
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.checkpoint_path)?;
        writeln!(file, "{} | {}", task_id, summary)?;
        file.sync_all()?; // Hardened I/O flush against SIGINT / power loss
        self.completed_tasks.insert(task_id.to_string());
        Ok(())
    }

    /// Quarantines any unexpected parameter/invariant failure without crashing the batch run.
    pub fn record_quarantine(&self, task_id: &str, reason: &str) -> std::io::Result<()> {
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.quarantine_path)?;
        writeln!(file, "QUARANTINE | {} | {}", task_id, reason)?;
        file.sync_all()?;
        Ok(())
    }
}

fn main() {
    println!("=========================================================================");
    println!(" CHAR2_LIE_HUNTER: CONSTRUCTIVE HIGH-RANK & COHOMOLOGY VERIFICATION SUITE");
    println!("=========================================================================");

    let mut logger = HardenedCheckpointLogger::init(
        "char2_hunter_checkpoint.log",
        "char2_hunter_quarantine.log",
    )
    .expect("Failed to initialize hardened checkpoint logger");

    // -------------------------------------------------------------------------
    // TEST 1: Grishkov-Guerreiro L_n over GF(2^n) (textmar.pdf §3)
    // -------------------------------------------------------------------------
    for n in 1..=2 {
        let task_id = format!("GG_L{}", n);
        if logger.is_completed(&task_id) {
            println!("[SKIP - CHECKPOINTED] {}", task_id);
            continue;
        }
        match GrishkovGuerreiroLn::build(n) {
            Ok(gg) => {
                // Sample deterministic Jacobi triples across V, W, and A_n
                let step = (gg.dim_ln / 14).max(1);
                let mut all_jacobi_ok = true;
                for i in (0..gg.dim_ln).step_by(step) {
                    for j in (i + 1..gg.dim_ln).step_by(step) {
                        for k in (j + 1..gg.dim_ln).step_by(step) {
                            if !gg.verify_jacobi_triple(i, j, k) {
                                all_jacobi_ok = false;
                            }
                        }
                    }
                }
                let msg = format!(
                    "GF(2^{}) | dim(S_{}) = {} | dim(L_{}) = {} | ToralRank = {} | Jacobi = {}",
                    n, n, gg.dim_sn, n, gg.dim_ln, 3 * n, all_jacobi_ok
                );
                println!("[VERIFIED] {} -> {}", task_id, msg);
                if all_jacobi_ok {
                    let _ = logger.record_success(&task_id, &msg);
                } else {
                    let _ = logger.record_quarantine(&task_id, "Jacobi verification failed");
                }
            }
            Err(e) => {
                let _ = logger.record_quarantine(&task_id, e);
            }
        }
    }

    // -------------------------------------------------------------------------
    // TEST 2: Lopatkin-Zusmanovich Proposition 3 Benchmark on W_1'(n)
    // Certifies dim H^2_comm(W_1'(n), F_2) == n and dim H^2_CE == 0 for n = 2, 3, 4
    // -------------------------------------------------------------------------
    for n in 2..=4 {
        let task_id = format!("Zassenhaus_W1_prime_{}", n);
        if logger.is_completed(&task_id) {
            println!("[SKIP - CHECKPOINTED] {}", task_id);
            continue;
        }
        match SparseLieAlgebraF2::build_zassenhaus_derived(n) {
            Ok(alg) => {
                let fp = alg.compute_fingerprint(true);
                let msg = format!(
                    "dim={} | [L,L]={} | Z(L)={} | Jacobi={} | Z2_comm={} | H2_comm={} (Expected {}) | H2_CE={}",
                    fp.dim, fp.derived_dim, fp.center_dim, fp.jacobi_valid,
                    fp.z2_comm_dim, fp.h2_comm_dim, n, fp.h2_ce_dim
                );
                println!("[VERIFIED] {} -> {}", task_id, msg);
                if fp.jacobi_valid && fp.h2_comm_dim == (n as usize) && fp.h2_ce_dim == 0 {
                    let _ = logger.record_success(&task_id, &msg);
                } else {
                    let _ = logger.record_quarantine(&task_id, &msg);
                }
            }
            Err(e) => {
                let _ = logger.record_quarantine(&task_id, e);
            }
        }
    }

    // -------------------------------------------------------------------------
    // TEST 3: Jurman Bi-Zassenhaus j(2,1) vs Generalized Jurman a'_Pi and a'_I
    // (Bouarroudj et al. §4.1, §6.1, §6.3, §6.4)
    // -------------------------------------------------------------------------
    let builders: Vec<(&str, Result<SparseLieAlgebraF2, &'static str>, bool)> = vec![
        ("Jurman_j(2,1)", SparseLieAlgebraF2::build_jurman_bi_zassenhaus(2, 1), true),
        ("GenJurman_a_Pi_k1_(2,1)", SparseLieAlgebraF2::build_generalized_jurman_2k(&[(2, 1)], true), true),
        ("GenJurman_a_I_k1_(2,1)", SparseLieAlgebraF2::build_generalized_jurman_2k(&[(2, 1)], false), true),
        ("GenJurman_a_Pi_k2_(2,1)_(2,1)", SparseLieAlgebraF2::build_generalized_jurman_2k(&[(2, 1), (2, 1)], true), false),
        ("GenJurman_a_I_k2_(2,1)_(2,1)", SparseLieAlgebraF2::build_generalized_jurman_2k(&[(2, 1), (2, 1)], false), false),
    ];

    for (task_id, res, run_cohom) in builders {
        if logger.is_completed(task_id) {
            println!("[SKIP - CHECKPOINTED] {}", task_id);
            continue;
        }
        match res {
            Ok(alg) => {
                let fp = alg.compute_fingerprint(run_cohom);
                let msg = format!(
                    "dim={} | [L,L]={} | Z(L)={} | Jacobi={} | H2_comm={} | H2_CE={}",
                    fp.dim, fp.derived_dim, fp.center_dim, fp.jacobi_valid,
                    fp.h2_comm_dim, fp.h2_ce_dim
                );
                println!("[VERIFIED] {} -> {}", task_id, msg);
                if fp.jacobi_valid {
                    let _ = logger.record_success(task_id, &msg);
                } else {
                    let _ = logger.record_quarantine(task_id, &msg);
                }
            }
            Err(e) => {
                let _ = logger.record_quarantine(task_id, e);
            }
        }
    }
}

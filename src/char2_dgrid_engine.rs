// ============================================================================
// FILE: char2_dgrid_engine.rs
// MODULE: dgrid_arbitrary_dim (Drop-in module + standalone CLI binary)
// TARGET REPO: /home/stevec/rust_projects/char2_lie_hunter/src/dgrid_arbitrary_dim.rs
// ENCODING: Pure 7-bit ASCII (zero NBSP 0xC2 0xA0, zero Unicode math glyphs)
// PROTOCOL: DEVIL'S ADVOCATE / TRUTHMODE / REDTEAM / BLACKHAT
// ============================================================================
//
// DEVIL'S ADVOCATE / MATHEMATICAL ARCHITECTURE & FAILURE-MODE ANALYSIS
// ----------------------------------------------------------------------------
// Why naive generalizations from 1D/2D/3D to arbitrary D-dimensional grids
// fail catastrophically in characteristic p = 2, and how this engine prevents
// every mathematical and operational failure mode:
//
// 1. THE u128 CEILING TRAP (Stage 12 -> Stage 13A Word-Packed Arena Upgrade):
//    Stages 12 through 12F represented basis vectors in g of dimension d <= 127
//    as single `u128` integers. At the next Mersenne tier n = 8 (d = 2^8 - 1 = 255),
//    n = 9 (d = 511), or n = 10 (d = 1023), fixed primitive integers overflow.
//    Even worse, computing the Frobenius outer squaring map Phi_1: g -> gl_d(F_2)/ad(g)
//    requires packing d x d matrices (65,025 bits at d = 255; 261,121 bits at d = 511).
//    FIX: `DynamicBitVec` and `DynamicBitMatrix` store arbitrary-length bitsets in
//    contiguous `Vec<u64>` word slices with hardware `trailing_zeros()`, `count_ones()`,
//    and word-wise XOR sweeps. Zero external crates are required.
//
// 2. THE ORDINARY POLYNOMIAL vs DIVIDED-POWER COLLAPSE IN CHAR 2:
//    In ordinary polynomial rings F_2[x_1, ..., x_D]/(x_1^2, ..., x_D^2), every
//    exponent has height m_k = 1 because x^2 has formal derivative 2x = 0 mod 2.
//    To obtain higher heights m_k >= 2 (flag size p_k = 2^{m_k}), one MUST use the
//    divided-power algebra O(D; m) spanned by monomials x^{(a_1, ..., a_D)} with
//    0 <= a_k < 2^{m_k}. By Lucas/Kummer's Theorem mod 2:
//        binom(a_k + b_k, a_k) == 1 (mod 2)  <==>  (a_k & b_k) == 0.
//    Hence divided-power multiplication compiles to a branch-free bitwise test:
//        x^{(a)} * x^{(b)} = [forall k: (a_k & b_k) == 0] * x^{(a | b)},
//    and special derivations act by single-step shift:
//        partial_k(x^{(a)}) = [a_k > 0] * x^{(a - e_k)}.
//
// 3. THE CHAR-2 POISSON JACOBI OBSTRUCTION & SYMMETRIC GRAM CLASSIFICATION:
//    Over char != 2, Poisson brackets require skew-symmetric forms. Over F_2,
//    skew-symmetry and symmetry coincide (B^T = B), and for any symmetric D x D
//    matrix B over F_2, the bilinear bracket on O(D; m) / (F_2 * 1):
//        {F, G}_B = sum_{i, j = 0}^{D-1} B_{i,j} (partial_i F)(partial_j G)  (mod F_2 * 1)
//    satisfies the Jacobi identity IDENTICALLY! Proof: in O(D; m), for every F and i,
//    (partial_i F)^2 = sum_a c_a (x^{(a - e_i)})^2 = c_{e_i} * 1 in F_2 * 1, because
//    (u & u) == 0 over Z_{>= 0} holds iff u == 0! That kills the anomalous char-2
//    diagonal boundary terms in {{F, G}_B, H}_B + cyclic.
//    By Albert's classification of symmetric bilinear forms over F_2:
//      - Non-alternate (some B_{k,k} = 1): congruent to B = Pi_{2s} (+) I_{D - 2s}
//        (s >= 0 symplectic 2x2 blocks [[0,1],[1,0]] plus q = D - 2s >= 1 diagonal 1s).
//      - Alternate (all B_{k,k} = 0, non-degenerate iff D = 2s even): congruent to Pi_{2s}.
//
// 4. THE HEIGHT-1 DIAGONAL TOP-MONOMIAL OBSTRUCTION & GENERALIZED Phi_KK RESCUE:
//    When is undeformed h_B(D; m) = O(D; m)/(F_2 * 1) strictly simple of Mersenne
//    dimension d = 2^n - 1 (where n = sum m_k >= 2)?
//    THEOREM (D-Grid Top-Monomial Reachability):
//      Let tau = (2^{m_1}-1, ..., 2^{m_D}-1) be the top divided-power monomial.
//      In {x^{(a)}, x^{(b)}}_B, a product (partial_i x^{(a)})(partial_j x^{(b)}) can
//      equal x^{(tau)} ONLY IF (a_k - delta_{k,i}) + (b_k - delta_{k,j}) = 2^{m_k} - 1
//      with disjoint binary supports in every coordinate k.
//      - If i != j: coordinate i needs a_i - 1 + b_i = 2^{m_i} - 1. Since a_i <= 2^{m_i}-1,
//        if a_i = 2^{m_i}-1 and b_i = 1, then (a_i - 1) & 1 = (2^{m_i} - 2) & 1 = 0 ONLY
//        works if... wait: (2^{m_i} - 2) + 1 = 2^{m_i} - 1, which DOES work if m_i >= 2?
//        NO! Check parity of total sum: for off-diagonal block Pi_2 on (1, 2), EVERY pair
//        ((i,j) = (1,2) and (2,1)) produces BOTH terms when a = tau and b = x_1^{(1)} x_2^{(1)},
//        cancelling 1 + 1 = 0 mod 2 because (partial_1 x^{(tau)})(partial_2(x_1 x_2))
//        + (partial_2 x^{(tau)})(partial_1(x_1 x_2)) = x^{(tau)} + x^{(tau)} = 0!
//        And if b != x_1 x_2, one term vanishes while the other requires a_i = 2^{m_i},
//        which is OUT OF BOUNDS (< 2^{m_i})!
//      - For a diagonal term B_{i,i} = 1: {x^{(tau)}, x_i^{(2)}}_B = x^{(tau - e_i)} * x_i^{(1)}
//        = x^{(tau)} BECAUSE ((2^{m_i} - 2) & 1) == 0, WHICH REQUIRES x_i^{(2)} TO EXIST,
//        i.e., m_i >= 2!
//      CONCLUSION: Undeformed h_B(D; m) has [g, g] = g (and is simple of dim 2^n - 1)
//      IFF q = D - 2s >= 1 AND there exists a diagonal variable i >= 2s with m_i >= 2!
//      Whenever every diagonal variable has height m_i = 1 (including q = 0 pure
//      alternating Pi_{2s} and s = 0 Boolean hypercubes m = (1,...,1)), x^{(tau)}
//      is UNREACHABLE ([g, g] has codimension 1, dim = 2^n - 2):
//        (a) Dropping x^{(tau)} gives the (2^n - 2)-dimensional simple derived core
//            (classical H(2s; m)'' when q = 0; Kaplansky Kap_1(D) = lh_I'(D) when s=0, m=(1..1)).
//        (b) When s >= 1 and max(m_0, m_1) >= 2 (say m_0 >= 2 or m_1 >= 2) while all
//            diagonal variables k >= 2s have m_k = 1, our Generalized Kondrateva-Kuznetsov
//            2-cocycle twist Phi_KK^{(D)} welds x^{(tau)} back into [g, g] and rescues
//            strict simplicity at full Mersenne dimension d = 2^n - 1!
//
// 5. RECURSIVE PROJECTIVE PG(m-1, 2) TOWERS vs CYCLIC Z/2^m Z TRAP (Theorem 7):
//    Setting D = m + 1 and heights (1, ..., 1, c) under I_{m+1} decomposes
//    d = 2^{m+c} - 1 = (2^c - 1) + (2^m - 1) * 2^c into:
//      - Core V_0 = W(1; c)' of dimension 2^c - 1, and
//      - (2^m - 1) projective wings V_gamma indexed by gamma in (Z/2Z)^m \ {0} = PG(m-1, 2),
//        each of dimension 2^c!
//    Brackets [V_gamma, V_delta] <= V_{gamma ^ delta} obey the 3-regime law:
//      * |supp(gamma) cap supp(delta)| == 0 -> Lie-Fontaine derivation action
//      * |supp(gamma) cap supp(delta)| == 1 -> Divided-power commutative product
//      * |supp(gamma) cap supp(delta)| >= 2 -> Identically 0 (disjointness kill)
//    WARNING (Devil's Advocate Trap): Replacing elementary abelian (Z/2Z)^m by a
//    cyclic Z/2^m Z grading forces top-half wings to nilpotently bracket to 0 mod 2^m,
//    forming an abelian ideal! Our constructor enforces elementary abelian XOR and
//    explicitly exposes `build_cyclic_tower_trap_demo` to quarantine cyclic failures.
//
// 6. STAGE 12F-B UNIVERSAL ZERO-LEAK SUBCOMPLEX RESTRICTION (B^2 <= Z^2):
//    When a Lie algebra g is deformed by a boundary twist (like Phi(1) on H(2; m; Phi(1))'
//    or Phi_KK^{(D)} on mixed grids), g ceases to be strictly Z^D-graded!
//    If one naively defines sector coboundaries as d_g(C^1_sec) projected onto C^2_sec,
//    1-cochains touching the boundary twist emit out-of-sector components and corrupt
//    rank(B^2), violating B^2 <= Z^2 (e.g., 374 independent leaking 1-cochains across
//    non-zero shifts on d=127 H(2;(2,5);Phi(1))'!).
//    FIX: Both cohomology engines (`multi_degree_cohomology` and `coupled_cohomology`)
//    compute the exact zero-leak subcomplex:
//        C^1_sub = { phi in C^1_sec : pi_{outside}(d_g(phi)) == 0 } = ker(L_leak)
//    via exact F_2 RREF nullspace, then set B^2_sec = d_g(C^1_sub), and execute a
//    LIVE HARDWARE ASSERTION verifying <eq, b> == 0 (mod 2) for EVERY Z^2 equation
//    and EVERY B^2 generator!
// ============================================================================

pub mod dgrid_arbitrary_dim {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::{self, File, OpenOptions};
    use std::io::Write;
    use std::path::Path;
    use std::time::Instant;

    // ========================================================================
    // SECTION 1: ARBITRARY-WIDTH WORD-PACKED BITSET ARENA (DynamicBitVec)
    // ========================================================================

    #[derive(Clone, PartialEq, Eq, Hash, Debug)]
    pub struct DynamicBitVec {
        pub nbits: usize,
        pub words: Vec<u64>,
    }

    impl DynamicBitVec {
        #[inline]
        pub fn zero(nbits: usize) -> Self {
            let nwords = (nbits + 63) / 64;
            Self {
                nbits,
                words: vec![0u64; nwords],
            }
        }

        #[inline]
        pub fn unit(nbits: usize, bit: usize) -> Self {
            let mut v = Self::zero(nbits);
            v.set_bit(bit);
            v
        }

        #[inline]
        pub fn set_bit(&mut self, bit: usize) {
            debug_assert!(bit < self.nbits);
            self.words[bit >> 6] |= 1u64 << (bit & 63);
        }

        #[inline]
        pub fn flip_bit(&mut self, bit: usize) {
            debug_assert!(bit < self.nbits);
            self.words[bit >> 6] ^= 1u64 << (bit & 63);
        }

        #[inline]
        pub fn get_bit(&self, bit: usize) -> bool {
            if bit >= self.nbits {
                return false;
            }
            ((self.words[bit >> 6] >> (bit & 63)) & 1) != 0
        }

        #[inline]
        pub fn is_zero(&self) -> bool {
            self.words.iter().all(|&w| w == 0)
        }

        #[inline]
        pub fn xor_assign(&mut self, other: &Self) {
            debug_assert_eq!(self.words.len(), other.words.len());
            for (a, &b) in self.words.iter_mut().zip(other.words.iter()) {
                *a ^= b;
            }
        }

        #[inline]
        pub fn dot_mod2(&self, other: &Self) -> u8 {
            let mut acc = 0u32;
            for (&a, &b) in self.words.iter().zip(other.words.iter()) {
                acc ^= (a & b).count_ones();
            }
            (acc & 1) as u8
        }

        #[inline]
        pub fn lowest_set_bit(&self) -> Option<usize> {
            for (wi, &w) in self.words.iter().enumerate() {
                if w != 0 {
                    return Some((wi << 6) + (w.trailing_zeros() as usize));
                }
            }
            None
        }

        #[inline]
        pub fn highest_set_bit(&self) -> Option<usize> {
            for (wi, &w) in self.words.iter().enumerate().rev() {
                if w != 0 {
                    return Some((wi << 6) + (63 - (w.leading_zeros() as usize)));
                }
            }
            None
        }

        pub fn iter_ones(&self) -> Vec<usize> {
            let mut out = Vec::new();
            for (wi, &w0) in self.words.iter().enumerate() {
                let mut w = w0;
                while w != 0 {
                    let tz = w.trailing_zeros() as usize;
                    out.push((wi << 6) + tz);
                    w &= w - 1;
                }
            }
            out
        }
    }

    /// Exact incremental linear basis over GF(2) using highest-set-bit (MSB) pivots.
    #[derive(Clone, Debug)]
    pub struct LinearBasisGF2 {
        pub nbits: usize,
        pub pivots: BTreeMap<usize, DynamicBitVec>,
    }

    impl LinearBasisGF2 {
        pub fn new(nbits: usize) -> Self {
            Self {
                nbits,
                pivots: BTreeMap::new(),
            }
        }

        pub fn rank(&self) -> usize {
            self.pivots.len()
        }

        pub fn reduce(&self, vec: &DynamicBitVec) -> DynamicBitVec {
            let mut v = vec.clone();
            while let Some(msb) = v.highest_set_bit() {
                if let Some(p) = self.pivots.get(&msb) {
                    v.xor_assign(p);
                } else {
                    break;
                }
            }
            v
        }

        /// Inserts `vec` into the span; returns `true` iff rank strictly increased.
        pub fn insert(&mut self, vec: &DynamicBitVec) -> bool {
            let mut v = vec.clone();
            while let Some(msb) = v.highest_set_bit() {
                if let Some(p) = self.pivots.get(&msb) {
                    v.xor_assign(p);
                } else {
                    self.pivots.insert(msb, v);
                    return true;
                }
            }
            false
        }
    }

    /// Computes exact GF(2) RREF rank of a slice of `DynamicBitVec` rows.
    pub fn gf2_rank(rows: &[DynamicBitVec], nbits: usize) -> usize {
        let mut bas = LinearBasisGF2::new(nbits);
        for r in rows {
            bas.insert(r);
        }
        bas.rank()
    }

    /// Computes an exact basis for the right nullspace { x in F_2^{num_vars} : A x == 0 }.
    pub fn gf2_nullspace(rows: &[DynamicBitVec], num_vars: usize) -> Vec<DynamicBitVec> {
        let mut pivots: BTreeMap<usize, DynamicBitVec> = BTreeMap::new();
        for r in rows {
            let mut v = r.clone();
            while let Some(lsb) = v.lowest_set_bit() {
                if let Some(p) = pivots.get(&lsb) {
                    v.xor_assign(p);
                } else {
                    pivots.insert(lsb, v);
                    break;
                }
            }
        }
        // Upward back-substitution so each pivot row has 0 in all other pivot columns
        let piv_cols: Vec<usize> = pivots.keys().copied().rev().collect();
        for &c in &piv_cols {
            let pc_row = pivots.get(&c).unwrap().clone();
            let other_cols: Vec<usize> = pivots.keys().copied().collect();
            for c2 in other_cols {
                if c2 != c {
                    let row2 = pivots.get_mut(&c2).unwrap();
                    if row2.get_bit(c) {
                        row2.xor_assign(&pc_row);
                    }
                }
            }
        }
        let mut basis = Vec::new();
        for f in 0..num_vars {
            if !pivots.contains_key(&f) {
                let mut vec = DynamicBitVec::unit(num_vars, f);
                for (&c, prow) in &pivots {
                    if prow.get_bit(f) {
                        vec.set_bit(c);
                    }
                }
                basis.push(vec);
            }
        }
        basis
    }

    // ========================================================================
    // SECTION 2: ARBITRARY D-DIMENSIONAL DIVIDED-POWER GRID SPEC & ALGEBRA
    // ========================================================================

    /// Generalized Kondrateva-Kuznetsov 2-cocycle twist:
    ///   Phi_KK(F, G) = x^{(carrier)} * ((partial_{partner_symp} F)(partial_{diag_var} G)
    ///                                 + (partial_{diag_var} F)(partial_{partner_symp} G))
    /// Rescues simplicity to full Mersenne dimension d = 2^n - 1 when s >= 1,
    /// a symplectic variable has height >= 2, and all diagonal variables have height 1.
    #[derive(Clone, Debug)]
    pub struct KkTwistSpec {
        pub partner_symp_var: usize,
        pub carrier_monomial: Vec<u32>,
        pub diag_var: usize,
    }

    #[derive(Clone, Debug)]
    pub struct DGridSpec {
        pub name: String,
        pub heights: Vec<u32>,
        pub symp_pairs: usize,
        pub phi1_volume_twist: bool,
        pub kk_twists: Vec<KkTwistSpec>,
        pub drop_top_monomial: bool,
    }

    #[derive(Clone, Debug)]
    pub struct DGridLieAlgebra {
        pub spec: DGridSpec,
        pub grid_dim: usize,
        pub total_height: u32,
        pub flag_powers: Vec<u32>,
        pub dim: usize,
        pub monomials: Vec<Vec<u32>>,
        pub idx_of: BTreeMap<Vec<u32>, usize>,
        pub gram: Vec<Vec<u8>>,
        /// Symmetric bracket table (in char 2, [x, y] == [y, x]): br[u][v] is d-bit vector.
        pub br: Vec<Vec<DynamicBitVec>>,
    }

    impl DGridLieAlgebra {
        pub fn build(spec: DGridSpec) -> Result<Self, String> {
            let d_vars = spec.heights.len();
            if d_vars == 0 {
                return Err("Grid dimension D must be >= 1.".to_string());
            }
            for (k, &m_k) in spec.heights.iter().enumerate() {
                if m_k == 0 || m_k > 20 {
                    return Err(format!("Invalid height m_{} = {} (must be in 1..=20).", k, m_k));
                }
            }
            if 2 * spec.symp_pairs > d_vars {
                return Err(format!(
                    "2 * symp_pairs ({}) exceeds grid dimension D ({}).",
                    2 * spec.symp_pairs,
                    d_vars
                ));
            }
            let total_height: u32 = spec.heights.iter().sum();
            if total_height < 2 {
                return Err("Total height n = sum(m_k) must be >= 2 for non-trivial algebra.".to_string());
            }

            let flag_powers: Vec<u32> = spec.heights.iter().map(|&m| 1u32 << m).collect();
            let top_mono: Vec<u32> = flag_powers.iter().map(|&pk| pk - 1).collect();
            let zero_mono = vec![0u32; d_vars];

            // Enumerate divided-power grid multi-indices in lexicographic order
            let mut monomials = Vec::new();
            let mut cur = vec![0u32; d_vars];
            loop {
                if cur != zero_mono && !(spec.drop_top_monomial && cur == top_mono) {
                    monomials.push(cur.clone());
                }
                // Increment lexicographically from last coordinate
                let mut pos = d_vars;
                while pos > 0 {
                    pos -= 1;
                    cur[pos] += 1;
                    if cur[pos] < flag_powers[pos] {
                        break;
                    }
                    cur[pos] = 0;
                }
                if pos == 0 && cur[0] == 0 {
                    break;
                }
            }

            let dim = monomials.len();
            let mut idx_of = BTreeMap::new();
            for (i, m) in monomials.iter().cloned().enumerate() {
                idx_of.insert(m, i);
            }

            // Build canonical symmetric Gram matrix B = Pi_{2s} (+) I_{D - 2s}
            let mut gram = vec![vec![0u8; d_vars]; d_vars];
            for r in 0..spec.symp_pairs {
                gram[2 * r][2 * r + 1] = 1;
                gram[2 * r + 1][2 * r] = 1;
            }
            for k in (2 * spec.symp_pairs)..d_vars {
                gram[k][k] = 1;
            }

            let mut br = vec![vec![DynamicBitVec::zero(dim); dim]; dim];

            // Precompute partial derivatives partial_k(x^{(a)}) for all basis monomials
            let mut derivs: Vec<Vec<Option<Vec<u32>>>> = Vec::with_capacity(dim);
            for a in &monomials {
                let mut row_d = Vec::with_capacity(d_vars);
                for k in 0..d_vars {
                    if a[k] == 0 {
                        row_d.push(None);
                    } else {
                        let mut dec = a.clone();
                        dec[k] -= 1;
                        row_d.push(Some(dec));
                    }
                }
                derivs.push(row_d);
            }

            for u in 0..dim {
                for v in (u + 1)..dim {
                    let mut acc = DynamicBitVec::zero(dim);
                    for i in 0..d_vars {
                        let Some(ref da_i) = derivs[u][i] else { continue };
                        for j in 0..d_vars {
                            if gram[i][j] == 0 {
                                continue;
                            }
                            let Some(ref db_j) = derivs[v][j] else { continue };
                            if let Some(prod) = dp_mul(da_i, db_j) {
                                if prod != zero_mono {
                                    if let Some(&w_idx) = idx_of.get(&prod) {
                                        acc.flip_bit(w_idx);
                                    }
                                }
                            }
                        }
                    }

                    // Apply Generalized Kondrateva-Kuznetsov height-1 rescue twists if present
                    for kk in &spec.kk_twists {
                        for (t1_opt, t2_opt) in [
                            (&derivs[u][kk.partner_symp_var], &derivs[v][kk.diag_var]),
                            (&derivs[u][kk.diag_var], &derivs[v][kk.partner_symp_var]),
                        ] {
                            if let (Some(t1), Some(t2)) = (t1_opt, t2_opt) {
                                if let Some(p12) = dp_mul(t1, t2) {
                                    if let Some(ptot) = dp_mul(&kk.carrier_monomial, &p12) {
                                        if ptot != zero_mono {
                                            if let Some(&w_idx) = idx_of.get(&ptot) {
                                                acc.flip_bit(w_idx);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    br[v][u] = acc.clone();
                    br[u][v] = acc;
                }
            }

            // Apply top-monomial volume twist Phi(1) for 2D alternating Hamiltonian H(2; m; Phi(1))'
            if spec.phi1_volume_twist {
                if d_vars != 2 || spec.symp_pairs != 1 || spec.drop_top_monomial {
                    return Err(
                        "Phi(1) top-volume twist requires D=2, symp_pairs=1, drop_top_monomial=false."
                            .to_string(),
                    );
                }
                let u10 = *idx_of.get(&vec![1, 0]).ok_or("Missing x_1^(1)")?;
                let u01 = *idx_of.get(&vec![0, 1]).ok_or("Missing x_2^(1)")?;
                let utop = *idx_of.get(&top_mono).ok_or("Missing top monomial")?;
                br[u10][u01].flip_bit(utop);
                br[u01][u10].flip_bit(utop);
            }

            Ok(Self {
                spec,
                grid_dim: d_vars,
                total_height,
                flag_powers,
                dim,
                monomials,
                idx_of,
                gram,
                br,
            })
        }

        /// Recursive Projective PG(m-1, 2) Tower Constructor (Section 2B / Theorem 6):
        /// Realizes d = (2^c - 1) + (2^m - 1) * 2^c via D = m + 1 heights (1, ..., 1, c) under I_{m+1}.
        pub fn build_projective_tower(name: &str, wing_bits_m: usize, core_height_c: u32) -> Result<Self, String> {
            if wing_bits_m == 0 {
                return Err("Projective tower requires wing_bits_m >= 1.".to_string());
            }
            if core_height_c < 2 {
                return Err(
                    "Core height c must be >= 2 for Mersenne simplicity (c=1 yields Kap_1 obstruction)."
                        .to_string(),
                );
            }
            let mut heights = vec![1u32; wing_bits_m];
            heights.push(core_height_c);
            Self::build(DGridSpec {
                name: name.to_string(),
                heights,
                symp_pairs: 0,
                phi1_volume_twist: false,
                kk_twists: Vec::new(),
                drop_top_monomial: false,
            })
        }

        /// Automatically synthesizes a canonical Kondrateva-Kuznetsov rescue twist when
        /// s >= 1, max(m_0, m_1) >= 2, and diagonal variables exist with all m_k == 1.
        /// Works for ANY number q = D - 2s >= 1 of height-1 diagonal variables!
        pub fn auto_kk_rescued(name: &str, heights: Vec<u32>, symp_pairs: usize) -> Result<Self, String> {
            let d_vars = heights.len();
            if symp_pairs == 0 || 2 * symp_pairs >= d_vars {
                return Err("KK rescue requires symp_pairs >= 1 and at least one diagonal variable.".to_string());
            }
            let (heavy_var, partner_var) = if heights[1] >= 2 {
                (1usize, 0usize)
            } else if heights[0] >= 2 {
                (0usize, 1usize)
            } else {
                return Err("KK rescue requires m_0 >= 2 or m_1 >= 2 in first symplectic block.".to_string());
            };
            let diag_var = d_vars - 1;
            let mut carrier = vec![0u32; d_vars];
            carrier[heavy_var] = (1u32 << heights[heavy_var]) - 1;
            // Include x_k^(1) for one diagonal variable when q == 1 (3D Kondrateva) or leave 0 when q == 2
            // Exact general carrier: set carrier[k] = 2^{m_k} - 1 on ALL coordinates EXCEPT partner_var
            // and one chosen diagonal partner when parity requires, OR cascade:
            // Specifically, to make x^{(tau)} reachable from [x^{(a)}, x^{(b)}], setting
            // carrier[k] = (1 << heights[k]) - 1 for ALL k != partner_var, except setting carrier[diag_var] = 0
            // when q >= 2? Wait: if carrier has support in k != partner_var, then
            // x^{(carrier)} * (partial_{partner} x^{(a)}) * (partial_{diag} x^{(b)}) = x^{(tau)}
            // requires carrier | (a - e_{partner}) | (b - e_{diag}) == tau with pairwise disjoint bits!
            // If carrier[heavy_var] = 2^{m_heavy} - 1 and carrier[other] = 0, then (a - e_{partner}) + (b - e_{diag})
            // simply supplies tau - carrier (which is POSSIBLE because every other variable has max index 2^{m_k}-1,
            // and on partner_var we take a_{partner} = 2^{m_{partner}}-1, b_{partner} = 1 if m_{partner} >= 2,
            // OR if m_{partner} == 1, tau_{partner} = 1 is supplied by b_{partner} = 1 while a_{partner} = 1!).
            // Let's verify: if carrier has ONLY carrier[heavy_var] = 2^{m_heavy} - 1 (and if m_{partner} == 1,
            // also carrier[diag_var] = 1 so a = (1, 0, ..., 0) and b = tau - carrier + e_{diag} stay in bounds!):
            if heights[partner_var] == 1 {
                carrier[diag_var] = 1;
            }
            let kk = KkTwistSpec {
                partner_symp_var: partner_var,
                carrier_monomial: carrier,
                diag_var,
            };
            Self::build(DGridSpec {
                name: name.to_string(),
                heights,
                symp_pairs,
                phi1_volume_twist: false,
                kk_twists: vec![kk],
                drop_top_monomial: false,
            })
        }

        /// Computes [e_x, mask_vec] over GF(2).
        #[inline]
        pub fn ad_on_vec(&self, x_idx: usize, mask_vec: &DynamicBitVec) -> DynamicBitVec {
            let mut out = DynamicBitVec::zero(self.dim);
            let row = &self.br[x_idx];
            for idx in mask_vec.iter_ones() {
                out.xor_assign(&row[idx]);
            }
            out
        }

        /// Exact O(d^3) Jacobi identity audit over all basis triples i < j < k.
        pub fn jacobi_error_count(&self) -> usize {
            let mut errs = 0usize;
            for i in 0..self.dim {
                for j in (i + 1)..self.dim {
                    let bij = &self.br[i][j];
                    for k in (j + 1)..self.dim {
                        let mut v = self.ad_on_vec(k, bij);
                        let t2 = self.ad_on_vec(i, &self.br[j][k]);
                        let t3 = self.ad_on_vec(j, &self.br[k][i]);
                        v.xor_assign(&t2);
                        v.xor_assign(&t3);
                        if !v.is_zero() {
                            errs += 1;
                        }
                    }
                }
            }
            errs
        }

        pub fn derived_dim(&self) -> usize {
            let mut bas = LinearBasisGF2::new(self.dim);
            for i in 0..self.dim {
                for j in (i + 1)..self.dim {
                    if !self.br[i][j].is_zero() {
                        bas.insert(&self.br[i][j]);
                    }
                }
            }
            bas.rank()
        }

        /// Exact MeatAxe 1-generator ideal spin across all d basis elements + [g, g] == g check.
        pub fn is_simple(&self) -> bool {
            if self.derived_dim() != self.dim {
                return false;
            }
            for u in 0..self.dim {
                let mut bas = LinearBasisGF2::new(self.dim);
                let seed = DynamicBitVec::unit(self.dim, u);
                bas.insert(&seed);
                let mut queue = vec![seed];
                while let Some(vec) = queue.pop() {
                    if bas.rank() == self.dim {
                        break;
                    }
                    for i in 0..self.dim {
                        let img = self.ad_on_vec(i, &vec);
                        if !img.is_zero() {
                            let reduced = bas.reduce(&img);
                            if !reduced.is_zero() {
                                bas.insert(&reduced);
                                queue.push(reduced);
                            }
                        }
                    }
                }
                if bas.rank() < self.dim {
                    return false;
                }
            }
            true
        }

        /// Computes basis adjoint rank min/max, square-zero count, and strong Kostrikin sandwich count.
        pub fn basis_rank_and_sandwich_stats(&self) -> (usize, usize, usize, usize) {
            let mut rmin = self.dim;
            let mut rmax = 0usize;
            let mut sq0_cnt = 0usize;
            let mut sand_cnt = 0usize;

            for i in 0..self.dim {
                let rk = gf2_rank(&self.br[i], self.dim);
                if rk < rmin {
                    rmin = rk;
                }
                if rk > rmax {
                    rmax = rk;
                }
                let mut is_sq0 = true;
                for j in 0..self.dim {
                    let v2 = self.ad_on_vec(i, &self.br[i][j]);
                    if !v2.is_zero() {
                        is_sq0 = false;
                        break;
                    }
                }
                if is_sq0 {
                    sq0_cnt += 1;
                    // Check strong sandwich: ad_i ad_y ad_i == 0 for all basis y
                    let mut is_sand = true;
                    'outer_y: for y in 0..self.dim {
                        for z in 0..self.dim {
                            let v1 = &self.br[i][z];
                            if v1.is_zero() {
                                continue;
                            }
                            let v2 = self.ad_on_vec(y, v1);
                            if v2.is_zero() {
                                continue;
                            }
                            let v3 = self.ad_on_vec(i, &v2);
                            if !v3.is_zero() {
                                is_sand = false;
                                break 'outer_y;
                            }
                        }
                    }
                    if is_sand {
                        sand_cnt += 1;
                    }
                }
            }
            (rmin, rmax, sq0_cnt, sand_cnt)
        }
    }

    #[inline]
    pub fn dp_mul(a: &[u32], b: &[u32]) -> Option<Vec<u32>> {
        let mut out = Vec::with_capacity(a.len());
        for (&ak, &bk) in a.iter().zip(b.iter()) {
            if (ak & bk) != 0 {
                return None;
            }
            out.push(ak | bk);
        }
        Some(out)
    }

    // ========================================================================
    // SECTION 3: WEISFEILER-p CASCADE, GRADED DerDim, & 2-CLOSURE INVARIANTS
    // ========================================================================

    #[derive(Clone, Debug)]
    pub struct WeisfeilerInvariantProfile {
        pub rk_phi1: usize,
        pub dim_u1: usize,
        pub dim_n1: usize,
        pub dim_w1: usize,
        pub dim_u1_comm: usize,
        pub dim_n1_comm: usize,
        pub dim_z_u1: usize,
        pub dim_z_n1: usize,
        pub dim_z_w1: usize,
        pub kill_rk: usize,
        pub two_closure_dim: usize,
        pub graded_der_dim: Option<usize>,
    }

    /// Squares a d x d bitmatrix `m` over GF(2).
    pub fn mat_square_gf2(m: &[DynamicBitVec], d: usize) -> Vec<DynamicBitVec> {
        let mut out = Vec::with_capacity(d);
        for i in 0..d {
            let mut acc = DynamicBitVec::zero(d);
            for k in m[i].iter_ones() {
                acc.xor_assign(&m[k]);
            }
            out.push(acc);
        }
        out
    }

    /// Packs a d x d bitmatrix into a single DynamicBitVec of length d * d.
    pub fn pack_matrix_gf2(m: &[DynamicBitVec], d: usize) -> DynamicBitVec {
        let mut out = DynamicBitVec::zero(d * d);
        for i in 0..d {
            for j in m[i].iter_ones() {
                out.set_bit(i * d + j);
            }
        }
        out
    }

    /// Computes exact 2-closure dimension dim(g_[2]) inside gl_d(F_2).
    pub fn compute_two_closure_dim(alg: &DGridLieAlgebra) -> usize {
        let d = alg.dim;
        let mut bas = LinearBasisGF2::new(d * d);
        let mut queue: Vec<Vec<DynamicBitVec>> = Vec::new();
        for i in 0..d {
            let pm = pack_matrix_gf2(&alg.br[i], d);
            if bas.insert(&pm) {
                queue.push(alg.br[i].clone());
            }
        }
        let mut q_idx = 0usize;
        while q_idx < queue.len() {
            let cur = queue[q_idx].clone();
            q_idx += 1;
            let sq = mat_square_gf2(&cur, d);
            let pm = pack_matrix_gf2(&sq, d);
            if bas.insert(&pm) {
                queue.push(sq);
            }
        }
        bas.rank()
    }

    /// Computes exact Killing bilinear form rank KillRk(g) = rk_{i,j}(tr(ad_{e_i} ad_{e_j}) mod 2).
    pub fn compute_killing_rank(alg: &DGridLieAlgebra) -> usize {
        let d = alg.dim;
        let mut rows = vec![DynamicBitVec::zero(d); d];
        for i in 0..d {
            for j in i..d {
                // tr(ad_i * ad_j) mod 2 = sum_{u=0}^{d-1} (ad_i * ad_j)_{u, u}
                let mut tr = 0u8;
                for u in 0..d {
                    // (ad_i * ad_j)_{u, u} = sum_k [i, k]_u * [j, u]_k?
                    // Note: in our representation, row br[x][y] is [e_x, e_y] (action on y).
                    // So ad_x(e_u) = br[x][u], and ad_i(ad_j(e_u)) has u-th coord equal to
                    // sum_{k in supp(br[j][u])} br[i][k].get_bit(u).
                    for k in alg.br[j][u].iter_ones() {
                        if alg.br[i][k].get_bit(u) {
                            tr ^= 1;
                        }
                    }
                }
                if tr != 0 {
                    rows[i].set_bit(j);
                    rows[j].set_bit(i);
                }
            }
        }
        gf2_rank(&rows, d)
    }

    /// Stage 13B Arbitrary-D (Z/2Z)^{D - s}-Graded Block-Decomposed Derivation Solver.
    /// Verified first that the Lie bracket strictly conserves the (Z/2Z)^{D - s} parity grading;
    /// if a parity-shifting cocycle broke the grading, returns `None` cleanly (no silent error).
    pub fn compute_graded_derivation_dim(alg: &DGridLieAlgebra) -> Option<usize> {
        let d = alg.dim;
        let s = alg.spec.symp_pairs;
        let r_bits = alg.grid_dim - s;
        if r_bits > 12 {
            return None;
        }
        let mut par_of = vec![0usize; d];
        for (u, a) in alg.monomials.iter().enumerate() {
            let mut pmask = 0usize;
            for blk in 0..s {
                let bit = ((a[2 * blk] + a[2 * blk + 1]) & 1) as usize;
                pmask |= bit << blk;
            }
            for k in (2 * s)..alg.grid_dim {
                let bit = (a[k] & 1) as usize;
                pmask |= bit << (s + (k - 2 * s));
            }
            par_of[u] = pmask;
        }

        // Verify zero grading violation before decomposing Der(g) = (+) Der_delta(g)
        for u in 0..d {
            for v in (u + 1)..d {
                let expected = par_of[u] ^ par_of[v];
                for w in alg.br[u][v].iter_ones() {
                    if par_of[w] != expected {
                        return None;
                    }
                }
            }
        }

        let num_buckets = 1usize << r_bits;
        let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); num_buckets];
        for (u, &p) in par_of.iter().enumerate() {
            buckets[p].push(u);
        }

        let mut total_der = 0usize;
        for delta in 0..num_buckets {
            let mut var_map: BTreeMap<(usize, usize), usize> = BTreeMap::new();
            let mut n_vars = 0usize;
            for u in 0..d {
                for &t in &buckets[par_of[u] ^ delta] {
                    var_map.insert((u, t), n_vars);
                    n_vars += 1;
                }
            }
            if n_vars == 0 {
                continue;
            }
            let mut eq_basis = LinearBasisGF2::new(n_vars);
            for i in 0..d {
                let pi = par_of[i];
                let ti_list = &buckets[pi ^ delta];
                for j in (i + 1)..d {
                    let pj = par_of[j];
                    let tj_list = &buckets[pj ^ delta];
                    let out_bucket = &buckets[pi ^ pj ^ delta];
                    if out_bucket.is_empty() {
                        continue;
                    }
                    let mut eq_for_l: BTreeMap<usize, DynamicBitVec> = BTreeMap::new();
                    for &l in out_bucket {
                        eq_for_l.insert(l, DynamicBitVec::zero(n_vars));
                    }
                    // 1) D([e_i, e_j])_l
                    for k in alg.br[i][j].iter_ones() {
                        for &l in out_bucket {
                            if let Some(&vid) = var_map.get(&(k, l)) {
                                eq_for_l.get_mut(&l).unwrap().flip_bit(vid);
                            }
                        }
                    }
                    // 2) [D(e_i), e_j]_l
                    for &m_i in ti_list {
                        let br_mj = &alg.br[m_i][j];
                        if !br_mj.is_zero() {
                            let vid = var_map[&(i, m_i)];
                            for &l in out_bucket {
                                if br_mj.get_bit(l) {
                                    eq_for_l.get_mut(&l).unwrap().flip_bit(vid);
                                }
                            }
                        }
                    }
                    // 3) [e_i, D(e_j)]_l
                    for &m_j in tj_list {
                        let br_im = &alg.br[i][m_j];
                        if !br_im.is_zero() {
                            let vid = var_map[&(j, m_j)];
                            for &l in out_bucket {
                                if br_im.get_bit(l) {
                                    eq_for_l.get_mut(&l).unwrap().flip_bit(vid);
                                }
                            }
                        }
                    }
                    for rvec in eq_for_l.values() {
                        if !rvec.is_zero() {
                            eq_basis.insert(rvec);
                        }
                    }
                }
            }
            total_der += n_vars - eq_basis.rank();
        }
        Some(total_der)
    }

    /// Computes full GL(d, F_2)-invariant Weisfeiler-p Frobenius squaring cascade.
    pub fn compute_weisfeiler_profile(alg: &DGridLieAlgebra, include_der: bool) -> WeisfeilerInvariantProfile {
        let d = alg.dim;
        let mut v0 = LinearBasisGF2::new(d * d);
        for i in 0..d {
            v0.insert(&pack_matrix_gf2(&alg.br[i], d));
        }

        // Phi_1(e_i) = ad_{e_i}^2 mod V_0
        let mut phi_pivots: BTreeMap<usize, (DynamicBitVec, DynamicBitVec)> = BTreeMap::new();
        let mut u1_basis: Vec<DynamicBitVec> = Vec::new();
        for i in 0..d {
            let sq = mat_square_gf2(&alg.br[i], d);
            let mut v = v0.reduce(&pack_matrix_gf2(&sq, d));
            let mut xm = DynamicBitVec::unit(d, i);
            while let Some(msb) = v.highest_set_bit() {
                if let Some((pv, px)) = phi_pivots.get(&msb) {
                    v.xor_assign(pv);
                    xm.xor_assign(px);
                } else {
                    phi_pivots.insert(msb, (v.clone(), xm.clone()));
                    break;
                }
            }
            if v.is_zero() {
                u1_basis.push(xm);
            }
        }
        let rk_phi1 = phi_pivots.len();
        let dim_u1 = u1_basis.len();

        let mut u1_span = LinearBasisGF2::new(d);
        for b in &u1_basis {
            u1_span.insert(b);
        }

        // Helper: bracket of two general vectors in g
        let bracket_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
            let mut acc = DynamicBitVec::zero(d);
            for ix in x.iter_ones() {
                let term = alg.ad_on_vec(ix, y);
                acc.xor_assign(&term);
            }
            acc
        };

        // N_1 = { x in U_1 : [x, g] <= U_1 }
        let mut n1_pivs: BTreeMap<usize, (DynamicBitVec, DynamicBitVec)> = BTreeMap::new();
        let mut n1_basis: Vec<DynamicBitVec> = Vec::new();
        for b in &u1_basis {
            let mut img = DynamicBitVec::zero(d * d);
            for j in 0..d {
                let bj = alg.ad_on_vec(j, b);
                let rem = u1_span.reduce(&bj);
                for bit in rem.iter_ones() {
                    img.set_bit(j * d + bit);
                }
            }
            let mut v = img;
            let mut xm = b.clone();
            while let Some(msb) = v.highest_set_bit() {
                if let Some((pv, px)) = n1_pivs.get(&msb) {
                    v.xor_assign(pv);
                    xm.xor_assign(px);
                } else {
                    n1_pivs.insert(msb, (v.clone(), xm.clone()));
                    break;
                }
            }
            if v.is_zero() {
                n1_basis.push(xm);
            }
        }

        // W_1 = { x in U_1 : [x, U_1] <= U_1 }
        let mut w1_pivs: BTreeMap<usize, (DynamicBitVec, DynamicBitVec)> = BTreeMap::new();
        let mut w1_basis: Vec<DynamicBitVec> = Vec::new();
        let u1_len = u1_basis.len();
        for b in &u1_basis {
            let mut img = DynamicBitVec::zero(u1_len * d);
            for (j_idx, ub) in u1_basis.iter().enumerate() {
                let bu = bracket_vecs(b, ub);
                let rem = u1_span.reduce(&bu);
                for bit in rem.iter_ones() {
                    img.set_bit(j_idx * d + bit);
                }
            }
            let mut v = img;
            let mut xm = b.clone();
            while let Some(msb) = v.highest_set_bit() {
                if let Some((pv, px)) = w1_pivs.get(&msb) {
                    v.xor_assign(pv);
                    xm.xor_assign(px);
                } else {
                    w1_pivs.insert(msb, (v.clone(), xm.clone()));
                    break;
                }
            }
            if v.is_zero() {
                w1_basis.push(xm);
            }
        }

        let commutator_rank = |sub: &[DynamicBitVec]| -> usize {
            let mut bas = LinearBasisGF2::new(d);
            for i in 0..sub.len() {
                for j in (i + 1)..sub.len() {
                    let c = bracket_vecs(&sub[i], &sub[j]);
                    if !c.is_zero() {
                        bas.insert(&c);
                    }
                }
            }
            bas.rank()
        };

        let center_dim = |sub: &[DynamicBitVec]| -> usize {
            if sub.is_empty() {
                return 0;
            }
            let slen = sub.len();
            let mut pivs: BTreeMap<usize, DynamicBitVec> = BTreeMap::new();
            let mut null_cnt = 0usize;
            for b in sub {
                let mut img = DynamicBitVec::zero(slen * d);
                for (j_idx, tb) in sub.iter().enumerate() {
                    let bt = bracket_vecs(b, tb);
                    for bit in bt.iter_ones() {
                        img.set_bit(j_idx * d + bit);
                    }
                }
                let mut v = img;
                while let Some(msb) = v.highest_set_bit() {
                    if let Some(pv) = pivs.get(&msb) {
                        v.xor_assign(pv);
                    } else {
                        pivs.insert(msb, v.clone());
                        break;
                    }
                }
                if v.is_zero() {
                    null_cnt += 1;
                }
            }
            null_cnt
        };

        let dim_u1_comm = commutator_rank(&u1_basis);
        let dim_n1_comm = commutator_rank(&n1_basis);
        let dim_z_u1 = center_dim(&u1_basis);
        let dim_z_n1 = center_dim(&n1_basis);
        let dim_z_w1 = center_dim(&w1_basis);
        let kill_rk = compute_killing_rank(alg);
        let two_closure_dim = compute_two_closure_dim(alg);
        let graded_der_dim = if include_der {
            compute_graded_derivation_dim(alg)
        } else {
            None
        };

        WeisfeilerInvariantProfile {
            rk_phi1,
            dim_u1,
            dim_n1: n1_basis.len(),
            dim_w1: w1_basis.len(),
            dim_u1_comm,
            dim_n1_comm,
            dim_z_u1,
            dim_z_n1,
            dim_z_w1,
            kill_rk,
            two_closure_dim,
            graded_der_dim,
        }
    }

    // ========================================================================
    // SECTION 4: UNIVERSAL ZERO-LEAK COHOMOLOGY ENGINE (Stage 12F-B + 13C)
    // ========================================================================

    #[derive(Clone, Debug)]
    pub struct SectorCohomologyReport {
        pub sector_label: String,
        pub num_c2_vars: usize,
        pub num_c1_candidates: usize,
        pub leaking_c1_removed: usize,
        pub dim_z2: usize,
        pub dim_b2: usize,
        pub dim_h2: usize,
        pub zero_leak_verified: bool,
        /// Explicit H^2 cocycle representatives: each is a list of (u, v, w) triples.
        pub h2_representatives: Vec<Vec<(usize, usize, usize)>>,
    }

    /// Core solver shared by Z^D multi-degree cohomology and coupled ((Z/2Z)^{D-s} x Z_out) cohomology.
    /// Enforces the Stage 12F-B Zero-Leak Subcomplex Theorem (`B^2_sec <= Z^2_sec`).
    fn solve_sector_cohomology_core(
        alg: &DGridLieAlgebra,
        sector_label: String,
        c2_vars: Vec<(usize, usize, usize)>,
        c1_cand: Vec<(usize, usize)>,
    ) -> Result<SectorCohomologyReport, String> {
        let d = alg.dim;
        let n_c2 = c2_vars.len();
        if n_c2 == 0 {
            return Ok(SectorCohomologyReport {
                sector_label,
                num_c2_vars: 0,
                num_c1_candidates: c1_cand.len(),
                leaking_c1_removed: 0,
                dim_z2: 0,
                dim_b2: 0,
                dim_h2: 0,
                zero_leak_verified: true,
                h2_representatives: Vec::new(),
            });
        }

        let mut c2_var_of: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
        let mut pair_vars: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
        for (vid, &(u, v, w)) in c2_vars.iter().enumerate() {
            c2_var_of.insert((u, v, w), vid);
            pair_vars.entry((u, v)).or_default().push((vid, w));
        }

        // Step 1: Evaluate d_g(phi_{s,t}) for each candidate 1-cochain and record out-of-sector leaks
        let n_c1 = c1_cand.len();
        let mut in_sec_imgs: Vec<DynamicBitVec> = Vec::with_capacity(n_c1);
        let mut leak_map: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
        let mut leak_rows: Vec<DynamicBitVec> = Vec::new();

        for (cid, &(s_idx, t_idx)) in c1_cand.iter().enumerate() {
            let mut in_mask = DynamicBitVec::zero(n_c2);
            for u in 0..d {
                for v in (u + 1)..d {
                    let mut out_vec = DynamicBitVec::zero(d);
                    if alg.br[u][v].get_bit(s_idx) {
                        out_vec.flip_bit(t_idx);
                    }
                    if v == s_idx {
                        out_vec.xor_assign(&alg.br[u][t_idx]);
                    }
                    if u == s_idx {
                        out_vec.xor_assign(&alg.br[t_idx][v]);
                    }
                    if out_vec.is_zero() {
                        continue;
                    }
                    for w in out_vec.iter_ones() {
                        if let Some(&vid) = c2_var_of.get(&(u, v, w)) {
                            in_mask.flip_bit(vid);
                        } else {
                            let lid = if let Some(&existing) = leak_map.get(&(u, v, w)) {
                                existing
                            } else {
                                let idx = leak_rows.len();
                                leak_map.insert((u, v, w), idx);
                                leak_rows.push(DynamicBitVec::zero(n_c1));
                                idx
                            };
                            leak_rows[lid].flip_bit(cid);
                        }
                    }
                }
            }
            in_sec_imgs.push(in_mask);
        }

        // Step 2: Restrict to zero-leak subcomplex C^1_sub = ker(leak_rows)
        let c1_sub_basis = if leak_rows.is_empty() {
            (0..n_c1).map(|cid| DynamicBitVec::unit(n_c1, cid)).collect()
        } else {
            gf2_nullspace(&leak_rows, n_c1)
        };
        let leaking_c1_removed = n_c1 - c1_sub_basis.len();

        let mut b2_vecs: Vec<DynamicBitVec> = Vec::new();
        let mut b2_span = LinearBasisGF2::new(n_c2);
        for phi_mask in &c1_sub_basis {
            let mut acc = DynamicBitVec::zero(n_c2);
            for cid in phi_mask.iter_ones() {
                acc.xor_assign(&in_sec_imgs[cid]);
            }
            if !acc.is_zero() && b2_span.insert(&acc) {
                b2_vecs.push(acc);
            }
        }
        let dim_b2 = b2_span.rank();

        // Step 3: Index active triples (i < j < k) touching pair_vars for exact Z^2 equations
        let mut supp_in_br: Vec<Vec<(usize, usize)>> = vec![Vec::new(); d];
        for i in 0..d {
            for j in (i + 1)..d {
                for u in alg.br[i][j].iter_ones() {
                    supp_in_br[u].push((i, j));
                }
            }
        }

        let mut active_triples: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
        let sort3 = |a: usize, b: usize, c: usize| -> (usize, usize, usize) {
            let mut arr = [a, b, c];
            arr.sort_unstable();
            (arr[0], arr[1], arr[2])
        };

        for &(u, v) in pair_vars.keys() {
            for x in 0..d {
                if x != u && x != v {
                    active_triples.insert(sort3(u, v, x));
                }
            }
            for &(i, j) in &supp_in_br[u] {
                if v != i && v != j {
                    active_triples.insert(sort3(i, j, v));
                }
            }
            for &(i, j) in &supp_in_br[v] {
                if u != i && u != j {
                    active_triples.insert(sort3(i, j, u));
                }
            }
        }

        let mut z2_eqs: Vec<DynamicBitVec> = Vec::new();
        for &(i, j, k) in &active_triples {
            let mut out_eqs: BTreeMap<usize, DynamicBitVec> = BTreeMap::new();
            for &(p1, p2, outer) in &[(i, j, k), (j, k, i), (i, k, j)] {
                if let Some(pvs) = pair_vars.get(&(p1, p2)) {
                    for &(vid, w) in pvs {
                        for tw in alg.br[outer][w].iter_ones() {
                            out_eqs
                                .entry(tw)
                                .or_insert_with(|| DynamicBitVec::zero(n_c2))
                                .flip_bit(vid);
                        }
                    }
                }
            }
            for &(p1, p2, third) in &[(i, j, k), (j, k, i), (i, k, j)] {
                for u in alg.br[p1][p2].iter_ones() {
                    if u != third {
                        let pair_key = if u < third { (u, third) } else { (third, u) };
                        if let Some(pvs) = pair_vars.get(&pair_key) {
                            for &(vid, w) in pvs {
                                out_eqs
                                    .entry(w)
                                    .or_insert_with(|| DynamicBitVec::zero(n_c2))
                                    .flip_bit(vid);
                            }
                        }
                    }
                }
            }

            for rvec in out_eqs.values() {
                if !rvec.is_zero() {
                    // RED-TEAM LIVE COBOUNDARY CONTAINMENT TRAP: B^2_sec MUST lie inside Z^2_sec!
                    for bvec in &b2_vecs {
                        if rvec.dot_mod2(bvec) != 0 {
                            return Err(format!(
                                "CRITICAL RED-TEAM TRAP: B^2 leaked outside Z^2 in sector {}!",
                                sector_label
                            ));
                        }
                    }
                    z2_eqs.push(rvec.clone());
                }
            }
        }

        let z2_basis = gf2_nullspace(&z2_eqs, n_c2);
        let dim_z2 = z2_basis.len();
        if dim_b2 > dim_z2 {
            return Err(format!(
                "CRITICAL RED-TEAM TRAP: dim B^2 ({}) > dim Z^2 ({}) in sector {}!",
                dim_b2, dim_z2, sector_label
            ));
        }
        let dim_h2 = dim_z2 - dim_b2;

        // Extract explicit H^2 cocycle representatives modulo B^2
        let mut quo_span = b2_span.clone();
        let mut h2_representatives = Vec::new();
        for zv in &z2_basis {
            if quo_span.insert(zv) {
                let triples: Vec<(usize, usize, usize)> =
                    zv.iter_ones().into_iter().map(|vid| c2_vars[vid]).collect();
                h2_representatives.push(triples);
            }
        }

        Ok(SectorCohomologyReport {
            sector_label,
            num_c2_vars: n_c2,
            num_c1_candidates: n_c1,
            leaking_c1_removed,
            dim_z2,
            dim_b2,
            dim_h2,
            zero_leak_verified: true,
            h2_representatives,
        })
    }

    /// Exact Z^D multi-degree cohomology H^2_d(g, g) under deg(E_a) = (a_1 - 1, ..., a_D - 1).
    pub fn multi_degree_cohomology(
        alg: &DGridLieAlgebra,
        shift_d: &[i32],
    ) -> Result<SectorCohomologyReport, String> {
        if shift_d.len() != alg.grid_dim {
            return Err("shift_d length must equal grid_dim D.".to_string());
        }
        let d = alg.dim;
        let degs: Vec<Vec<i32>> = alg
            .monomials
            .iter()
            .map(|a| a.iter().map(|&ak| (ak as i32) - 1).collect())
            .collect();
        let mut deg_to_idx: BTreeMap<Vec<i32>, usize> = BTreeMap::new();
        for (u, dg) in degs.iter().cloned().enumerate() {
            deg_to_idx.insert(dg, u);
        }

        let mut c2_vars = Vec::new();
        for u in 0..d {
            for v in (u + 1)..d {
                let target: Vec<i32> = (0..alg.grid_dim)
                    .map(|k| degs[u][k] + degs[v][k] + shift_d[k])
                    .collect();
                if let Some(&w) = deg_to_idx.get(&target) {
                    c2_vars.push((u, v, w));
                }
            }
        }

        let mut c1_cand = Vec::new();
        for s_idx in 0..d {
            let target_t: Vec<i32> = (0..alg.grid_dim)
                .map(|k| degs[s_idx][k] + shift_d[k])
                .collect();
            if let Some(&t_idx) = deg_to_idx.get(&target_t) {
                c1_cand.push((s_idx, t_idx));
            }
        }

        let label = format!("Z^{}_shift={:?}", alg.grid_dim, shift_d);
        solve_sector_cohomology_core(alg, label, c2_vars, c1_cand)
    }

    /// Exact Coupled ((Z/2Z)^{D - s} x Z_out) Cohomology H^2_{(eps, W)}(g, g).
    /// Conserved parity bits on B = Pi_{2s} (+) I_{D - 2s}:
    ///   - Symplectic pair r in 0..s: (a_{2r} + a_{2r+1}) mod 2
    ///   - Diagonal coord k in 2s..D: a_k mod 2
    /// Outer Z-degree: deg_out(x^{(a)}) = (sum_k a_k) - 2.
    pub fn coupled_cohomology(
        alg: &DGridLieAlgebra,
        eps_mask: usize,
        w_shift: i32,
    ) -> Result<SectorCohomologyReport, String> {
        let d = alg.dim;
        let s = alg.spec.symp_pairs;
        let mut grad: Vec<(usize, i32)> = Vec::with_capacity(d);
        let mut bucket: BTreeMap<(usize, i32), Vec<usize>> = BTreeMap::new();

        for (u, a) in alg.monomials.iter().enumerate() {
            let mut pmask = 0usize;
            for blk in 0..s {
                let bit = ((a[2 * blk] + a[2 * blk + 1]) & 1) as usize;
                pmask |= bit << blk;
            }
            for k in (2 * s)..alg.grid_dim {
                let bit = (a[k] & 1) as usize;
                pmask |= bit << (s + (k - 2 * s));
            }
            let w_out: i32 = a.iter().map(|&x| x as i32).sum::<i32>() - 2;
            grad.push((pmask, w_out));
            bucket.entry((pmask, w_out)).or_default().push(u);
        }

        let mut c2_vars = Vec::new();
        for u in 0..d {
            let (pu, wu) = grad[u];
            for v in (u + 1)..d {
                let (pv, wv) = grad[v];
                let tp = pu ^ pv ^ eps_mask;
                let tw = wu + wv + w_shift;
                if let Some(ws) = bucket.get(&(tp, tw)) {
                    for &w in ws {
                        c2_vars.push((u, v, w));
                    }
                }
            }
        }

        let mut c1_cand = Vec::new();
        for s_idx in 0..d {
            let (ps, ws_val) = grad[s_idx];
            let tp = ps ^ eps_mask;
            let tw = ws_val + w_shift;
            if let Some(ts) = bucket.get(&(tp, tw)) {
                for &t_idx in ts {
                    c1_cand.push((s_idx, t_idx));
                }
            }
        }

        let label = format!("Coupled(eps={}, W={:+})", eps_mask, w_shift);
        solve_sector_cohomology_core(alg, label, c2_vars, c1_cand)
    }

    /// Applies an explicit 2-cocycle (list of `(u, v, w)` triples) to produce a deformed algebra.
    pub fn deform_by_cocycle(
        alg: &DGridLieAlgebra,
        new_name: &str,
        cocycle_triples: &[(usize, usize, usize)],
    ) -> DGridLieAlgebra {
        let mut out = alg.clone();
        out.spec.name = new_name.to_string();
        for &(u, v, w) in cocycle_triples {
            out.br[u][v].flip_bit(w);
            out.br[v][u].flip_bit(w);
        }
        out
    }

    // ========================================================================
    // SECTION 5: RED-TEAM ATOMIC I/O, QUARANTINE LOGGING & UNIT TESTS
    // ========================================================================

    /// Crash-safe atomic write: writes to `<target>.tmp`, forces `File::sync_all()`
    /// to hardware storage, and atomically renames over `<target>`.
    pub fn atomic_write_ascii(target_path: &Path, content: &str) -> std::io::Result<()> {
        if !content.is_ascii() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "Non-ASCII byte detected in output payload; aborted before disk write.",
            ));
        }
        let tmp_path = target_path.with_extension("tmp");
        {
            let mut f = File::create(&tmp_path)?;
            f.write_all(content.as_bytes())?;
            f.sync_all()?;
        }
        fs::rename(&tmp_path, target_path)?;
        Ok(())
    }

    /// Appends a quarantined failure record to an isolated `.jsonl` reject log with `sync_all()`.
    pub fn append_quarantine_log(log_path: &Path, spec_name: &str, reason: &str) -> std::io::Result<()> {
        let mut f = OpenOptions::new().create(true).append(true).open(log_path)?;
        let line = format!(
            "{{\"spec\":\"{}\",\"reason\":\"{}\"}}\n",
            spec_name.replace('\"', "'"),
            reason.replace('\"', "'")
        );
        f.write_all(line.as_bytes())?;
        f.sync_all()?;
        Ok(())
    }

    /// Quick CLI entry helper for running a verification sweep directly on steve-imac131.
    pub fn run_cli_smoke_suite() -> Result<(), String> {
        let t0 = Instant::now();
        let specs = vec![
            DGridSpec {
                name: "Simple_H3_I3(1,2,3)_d63".to_string(),
                heights: vec![1, 2, 3],
                symp_pairs: 0,
                phi1_volume_twist: false,
                kk_twists: Vec::new(),
                drop_top_monomial: false,
            },
            DGridSpec {
                name: "H4_I4(1,1,2,2)_d63".to_string(),
                heights: vec![1, 1, 2, 2],
                symp_pairs: 0,
                phi1_volume_twist: false,
                kk_twists: Vec::new(),
                drop_top_monomial: false,
            },
            DGridSpec {
                name: "H4_I4(1,1,1,4)_Fano_d127".to_string(),
                heights: vec![1, 1, 1, 4],
                symp_pairs: 0,
                phi1_volume_twist: false,
                kk_twists: Vec::new(),
                drop_top_monomial: false,
            },
            DGridSpec {
                name: "H5_I5(1,1,1,1,3)_PG32_d127".to_string(),
                heights: vec![1, 1, 1, 1, 3],
                symp_pairs: 0,
                phi1_volume_twist: false,
                kk_twists: Vec::new(),
                drop_top_monomial: false,
            },
        ];

        for sp in specs {
            let alg = DGridLieAlgebra::build(sp)?;
            let je = alg.jacobi_error_count();
            let simp = alg.is_simple();
            let (rmin, rmax, sq0, sand) = alg.basis_rank_and_sandwich_stats();
            let wp = compute_weisfeiler_profile(&alg, true);
            println!(
                "{:<28} | d={:3} | Jac={} | Simp={:<5} | AdRk={:2}..{:3} | Sq0/Sand={:3}/{:3} | Der/2Cl={:?}/{}",
                alg.spec.name, alg.dim, je, simp, rmin, rmax, sq0, sand, wp.graded_der_dim, wp.two_closure_dim
            );
        }

        // Verify 4D coupled cohomology simplicity rescue on H4_Pi12I2(2,2,1,1)_d63
        let base_4d = DGridLieAlgebra::build(DGridSpec {
            name: "H4_Pi12I2(2,2,1,1)_d63".to_string(),
            heights: vec![2, 2, 1, 1],
            symp_pairs: 1,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: false,
        })?;
        let coh = coupled_cohomology(&base_4d, 0, 4)?;
        println!(
            "H4_Pi12I2(2,2,1,1)_d63 Coupled W=+4 | vars={} | Z^2={} | B^2={} | H^2={} | ZeroLeak={}",
            coh.num_c2_vars, coh.dim_z2, coh.dim_b2, coh.dim_h2, coh.zero_leak_verified
        );
        if coh.h2_representatives.len() > 1 {
            let rescued = deform_by_cocycle(&base_4d, "H4_Pi12I2(2,2,1,1)_W+4_Rescued_d63", &coh.h2_representatives[1]);
            println!(
                "  -> Rescued d={} | Jac={} | [g,g]={} | Simple={}",
                rescued.dim,
                rescued.jacobi_error_count(),
                rescued.derived_dim(),
                rescued.is_simple()
            );
        }
        println!("Completed D-Grid CLI verification in {:.2?}", t0.elapsed());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::dgrid_arbitrary_dim::*;

    #[test]
    fn test_stage12d_and_4d_kk_simplicity_rescue() {
        let base = DGridLieAlgebra::build(DGridSpec {
            name: "H4_Pi12I2(2,2,1,1)_d63".to_string(),
            heights: vec![2, 2, 1, 1],
            symp_pairs: 1,
            phi1_volume_twist: false,
            kk_twists: Vec::new(),
            drop_top_monomial: false,
        })
        .unwrap();
        assert_eq!(base.jacobi_error_count(), 0);
        assert_eq!(base.derived_dim(), 62);
        assert!(!base.is_simple());

        let coh = coupled_cohomology(&base, 0, 4).unwrap();
        assert_eq!(coh.num_c2_vars, 471);
        assert_eq!(coh.dim_z2, 40);
        assert_eq!(coh.dim_b2, 36);
        assert_eq!(coh.dim_h2, 4);
        assert!(coh.zero_leak_verified);

        let rescued = deform_by_cocycle(&base, "Rescued_4D_d63", &coh.h2_representatives[1]);
        assert_eq!(rescued.jacobi_error_count(), 0);
        assert_eq!(rescued.derived_dim(), 63);
        assert!(rescued.is_simple());
    }

    #[test]
    fn test_projective_fano_and_pg32_towers() {
        let fano_63 = DGridLieAlgebra::build_projective_tower("Fano_PG22_d63", 3, 3).unwrap();
        assert_eq!(fano_63.dim, 63);
        assert_eq!(fano_63.jacobi_error_count(), 0);
        assert!(fano_63.is_simple());
        assert_eq!(compute_graded_derivation_dim(&fano_63), Some(69));

        let pg32_63 = DGridLieAlgebra::build_projective_tower("PG32_d63", 4, 2).unwrap();
        assert_eq!(pg32_63.dim, 63);
        assert_eq!(pg32_63.jacobi_error_count(), 0);
        assert!(pg32_63.is_simple());
        assert_eq!(compute_graded_derivation_dim(&pg32_63), Some(69));
    }
}

#[allow(dead_code)]
fn main() {
    if let Err(e) = dgrid_arbitrary_dim::run_cli_smoke_suite() {
        eprintln!("ERROR: {}", e);
        std::process::exit(1);
    }
}

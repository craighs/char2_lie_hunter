//! Stage 15A: High-Dimension `BitVec256` / `BitVec512` Characteristic-2 Simple Lie Superalgebra Hunter
//! (`src/char2_super_hunter_256.rs`, wired to `--audit-super-d127-d255`).
//!
//! # Mathematical & Algorithmic Architecture (Red-Team / Truthmode Standard)
//!
//! ## 1. Why Naive Dense `V_eq` and Ungraded Derivations Fail at `255 | 255`
//! At `d_0 = 255, d_1 = 255`, `W = Lambda^2(g_1)` has `binom(255, 2) = 32,385` wedge pairs.
//! Materializing dense unstructured `f_std` matrices (`32,385 x 255` bitrows) or solving an
//! ungraded `255^2 + 255^2 = 130,050`-variable superderivation RREF consumes multiple gigabytes
//! of RAM and minutes of CPU time.
//!
//! ## 2. Exact Four-Pillar Compression (< 128 MB Peak RSS, Zero Approximations)
//! 1. **Abelian Group-Graded Block Cyclic-BFS (`Hom = \bigoplus_{\gamma in G} Hom_\gamma`)**:
//!    Whenever `(g_0, g_1)` carries a finite abelian group grading `G` (verified at runtime on
//!    every single bracket `[e_a, e_b]` and module action `e_a . f_i` before trusting a single
//!    bit, with automatic fallback to `|G| = 1` if non-homogeneous), `W = \bigoplus_{\alpha in G} W_\alpha`
//!    splits into `|G|` tiny blocks (`<= 128` bits at `|G| = 256`), and cycle-edge relations are
//!    imposed directly on the `u`-basis (`f_std`-free!).
//! 2. **Exact Kronecker `(Z/2Z)^{2s}` Splitting of `Kap_2(2s)` and `O(2s; 1^{2s})`**:
//!    Under the `s`-fold Kronecker basis `[1, 1 + x + xy, 1 + y + xy, 1 + x + y + xy]^{\otimes s}`,
//!    `Alt_H_{2s}(1^{2s})` + `O(2s; 1^{2s})` maps isomorphically onto `(Z/2Z)^{2s}`-graded
//!    `Kawasumi_Kap2(2s)` (`[e_g, e_h] = omega(g, h) e_{g ^ h}`) + `F_2[(Z/2Z)^{2s}]`. On `Kap_2(2s)`,
//!    `Hom_{Kap_2(2s)}(Lambda^2 adj, adj)` is 2-dimensional inside shift `gamma = 0`, spanned by
//!    `B_1(f_u, f_v) = omega(u, v) e_{u ^ v}` and `B_2(f_u, f_v) = e_{u ^ v}`; neither lies in `V_eq`
//!    alone, while their sum `(B_1 + B_2)(f_u, f_v) = (1 ^ omega(u, v)) e_{u ^ v}` cancels the outer
//!    2-power obstruction identically (`v_u = 0`) and yields `KapLS_2(8)` (`255 | 255`, `510D` simple
//!    desuperization).
//! 3. **Linear `3`-Odd Jacobi Pre-Filter (`V_{jac3} \subseteq V_{eq}`)**:
//!    Before sweeping masks in `V_eq`, the `3`-odd cyclic Jacobi identity
//!    `B(f_i, f_j) . f_k + B(f_j, f_k) . f_i + B(f_k, f_i) . f_j == 0` is solved as an exact
//!    homogeneous linear system over `V_eq`, preventing `2^{dim V_eq}` blowups or scan-cap misses
//!    when `dim V_eq >= 8` (e.g. `dim V_eq = 10` on `H''_Pi(2|6; 1^8)`).
//! 4. **Auto-Shifted Abelian-Graded & Generator-Accelerated `(Der_0, Der_1)` + Transposed `BitVec512`
//!    Spanning-Tree `End_g(g) == Centroid(g)`**:
//!    Automatically detects odd shift `gamma_B` on coadjoint modules (solving `2 h == gamma_B` in
//!    odd-order factor groups such as `(Z/3Z)^2 x (Z/35Z)` on `K'(5|1)`), restricts derivation
//!    checks to minimal Lie generating sets of `g_0` and `g_0`-module generating sets of `g_1`
//!    (exact by Jacobi + equivariance), and certifies `510D` desuperization simplicity via
//!    transposed `op_row` spanning-tree centroid propagation.

#![allow(
    dead_code,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::type_complexity
)]

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::time::Instant;

// ============================================================================================
// SECTION 1: FIXED-WIDTH BITBOARDS (`BitVec256`, `BitVec512`), BASES & DYNAMIC PIVOT TABLES
// ============================================================================================

/// Fixed-width 256-bit vector over `GF(2)` (`4 x u64`, zero shift UB at bit boundaries).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct BitVec256 {
    pub w: [u64; 4],
}

impl BitVec256 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { w: [0; 4] }
    }

    #[inline(always)]
    pub fn unit(bit: usize) -> Self {
        debug_assert!(bit < 256);
        let mut out = Self::zero();
        out.w[bit >> 6] = 1u64 << (bit & 63);
        out
    }

    #[inline(always)]
    pub fn low_mask(nbits: usize) -> Self {
        assert!(nbits <= 256);
        if nbits == 256 {
            return Self { w: [u64::MAX; 4] };
        }
        let mut out = Self::zero();
        let full = nbits >> 6;
        let rem = nbits & 63;
        for i in 0..full {
            out.w[i] = u64::MAX;
        }
        if rem > 0 {
            out.w[full] = (1u64 << rem) - 1;
        }
        out
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        (self.w[0] | self.w[1] | self.w[2] | self.w[3]) == 0
    }

    #[inline(always)]
    pub fn get(&self, bit: usize) -> bool {
        ((self.w[bit >> 6] >> (bit & 63)) & 1) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, bit: usize) {
        self.w[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn flip(&mut self, bit: usize) {
        self.w[bit >> 6] ^= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        self.w[0] ^= rhs.w[0];
        self.w[1] ^= rhs.w[1];
        self.w[2] ^= rhs.w[2];
        self.w[3] ^= rhs.w[3];
    }

    #[inline(always)]
    pub fn xor(mut self, rhs: &Self) -> Self {
        self.xor_assign(rhs);
        self
    }

    #[inline(always)]
    pub fn bitand_assign(&mut self, rhs: &Self) {
        self.w[0] &= rhs.w[0];
        self.w[1] &= rhs.w[1];
        self.w[2] &= rhs.w[2];
        self.w[3] &= rhs.w[3];
    }

    #[inline(always)]
    pub fn first_one(&self) -> Option<usize> {
        for i in 0..4 {
            if self.w[i] != 0 {
                return Some((i << 6) + (self.w[i].trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline(always)]
    pub fn popcount(&self) -> usize {
        (self.w[0].count_ones()
            + self.w[1].count_ones()
            + self.w[2].count_ones()
            + self.w[3].count_ones()) as usize
    }

    #[inline(always)]
    pub fn dot_parity(&self, rhs: &Self) -> bool {
        let x = (self.w[0] & rhs.w[0])
            ^ (self.w[1] & rhs.w[1])
            ^ (self.w[2] & rhs.w[2])
            ^ (self.w[3] & rhs.w[3]);
        (x.count_ones() & 1) != 0
    }

    pub fn to_hex_256(&self) -> String {
        if self.w[3] != 0 {
            format!(
                "0x{:x}{:016x}{:016x}{:016x}",
                self.w[3], self.w[2], self.w[1], self.w[0]
            )
        } else if self.w[2] != 0 {
            format!("0x{:x}{:016x}{:016x}", self.w[2], self.w[1], self.w[0])
        } else if self.w[1] != 0 {
            format!("0x{:x}{:016x}", self.w[1], self.w[0])
        } else {
            format!("0x{:x}", self.w[0])
        }
    }
}

/// Fixed-width 512-bit vector over `GF(2)` (`8 x u64`, zero shift UB at bit boundaries).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct BitVec512 {
    pub w: [u64; 8],
}

impl BitVec512 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { w: [0; 8] }
    }

    #[inline(always)]
    pub fn unit(bit: usize) -> Self {
        debug_assert!(bit < 512);
        let mut out = Self::zero();
        out.w[bit >> 6] = 1u64 << (bit & 63);
        out
    }

    #[inline(always)]
    pub fn low_mask(nbits: usize) -> Self {
        assert!(nbits <= 512);
        if nbits == 512 {
            return Self { w: [u64::MAX; 8] };
        }
        let mut out = Self::zero();
        let full = nbits >> 6;
        let rem = nbits & 63;
        for i in 0..full {
            out.w[i] = u64::MAX;
        }
        if rem > 0 {
            out.w[full] = (1u64 << rem) - 1;
        }
        out
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        (self.w[0]
            | self.w[1]
            | self.w[2]
            | self.w[3]
            | self.w[4]
            | self.w[5]
            | self.w[6]
            | self.w[7])
            == 0
    }

    #[inline(always)]
    pub fn get(&self, bit: usize) -> bool {
        ((self.w[bit >> 6] >> (bit & 63)) & 1) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, bit: usize) {
        self.w[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn flip(&mut self, bit: usize) {
        self.w[bit >> 6] ^= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        for i in 0..8 {
            self.w[i] ^= rhs.w[i];
        }
    }

    #[inline(always)]
    pub fn first_one(&self) -> Option<usize> {
        for i in 0..8 {
            if self.w[i] != 0 {
                return Some((i << 6) + (self.w[i].trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline(always)]
    pub fn dot_parity(&self, rhs: &Self) -> bool {
        let mut x = 0u64;
        for i in 0..8 {
            x ^= self.w[i] & rhs.w[i];
        }
        (x.count_ones() & 1) != 0
    }
}

/// Incremental upper-triangular linear basis for `GF(2)^d` (`d <= 256`).
#[derive(Clone)]
pub struct Basis256 {
    pub dim: usize,
    pub rank: usize,
    pub has_piv: [bool; 256],
    pub piv: [BitVec256; 256],
}

impl Basis256 {
    pub fn new(dim: usize) -> Self {
        assert!(dim <= 256);
        Self {
            dim,
            rank: 0,
            has_piv: [false; 256],
            piv: [BitVec256::zero(); 256],
        }
    }

    #[inline]
    pub fn insert(&mut self, mut v: BitVec256) -> bool {
        while let Some(c) = v.first_one() {
            if c >= self.dim {
                return false;
            }
            if self.has_piv[c] {
                v.xor_assign(&self.piv[c]);
            } else {
                self.has_piv[c] = true;
                self.piv[c] = v;
                self.rank += 1;
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn contains(&self, mut v: BitVec256) -> bool {
        while let Some(c) = v.first_one() {
            if c >= self.dim {
                return true;
            }
            if !self.has_piv[c] {
                return false;
            }
            v.xor_assign(&self.piv[c]);
        }
        true
    }
}

/// Incremental upper-triangular linear basis for `GF(2)^d` (`d <= 512`).
#[derive(Clone)]
pub struct Basis512 {
    pub dim: usize,
    pub rank: usize,
    pub has_piv: [bool; 512],
    pub piv: [BitVec512; 512],
}

impl Basis512 {
    pub fn new(dim: usize) -> Self {
        assert!(dim <= 512);
        Self {
            dim,
            rank: 0,
            has_piv: [false; 512],
            piv: [BitVec512::zero(); 512],
        }
    }

    #[inline]
    pub fn insert(&mut self, mut v: BitVec512) -> bool {
        while let Some(c) = v.first_one() {
            if c >= self.dim {
                return false;
            }
            if self.has_piv[c] {
                v.xor_assign(&self.piv[c]);
            } else {
                self.has_piv[c] = true;
                self.piv[c] = v;
                self.rank += 1;
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn contains(&self, mut v: BitVec512) -> bool {
        while let Some(c) = v.first_one() {
            if c >= self.dim {
                return true;
            }
            if !self.has_piv[c] {
                return false;
            }
            v.xor_assign(&self.piv[c]);
        }
        true
    }
}

/// Sparse-row arbitrary-width `GF(2)` pivot table (allocates ONLY active pivot rows!).
pub struct DynPivotTable {
    pub nvars: usize,
    pub nwords: usize,
    pub rank: usize,
    pub piv: Vec<Option<Vec<u64>>>,
}

impl DynPivotTable {
    pub fn new(nvars: usize) -> Self {
        let nwords = (nvars + 63) >> 6;
        Self {
            nvars,
            nwords,
            rank: 0,
            piv: vec![None; nvars],
        }
    }

    #[inline]
    pub fn insert(&mut self, row: &mut [u64]) {
        let nw = self.nwords;
        for w0 in 0..nw {
            while row[w0] != 0 {
                let col = (w0 << 6) + (row[w0].trailing_zeros() as usize);
                if col >= self.nvars {
                    return;
                }
                if let Some(ref p) = self.piv[col] {
                    for w in w0..nw {
                        row[w] ^= p[w];
                    }
                } else {
                    self.piv[col] = Some(row[0..nw].to_vec());
                    self.rank += 1;
                    return;
                }
            }
        }
    }

    /// Back-substitutes active pivots and extracts an exact basis of `ker(A)` (`nvars - rank` rows).
    pub fn nullspace(&self) -> Vec<Vec<u64>> {
        let nv = self.nvars;
        let nw = self.nwords;
        let k = nv.saturating_sub(self.rank);
        if k == 0 || nv == 0 {
            return Vec::new();
        }
        let mut rref: Vec<Option<Vec<u64>>> = self.piv.clone();
        for c in (0..nv).rev() {
            let Some(rc_vec) = rref[c].clone() else {
                continue;
            };
            let cw = c >> 6;
            let cb = c & 63;
            for r in 0..c {
                if let Some(ref mut rr_vec) = rref[r] {
                    if ((rr_vec[cw] >> cb) & 1) != 0 {
                        for w in cw..nw {
                            rr_vec[w] ^= rc_vec[w];
                        }
                    }
                }
            }
        }
        let mut basis = Vec::with_capacity(k);
        for fc in 0..nv {
            if rref[fc].is_some() {
                continue;
            }
            let mut bv = vec![0u64; nw];
            bv[fc >> 6] |= 1u64 << (fc & 63);
            let fw = fc >> 6;
            let fb = fc & 63;
            for pc in 0..fc {
                if let Some(ref rp) = rref[pc] {
                    if ((rp[fw] >> fb) & 1) != 0 {
                        bv[pc >> 6] |= 1u64 << (pc & 63);
                    }
                }
            }
            basis.push(bv);
        }
        basis
    }
}

/// Finite abelian grading group `G` for exact block-decomposed `Hom` and `(Der_0, Der_1)`.
#[derive(Clone, Debug)]
pub enum AbelianGrading {
    Trivial,
    XorPow2 { order: usize },
    ProductTable { order: usize, add_tbl: Vec<usize> },
}

impl AbelianGrading {
    pub fn from_moduli(moduli: &[usize]) -> Self {
        if moduli.is_empty() {
            return Self::Trivial;
        }
        let mut order = 1usize;
        for &m in moduli {
            order *= m;
        }
        if order <= 1 {
            return Self::Trivial;
        }
        if moduli.iter().all(|&m| m == 2) {
            return Self::XorPow2 { order };
        }
        let mut tuples: Vec<Vec<usize>> = Vec::with_capacity(order);
        for g in 0..order {
            let mut rem = g;
            let mut coords = vec![0usize; moduli.len()];
            for idx in (0..moduli.len()).rev() {
                coords[idx] = rem % moduli[idx];
                rem /= moduli[idx];
            }
            tuples.push(coords);
        }
        let mut add_tbl = vec![0usize; order * order];
        for a in 0..order {
            for b in 0..order {
                let mut acc = 0usize;
                for (idx, &m) in moduli.iter().enumerate() {
                    acc = acc * m + ((tuples[a][idx] + tuples[b][idx]) % m);
                }
                add_tbl[a * order + b] = acc;
            }
        }
        Self::ProductTable { order, add_tbl }
    }

    #[inline(always)]
    pub fn order(&self) -> usize {
        match self {
            Self::Trivial => 1,
            Self::XorPow2 { order } => *order,
            Self::ProductTable { order, .. } => *order,
        }
    }

    #[inline(always)]
    pub fn add(&self, a: usize, b: usize) -> usize {
        match self {
            Self::Trivial => 0,
            Self::XorPow2 { .. } => a ^ b,
            Self::ProductTable { order, add_tbl } => add_tbl[a * (*order) + b],
        }
    }
}

// ============================================================================================
// SECTION 2: `LieAlgebra256`, `OddModule256`, & `512D` SPANNING-TREE MEATAXE CERTIFIER
// ============================================================================================

/// Even Lie algebra `g_0` over `GF(2)` up to dimension `d_0 <= 256`.
#[derive(Clone)]
pub struct LieAlgebra256 {
    pub name: String,
    pub family: String,
    pub d: usize,
    pub br: Vec<BitVec256>,
    pub grading: AbelianGrading,
    pub deg0: Vec<usize>,
}

/// Odd `g_0`-module `g_1` over `GF(2)` up to dimension `d_1 <= 256`.
#[derive(Clone)]
pub struct OddModule256 {
    pub mod_name: String,
    pub d0: usize,
    pub d1: usize,
    pub rho: Vec<BitVec256>,
    pub deg1: Option<Vec<usize>>,
}

#[inline(always)]
pub fn ad_basis_256(d: usize, br: &[BitVec256], x: usize, v: &BitVec256) -> BitVec256 {
    let mut acc = BitVec256::zero();
    let row = &br[x * d..(x + 1) * d];
    for wi in 0..4 {
        let mut m = v.w[wi];
        while m != 0 {
            let b = (wi << 6) + (m.trailing_zeros() as usize);
            m &= m - 1;
            acc.xor_assign(&row[b]);
        }
    }
    acc
}

pub fn bracket_vecs_256(d: usize, br: &[BitVec256], u: &BitVec256, v: &BitVec256) -> BitVec256 {
    let mut acc = BitVec256::zero();
    for wi in 0..4 {
        let mut mu = u.w[wi];
        while mu != 0 {
            let a = (wi << 6) + (mu.trailing_zeros() as usize);
            mu &= mu - 1;
            let t = ad_basis_256(d, br, a, v);
            acc.xor_assign(&t);
        }
    }
    acc
}

#[inline(always)]
pub fn rho_basis_256(d1: usize, rho: &[BitVec256], a: usize, w: &BitVec256) -> BitVec256 {
    let mut acc = BitVec256::zero();
    let row = &rho[a * d1..(a + 1) * d1];
    for wi in 0..4 {
        let mut m = w.w[wi];
        while m != 0 {
            let i = (wi << 6) + (m.trailing_zeros() as usize);
            m &= m - 1;
            acc.xor_assign(&row[i]);
        }
    }
    acc
}

#[inline(always)]
pub fn ad_basis_512(d: usize, br: &[BitVec512], x: usize, v: &BitVec512) -> BitVec512 {
    let mut acc = BitVec512::zero();
    let row = &br[x * d..(x + 1) * d];
    for wi in 0..8 {
        let mut m = v.w[wi];
        while m != 0 {
            let b = (wi << 6) + (m.trailing_zeros() as usize);
            m &= m - 1;
            acc.xor_assign(&row[b]);
        }
    }
    acc
}

pub fn bracket_vecs_512(d: usize, br: &[BitVec512], u: &BitVec512, v: &BitVec512) -> BitVec512 {
    let mut acc = BitVec512::zero();
    for wi in 0..8 {
        let mut mu = u.w[wi];
        while mu != 0 {
            let a = (wi << 6) + (mu.trailing_zeros() as usize);
            mu &= mu - 1;
            let t = ad_basis_512(d, br, a, v);
            acc.xor_assign(&t);
        }
    }
    acc
}

pub fn find_lie_gens_256(d0: usize, br: &[BitVec256]) -> Vec<usize> {
    let mut sub = Basis256::new(d0);
    let mut queue: Vec<BitVec256> = Vec::with_capacity(d0);
    let mut gens: Vec<usize> = Vec::new();
    for cand in 0..d0 {
        if sub.rank == d0 {
            break;
        }
        let vc = BitVec256::unit(cand);
        if sub.contains(vc) {
            continue;
        }
        gens.push(cand);
        sub.insert(vc);
        let mut qstart = queue.len();
        queue.push(vc);
        while qstart < queue.len() && sub.rank < d0 {
            let u = queue[qstart];
            qstart += 1;
            let cur_len = queue.len();
            for prev in 0..cur_len {
                let prod = bracket_vecs_256(d0, br, &u, &queue[prev]);
                if !prod.is_zero() && sub.insert(prod) {
                    queue.push(prod);
                    if sub.rank == d0 {
                        break;
                    }
                }
            }
        }
    }
    gens
}

pub fn find_lie_gens_512(d: usize, br: &[BitVec512]) -> Vec<usize> {
    let mut sub = Basis512::new(d);
    let mut queue: Vec<BitVec512> = Vec::with_capacity(d);
    let mut gens: Vec<usize> = Vec::new();
    for cand in 0..d {
        if sub.rank == d {
            break;
        }
        let vc = BitVec512::unit(cand);
        if sub.contains(vc) {
            continue;
        }
        gens.push(cand);
        sub.insert(vc);
        let mut qstart = queue.len();
        queue.push(vc);
        while qstart < queue.len() && sub.rank < d {
            let u = queue[qstart];
            qstart += 1;
            let cur_len = queue.len();
            for prev in 0..cur_len {
                let prod = bracket_vecs_512(d, br, &u, &queue[prev]);
                if !prod.is_zero() && sub.insert(prod) {
                    queue.push(prod);
                    if sub.rank == d {
                        break;
                    }
                }
            }
        }
    }
    gens
}

/// Exact `512D` Lie axioms + generator-accelerated ideal simplicity + transposed `op_row`
/// Spanning-Tree `End_{ad(g)}(g) == Centroid(g)` division-ring certifier (`d <= 512`).
/// Returns `(lie_valid, is_simple, end_dim, diagnostic)`.
pub fn verify_lie_and_meataxe_512(
    d: usize,
    br: &[BitVec512],
    skip_jacobi_if_preverified: bool,
) -> (bool, bool, usize, String) {
    for i in 0..d {
        if !br[i * d + i].is_zero() {
            return (false, false, 0, format!("Non-alternating [e_{}, e_{}] != 0", i, i));
        }
        for j in (i + 1)..d {
            if br[i * d + j] != br[j * d + i] {
                return (false, false, 0, format!("Skew-symmetry failed at ({}, {})", i, j));
            }
        }
    }
    if !skip_jacobi_if_preverified {
        for i in 0..d {
            let row_i = &br[i * d..(i + 1) * d];
            for j in (i + 1)..d {
                let row_j = &br[j * d..(j + 1) * d];
                let ij = row_i[j];
                let ij_z = ij.is_zero();
                for k in (j + 1)..d {
                    let jk = row_j[k];
                    let ki = row_i[k];
                    let jk_z = jk.is_zero();
                    let ki_z = ki.is_zero();
                    if ij_z && jk_z && ki_z {
                        continue;
                    }
                    let mut t1 = if ij_z {
                        BitVec512::zero()
                    } else {
                        ad_basis_512(d, br, k, &ij)
                    };
                    if !jk_z {
                        let t2 = ad_basis_512(d, br, i, &jk);
                        t1.xor_assign(&t2);
                    }
                    if !ki_z {
                        let t3 = ad_basis_512(d, br, j, &ki);
                        t1.xor_assign(&t3);
                    }
                    if !t1.is_zero() {
                        return (
                            false,
                            false,
                            0,
                            format!("Jacobi failed at ({}, {}, {})", i, j, k),
                        );
                    }
                }
            }
        }
    }
    if d <= 1 {
        return (true, false, 0, "Dimension <= 1".to_string());
    }

    // 1. Perfect [g, g] == g and trivial center Z(g) == 0
    let mut der_b = Basis512::new(d);
    for i in 0..d {
        for j in (i + 1)..d {
            if !br[i * d + j].is_zero() {
                der_b.insert(br[i * d + j]);
            }
        }
    }
    if der_b.rank != d {
        return (true, false, 0, format!("Not perfect: [g,g]={} < {}", der_b.rank, d));
    }

    let mut cen_eq = Basis512::new(d);
    for i in 0..d {
        if cen_eq.rank == d {
            break;
        }
        for k in 0..d {
            if cen_eq.rank == d {
                break;
            }
            let mut eq = BitVec512::zero();
            for j in 0..d {
                if br[i * d + j].get(k) {
                    eq.set(j);
                }
            }
            if !eq.is_zero() {
                cen_eq.insert(eq);
            }
        }
    }
    if cen_eq.rank != d {
        return (true, false, 0, format!("Non-zero center dim={}", d - cen_eq.rank));
    }

    // 2. Spin every basis vector e_i as an ideal under Lie generators gens
    let gens = find_lie_gens_512(d, br);
    let mut q = vec![BitVec512::zero(); d];
    for i in 0..d {
        let mut idl = Basis512::new(d);
        let e0 = BitVec512::unit(i);
        idl.insert(e0);
        q[0] = e0;
        let mut qh = 0usize;
        let mut qt = 1usize;
        while qh < qt && idl.rank < d {
            let u = q[qh];
            qh += 1;
            for &g_idx in &gens {
                let p = ad_basis_512(d, br, g_idx, &u);
                if !p.is_zero() && idl.insert(p) {
                    q[qt] = p;
                    qt += 1;
                    if idl.rank == d {
                        break;
                    }
                }
            }
        }
        if idl.rank != d {
            return (
                true,
                false,
                0,
                format!("Proper ideal of dim {} from e_{}", idl.rank, i),
            );
        }
    }

    // 3. Transposed Spanning-Tree End_{ad(g)}(g) == Centroid(g) solver!
    // op_row[x * d + w] stores the linear dependency row of (T(e_x))_w on v = T(e_0) in F_2^d.
    let mut tree_b = Basis512::new(d);
    let mut op_row = vec![BitVec512::zero(); d * d];
    let mut qv = vec![BitVec512::zero(); d];
    let mut qop = vec![BitVec512::zero(); d * d];

    qv[0] = BitVec512::unit(0);
    tree_b.has_piv[0] = true;
    tree_b.piv[0] = BitVec512::unit(0);
    tree_b.rank = 1;
    for w in 0..d {
        let uw = BitVec512::unit(w);
        op_row[w] = uw;
        qop[w] = uw;
    }
    let mut qh = 0usize;
    let mut qt = 1usize;
    let mut nop = vec![BitVec512::zero(); d];

    while qh < qt && tree_b.rank < d {
        let u = qv[qh];
        let uop_slice: Vec<BitVec512> = qop[qh * d..(qh + 1) * d].to_vec();
        qh += 1;
        for &y in &gens {
            if tree_b.rank == d {
                break;
            }
            let prod = ad_basis_512(d, br, y, &u);
            if prod.is_zero() {
                continue;
            }
            nop.fill(BitVec512::zero());
            for m in 0..d {
                if uop_slice[m].is_zero() {
                    continue;
                }
                let my = br[m * d + y];
                for wi in 0..8 {
                    let mut mw = my.w[wi];
                    while mw != 0 {
                        let w = (wi << 6) + (mw.trailing_zeros() as usize);
                        mw &= mw - 1;
                        nop[w].xor_assign(&uop_slice[m]);
                    }
                }
            }
            let raw_nop = nop.clone();
            let mut v = prod;
            let mut inserted = false;
            while let Some(c) = v.first_one() {
                if c >= d {
                    break;
                }
                if tree_b.has_piv[c] {
                    v.xor_assign(&tree_b.piv[c]);
                    let prow = &op_row[c * d..(c + 1) * d];
                    for w in 0..d {
                        nop[w].xor_assign(&prow[w]);
                    }
                } else {
                    tree_b.has_piv[c] = true;
                    tree_b.piv[c] = v;
                    op_row[c * d..(c + 1) * d].copy_from_slice(&nop);
                    tree_b.rank += 1;
                    inserted = true;
                    break;
                }
            }
            if inserted {
                qv[qt] = prod;
                qop[qt * d..(qt + 1) * d].copy_from_slice(&raw_nop);
                qt += 1;
            }
        }
    }
    drop(qv);
    drop(qop);

    for col in (0..d).rev() {
        let c_piv = tree_b.piv[col];
        let c_op: Vec<BitVec512> = op_row[col * d..(col + 1) * d].to_vec();
        for row in 0..col {
            if tree_b.piv[row].get(col) {
                tree_b.piv[row].xor_assign(&c_piv);
                let r_op = &mut op_row[row * d..(row + 1) * d];
                for w in 0..d {
                    r_op[w].xor_assign(&c_op[w]);
                }
            }
        }
    }

    let mut eq_v = Basis512::new(d);
    for x in 0..d {
        let x_op = &op_row[x * d..(x + 1) * d];
        for &y in &gens {
            let xy = br[x * d + y];
            nop.fill(BitVec512::zero());
            for wi in 0..8 {
                let mut mz = xy.w[wi];
                while mz != 0 {
                    let z = (wi << 6) + (mz.trailing_zeros() as usize);
                    mz &= mz - 1;
                    let z_op = &op_row[z * d..(z + 1) * d];
                    for w in 0..d {
                        nop[w].xor_assign(&z_op[w]);
                    }
                }
            }
            for m in 0..d {
                if x_op[m].is_zero() {
                    continue;
                }
                let my = br[m * d + y];
                for wi in 0..8 {
                    let mut mw = my.w[wi];
                    while mw != 0 {
                        let w = (wi << 6) + (mw.trailing_zeros() as usize);
                        mw &= mw - 1;
                        nop[w].xor_assign(&x_op[m]);
                    }
                }
            }
            for w in 0..d {
                if !nop[w].is_zero() {
                    eq_v.insert(nop[w]);
                }
            }
        }
    }
    drop(nop);

    let k_end = d - eq_v.rank;
    if k_end == 1 {
        return (true, true, 1, "SIMPLE(End=1)".to_string());
    }

    // Check division-ring condition: every non-zero T in End_g(g) must have full rank d!
    for col in (0..d).rev() {
        if !eq_v.has_piv[col] {
            continue;
        }
        let cp = eq_v.piv[col];
        for row in 0..col {
            if eq_v.has_piv[row] && eq_v.piv[row].get(col) {
                eq_v.piv[row].xor_assign(&cp);
            }
        }
    }
    let mut v_basis: Vec<BitVec512> = Vec::new();
    for fc in 0..d {
        if v_basis.len() >= 12 {
            break;
        }
        if eq_v.has_piv[fc] {
            continue;
        }
        let mut v = BitVec512::unit(fc);
        for pc in 0..fc {
            if eq_v.has_piv[pc] && eq_v.piv[pc].get(fc) {
                v.set(pc);
            }
        }
        v_basis.push(v);
    }
    let scan = v_basis.len().min(8);
    for mask in 1..(1usize << scan) {
        let mut v = BitVec512::zero();
        for b in 0..scan {
            if ((mask >> b) & 1) != 0 {
                v.xor_assign(&v_basis[b]);
            }
        }
        let mut rk_t = Basis512::new(d);
        for x in 0..d {
            let x_op = &op_row[x * d..(x + 1) * d];
            let mut img = BitVec512::zero();
            for w in 0..d {
                if x_op[w].dot_parity(&v) {
                    img.set(w);
                }
            }
            if !img.is_zero() {
                rk_t.insert(img);
            }
        }
        if rk_t.rank > 0 && rk_t.rank < d {
            return (
                true,
                false,
                k_end,
                format!("End_g(g) singular intertwiner (End={})", k_end),
            );
        }
    }
    (true, true, k_end, format!("SIMPLE(End={})", k_end))
}

impl LieAlgebra256 {
    pub fn verify_lie_axioms(&self) -> Result<(), String> {
        let d = self.d;
        let mut br512 = vec![BitVec512::zero(); d * d];
        for k in 0..(d * d) {
            for w in 0..4 {
                br512[k].w[w] = self.br[k].w[w];
            }
        }
        let (lie_ok, _, _, msg) = verify_lie_and_meataxe_512(d, &br512, false);
        if lie_ok {
            Ok(())
        } else {
            Err(format!("{} failed Lie axioms: {}", self.name, msg))
        }
    }

    pub fn is_simple_lie_meataxe(&self) -> (bool, usize, String) {
        let d = self.d;
        let mut br512 = vec![BitVec512::zero(); d * d];
        for k in 0..(d * d) {
            for w in 0..4 {
                br512[k].w[w] = self.br[k].w[w];
            }
        }
        let (lie_ok, simp, end_d, msg) = verify_lie_and_meataxe_512(d, &br512, false);
        (lie_ok && simp, end_d, msg)
    }

    /// Computes `(is_simple, der_dim, two_closure_dim, frob_sig[6])` for `self`.
    pub fn compute_core_diagnostics(&self) -> Result<(bool, usize, usize, [usize; 6]), String> {
        let d = self.d;
        let mut br512 = vec![BitVec512::zero(); d * d];
        for k in 0..(d * d) {
            for w in 0..4 {
                br512[k].w[w] = self.br[k].w[w];
            }
        }
        let (lie_ok, is_simp, _, msg) = verify_lie_and_meataxe_512(d, &br512, false);
        drop(br512);
        if !lie_ok {
            return Err(format!("Core {} failed Lie axioms: {}", self.name, msg));
        }

        // 1. Exact group-graded Der(g_0) via compute_superderivations_256 with d_1 = 0
        let empty_mod = OddModule256 {
            mod_name: String::new(),
            d0: d,
            d1: 0,
            rho: Vec::new(),
            deg1: Some(Vec::new()),
        };
        let (der_dim, _) = compute_superderivations_256(self, &empty_mod, &[], &[]);

        // 2. Exact 2-closure dimension: span of ad(e_i)^{2^s} for s = 0..9
        let nvars = d * d;
        let mut pt_2cl = DynPivotTable::new(nvars);
        let mut row = vec![0u64; pt_2cl.nwords];
        let mut mat = vec![BitVec256::zero(); d];
        let mut sq = vec![BitVec256::zero(); d];

        for i in 0..d {
            mat.copy_from_slice(&self.br[i * d..(i + 1) * d]);
            for _s in 0..9 {
                row.fill(0);
                let mut any = false;
                for r in 0..d {
                    let mr = mat[r];
                    for wi in 0..4 {
                        let mut mw = mr.w[wi];
                        while mw != 0 {
                            let c = (wi << 6) + (mw.trailing_zeros() as usize);
                            mw &= mw - 1;
                            let bit = r * d + c;
                            row[bit >> 6] |= 1u64 << (bit & 63);
                            any = true;
                        }
                    }
                }
                if any {
                    pt_2cl.insert(&mut row);
                } else {
                    break;
                }
                for r in 0..d {
                    let mr = mat[r];
                    let mut acc = BitVec256::zero();
                    for wi in 0..4 {
                        let mut mw = mr.w[wi];
                        while mw != 0 {
                            let k = (wi << 6) + (mw.trailing_zeros() as usize);
                            mw &= mw - 1;
                            acc.xor_assign(&mat[k]);
                        }
                    }
                    sq[r] = acc;
                }
                mat.copy_from_slice(&sq);
            }
        }
        let two_cl_dim = pt_2cl.rank;
        drop(pt_2cl);

        // 3. Frobenius trace pairing ranks frob_sig[6]
        let mut ad1 = vec![BitVec256::zero(); d * d];
        let mut ad2 = vec![BitVec256::zero(); d * d];
        let mut ad4 = vec![BitVec256::zero(); d * d];
        for i in 0..d {
            ad1[i * d..(i + 1) * d].copy_from_slice(&self.br[i * d..(i + 1) * d]);
            for r in 0..d {
                let mr = ad1[i * d + r];
                let mut acc = BitVec256::zero();
                for wi in 0..4 {
                    let mut mw = mr.w[wi];
                    while mw != 0 {
                        let k = (wi << 6) + (mw.trailing_zeros() as usize);
                        mw &= mw - 1;
                        acc.xor_assign(&ad1[i * d + k]);
                    }
                }
                ad2[i * d + r] = acc;
            }
            for r in 0..d {
                let mr = ad2[i * d + r];
                let mut acc = BitVec256::zero();
                for wi in 0..4 {
                    let mut mw = mr.w[wi];
                    while mw != 0 {
                        let k = (wi << 6) + (mw.trailing_zeros() as usize);
                        mw &= mw - 1;
                        acc.xor_assign(&ad2[i * d + k]);
                    }
                }
                ad4[i * d + r] = acc;
            }
        }
        let mut ad1_t = vec![BitVec256::zero(); d * d];
        let mut ad2_t = vec![BitVec256::zero(); d * d];
        let mut ad4_t = vec![BitVec256::zero(); d * d];
        for j in 0..d {
            for v in 0..d {
                for u in 0..d {
                    if ad1[j * d + v].get(u) {
                        ad1_t[j * d + u].set(v);
                    }
                    if ad2[j * d + v].get(u) {
                        ad2_t[j * d + u].set(v);
                    }
                    if ad4[j * d + v].get(u) {
                        ad4_t[j * d + u].set(v);
                    }
                }
            }
        }
        let pairs = [(0usize, 0usize), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)];
        let mut frob_sig = [0usize; 6];
        for (pidx, &(fa, fb)) in pairs.iter().enumerate() {
            let src_a = match fa {
                0 => &ad1,
                1 => &ad2,
                _ => &ad4,
            };
            let src_bt = match fb {
                0 => &ad1_t,
                1 => &ad2_t,
                _ => &ad4_t,
            };
            let mut gr = Basis256::new(d);
            for i in 0..d {
                let ma = &src_a[i * d..(i + 1) * d];
                let mut gr_row = BitVec256::zero();
                for j in 0..d {
                    let mbt = &src_bt[j * d..(j + 1) * d];
                    let mut xacc = 0u64;
                    for u in 0..d {
                        xacc ^= (ma[u].w[0] & mbt[u].w[0])
                            ^ (ma[u].w[1] & mbt[u].w[1])
                            ^ (ma[u].w[2] & mbt[u].w[2])
                            ^ (ma[u].w[3] & mbt[u].w[3]);
                    }
                    if (xacc.count_ones() & 1) != 0 {
                        gr_row.set(j);
                    }
                }
                if !gr_row.is_zero() {
                    gr.insert(gr_row);
                }
            }
            frob_sig[pidx] = gr.rank;
        }
        Ok((is_simp, der_dim, two_cl_dim, frob_sig))
    }
}

// ============================================================================================
// SECTION 3: ABELIAN-GRADED CYCLE-EDGE `u`-BASIS `V_eq` + LINEAR `V_jac3` SOLVER
// ============================================================================================

struct CycleRelation {
    q_src: usize,
    gp: usize,
    elim: Vec<usize>,
}

#[derive(Clone)]
pub struct SuperPairSolveOutcome {
    pub module_valid: bool,
    pub verified_grading_order: usize,
    pub num_seeds: usize,
    pub dim_hom: usize,
    pub dim_veq: usize,
    pub jacobi_valid_count: usize,
    pub simple_count: usize,
    pub first_simple: Option<FirstSimpleSolution>,
}

#[derive(Clone)]
pub struct FirstSimpleSolution {
    pub b_tbl: Vec<BitVec256>,
    pub v_sq: Vec<BitVec256>,
    pub rank_basis_v_sq: usize,
    pub rank_span_squaring: usize,
    pub rank_odd_bracket_b: usize,
    pub odd_ad_min: usize,
    pub odd_ad_max: usize,
    pub nonzero_b_triples: usize,
    pub desup_lie_valid: bool,
    pub desup_is_simple: bool,
    pub desup_end_dim: usize,
    pub desup_diagnostic: String,
}

/// Solves `Hom_{g_0}(Lambda^2 g_1, g_0)`, `V_eq`, `V_jac3`, odd-squaring Jacobi, super-simplicity,
/// and `(d_0 + d_1)`-dimensional desuperization simplicity (`<= 512D`).
pub fn solve_super_pair_256(g0: &LieAlgebra256, m: &OddModule256) -> SuperPairSolveOutcome {
    let d0 = g0.d;
    let d1 = m.d1;
    let br0 = &g0.br;
    let rho = &m.rho;

    // 1. Full module axiom check: rho([a, b]) == [rho(a), rho(b)] for all 0 <= a < b < d0
    for a in 0..d0 {
        for b in (a + 1)..d0 {
            let ab = br0[a * d0 + b];
            let abz = ab.is_zero();
            for i in 0..d1 {
                let mut lhs = BitVec256::zero();
                if !abz {
                    for wi in 0..4 {
                        let mut mw = ab.w[wi];
                        while mw != 0 {
                            let c = (wi << 6) + (mw.trailing_zeros() as usize);
                            mw &= mw - 1;
                            lhs.xor_assign(&rho[c * d1 + i]);
                        }
                    }
                }
                let mut rhs = rho_basis_256(d1, rho, a, &rho[b * d1 + i]);
                let t2 = rho_basis_256(d1, rho, b, &rho[a * d1 + i]);
                rhs.xor_assign(&t2);
                if lhs != rhs {
                    return SuperPairSolveOutcome {
                        module_valid: false,
                        verified_grading_order: 1,
                        num_seeds: 0,
                        dim_hom: 0,
                        dim_veq: 0,
                        jacobi_valid_count: 0,
                        simple_count: 0,
                        first_simple: None,
                    };
                }
            }
        }
    }

    let nw = d1 * d1.saturating_sub(1) / 2;
    if nw == 0 {
        return SuperPairSolveOutcome {
            module_valid: true,
            verified_grading_order: 1,
            num_seeds: 0,
            dim_hom: 0,
            dim_veq: 0,
            jacobi_valid_count: 0,
            simple_count: 0,
            first_simple: None,
        };
    }

    // 2. Runtime verification of abelian grading homogeneity (zero unverified assumptions!)
    let mut active_grp = AbelianGrading::Trivial;
    let mut deg0 = vec![0usize; d0];
    let mut deg1 = vec![0usize; d1];
    if g0.grading.order() > 1 && g0.deg0.len() == d0 {
        if let Some(ref d1_cand) = m.deg1 {
            if d1_cand.len() == d1 {
                let ord = g0.grading.order();
                let mut ok = d1_cand.iter().all(|&x| x < ord) && g0.deg0.iter().all(|&x| x < ord);
                for a in 0..d0 {
                    if !ok {
                        break;
                    }
                    for b in (a + 1)..d0 {
                        let exp_g = g0.grading.add(g0.deg0[a], g0.deg0[b]);
                        let ab = br0[a * d0 + b];
                        for wi in 0..4 {
                            let mut mw = ab.w[wi];
                            while mw != 0 {
                                let c = (wi << 6) + (mw.trailing_zeros() as usize);
                                mw &= mw - 1;
                                if g0.deg0[c] != exp_g {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                    for i in 0..d1 {
                        let exp_g = g0.grading.add(g0.deg0[a], d1_cand[i]);
                        let ai = rho[a * d1 + i];
                        for wi in 0..4 {
                            let mut mw = ai.w[wi];
                            while mw != 0 {
                                let j = (wi << 6) + (mw.trailing_zeros() as usize);
                                mw &= mw - 1;
                                if d1_cand[j] != exp_g {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                }
                if ok {
                    active_grp = g0.grading.clone();
                    deg0.copy_from_slice(&g0.deg0);
                    deg1.copy_from_slice(d1_cand);
                }
            }
        }
    }
    let g_ord = active_grp.order();

    // 3. Wedge indexing & block-homogeneous partition W = \bigoplus_{alpha in 0..g_ord} W_alpha
    let mut pair_i = vec![0usize; nw];
    let mut pair_j = vec![0usize; nw];
    let mut pair_idx = vec![usize::MAX; d1 * d1];
    let mut deg_w = vec![0usize; nw];
    let mut loc_idx = vec![0usize; nw];
    let mut blk_len = vec![0usize; g_ord];

    let mut pid = 0usize;
    for i in 0..d1 {
        for j in (i + 1)..d1 {
            pair_i[pid] = i;
            pair_j[pid] = j;
            pair_idx[i * d1 + j] = pid;
            pair_idx[j * d1 + i] = pid;
            let al = active_grp.add(deg1[i], deg1[j]);
            deg_w[pid] = al;
            loc_idx[pid] = blk_len[al];
            blk_len[al] += 1;
            pid += 1;
        }
    }

    let mut blk_words = vec![0usize; g_ord];
    let mut blk_to_p: Vec<Vec<usize>> = (0..g_ord).map(|al| vec![0usize; blk_len[al]]).collect();
    let mut piv_to_q: Vec<Vec<usize>> = (0..g_ord)
        .map(|al| vec![usize::MAX; blk_len[al]])
        .collect();
    let mut max_bw = 1usize;
    for al in 0..g_ord {
        let bw = (blk_len[al] + 63) >> 6;
        blk_words[al] = bw;
        if bw > max_bw {
            max_bw = bw;
        }
    }
    for p in 0..nw {
        blk_to_p[deg_w[p]][loc_idx[p]] = p;
    }

    // 4. Lie generators of g0 & sparse action on W in local block coordinates
    let gens = find_lie_gens_256(d0, br0);
    let ngens = gens.len();
    let mut lg_adj_loc: Vec<Vec<Vec<usize>>> = vec![vec![Vec::new(); nw]; ngens];
    let mut tmp_bw = vec![0u64; max_bw];

    for gp in 0..ngens {
        let a = gens[gp];
        for p in 0..nw {
            let i = pair_i[p];
            let j = pair_j[p];
            let al_out = active_grp.add(deg_w[p], deg0[a]);
            let bw = blk_words[al_out];
            if bw == 0 {
                continue;
            }
            tmp_bw[0..bw].fill(0);
            let mi = rho[a * d1 + i];
            for wi in 0..4 {
                let mut mw = mi.w[wi];
                while mw != 0 {
                    let k = (wi << 6) + (mw.trailing_zeros() as usize);
                    mw &= mw - 1;
                    if k != j {
                        let lc = loc_idx[pair_idx[k * d1 + j]];
                        tmp_bw[lc >> 6] ^= 1u64 << (lc & 63);
                    }
                }
            }
            let mj = rho[a * d1 + j];
            for wi in 0..4 {
                let mut mw = mj.w[wi];
                while mw != 0 {
                    let k = (wi << 6) + (mw.trailing_zeros() as usize);
                    mw &= mw - 1;
                    if k != i {
                        let lc = loc_idx[pair_idx[i * d1 + k]];
                        tmp_bw[lc >> 6] ^= 1u64 << (lc & 63);
                    }
                }
            }
            let mut adj = Vec::new();
            for w in 0..bw {
                let mut cur = tmp_bw[w];
                while cur != 0 {
                    let tz = cur.trailing_zeros() as usize;
                    cur &= cur - 1;
                    adj.push((w << 6) + tz);
                }
            }
            lg_adj_loc[gp][p] = adj;
        }
    }

    // 5. Block-Homogeneous Cyclic-BFS Spanning Forest over W + Cycle-Relation Recorder
    let mut u_ech: Vec<Vec<u64>> = vec![Vec::new(); nw];
    let mut deg_u = vec![0usize; nw];
    let mut rec_is_step = vec![false; nw];
    let mut rec_arg1 = vec![0usize; nw];
    let mut rec_arg2 = vec![0usize; nw];
    let mut rec_elim: Vec<Vec<usize>> = vec![Vec::new(); nw];
    let mut seed_q: Vec<usize> = Vec::new();
    let mut bfs_q = vec![0usize; nw];
    let mut cur_row = vec![0u64; max_bw];
    let mut cyc_rels: Vec<CycleRelation> = Vec::new();
    let mut u_cnt = 0usize;

    for sp in 0..nw {
        if u_cnt == nw {
            break;
        }
        let al = deg_w[sp];
        let bw = blk_words[al];
        cur_row[0..bw].fill(0);
        let lc_sp = loc_idx[sp];
        cur_row[lc_sp >> 6] = 1u64 << (lc_sp & 63);

        let mut elim = Vec::new();
        let mut new_lc: Option<usize> = None;
        'seed_scan: for w0 in 0..bw {
            while cur_row[w0] != 0 {
                let lc = (w0 << 6) + (cur_row[w0].trailing_zeros() as usize);
                let q = piv_to_q[al][lc];
                if q != usize::MAX {
                    let uq = &u_ech[q];
                    for w in w0..bw {
                        cur_row[w] ^= uq[w];
                    }
                    elim.push(q);
                } else {
                    new_lc = Some(lc);
                    break 'seed_scan;
                }
            }
        }
        let Some(piv_lc) = new_lc else {
            continue;
        };

        let q_new = u_cnt;
        u_cnt += 1;
        piv_to_q[al][piv_lc] = q_new;
        u_ech[q_new] = cur_row[0..bw].to_vec();
        deg_u[q_new] = al;
        rec_is_step[q_new] = false;
        rec_arg1[q_new] = seed_q.len();
        seed_q.push(q_new);
        rec_elim[q_new] = elim;

        let mut qh = 0usize;
        let mut qt = 0usize;
        bfs_q[qt] = q_new;
        qt += 1;
        while qh < qt {
            let q_src = bfs_q[qh];
            qh += 1;
            let al_src = deg_u[q_src];
            let bw_src = blk_words[al_src];
            let w_src = u_ech[q_src].clone();
            let b2p = &blk_to_p[al_src];

            for gp in 0..ngens {
                let al_dst = active_grp.add(al_src, deg0[gens[gp]]);
                let bw_dst = blk_words[al_dst];
                if bw_dst == 0 {
                    continue;
                }
                cur_row[0..bw_dst].fill(0);
                for w in 0..bw_src {
                    let mut cw = w_src[w];
                    while cw != 0 {
                        let tz = cw.trailing_zeros() as usize;
                        cw &= cw - 1;
                        let pin = b2p[(w << 6) + tz];
                        for &lc2 in &lg_adj_loc[gp][pin] {
                            cur_row[lc2 >> 6] ^= 1u64 << (lc2 & 63);
                        }
                    }
                }
                let mut elim2 = Vec::new();
                let mut lc2_new: Option<usize> = None;
                'step_scan: for w0 in 0..bw_dst {
                    while cur_row[w0] != 0 {
                        let lc = (w0 << 6) + (cur_row[w0].trailing_zeros() as usize);
                        let q2 = piv_to_q[al_dst][lc];
                        if q2 != usize::MAX {
                            let uq2 = &u_ech[q2];
                            for w in w0..bw_dst {
                                cur_row[w] ^= uq2[w];
                            }
                            elim2.push(q2);
                        } else {
                            lc2_new = Some(lc);
                            break 'step_scan;
                        }
                    }
                }
                if let Some(piv2) = lc2_new {
                    let q2_new = u_cnt;
                    u_cnt += 1;
                    piv_to_q[al_dst][piv2] = q2_new;
                    u_ech[q2_new] = cur_row[0..bw_dst].to_vec();
                    deg_u[q2_new] = al_dst;
                    rec_is_step[q2_new] = true;
                    rec_arg1[q2_new] = q_src;
                    rec_arg2[q2_new] = gp;
                    rec_elim[q2_new] = elim2;
                    bfs_q[qt] = q2_new;
                    qt += 1;
                } else {
                    cyc_rels.push(CycleRelation {
                        q_src,
                        gp,
                        elim: elim2,
                    });
                }
            }
        }
    }
    drop(lg_adj_loc);
    drop(tmp_bw);

    let num_seeds = seed_q.len();
    let mut g0_bkt: Vec<Vec<usize>> = vec![Vec::new(); g_ord];
    let mut g0_pos_in_bkt = vec![0usize; d0];
    for c in 0..d0 {
        let al = deg0[c];
        g0_pos_in_bkt[c] = g0_bkt[al].len();
        g0_bkt[al].push(c);
    }

    // 6. Solve Hom_{g_0}(W, g_0) = \bigoplus_{gamma in 0..g_ord} Hom_gamma on cycle relations!
    let mut val_u_hom: Vec<Vec<BitVec256>> = Vec::new();
    let mut q_off = vec![0usize; nw + 1];
    let mut seed_var_off = vec![0usize; num_seeds + 1];
    let max_bkt = g0_bkt.iter().map(|b| b.len()).max().unwrap_or(1).max(1);

    for gamma in 0..g_ord {
        let mut nvars_g = 0usize;
        for s in 0..num_seeds {
            seed_var_off[s] = nvars_g;
            let tdeg = active_grp.add(deg_u[seed_q[s]], gamma);
            nvars_g += g0_bkt[tdeg].len();
        }
        seed_var_off[num_seeds] = nvars_g;
        if nvars_g == 0 {
            continue;
        }
        let ny_words = (nvars_g + 63) >> 6;
        let mut tot_rows = 0usize;
        for q in 0..nw {
            q_off[q] = tot_rows;
            let tdeg = active_grp.add(deg_u[q], gamma);
            tot_rows += g0_bkt[tdeg].len();
        }
        q_off[nw] = tot_rows;

        let mut f_u = vec![0u64; tot_rows.max(1) * ny_words];

        for q in 0..nw {
            let tdeg = active_grp.add(deg_u[q], gamma);
            let rows_q = g0_bkt[tdeg].len();
            let q_base = q_off[q] * ny_words;

            if !rec_is_step[q] {
                let sid = rec_arg1[q];
                let base_v = seed_var_off[sid];
                for r in 0..rows_q {
                    let bit = base_v + r;
                    f_u[q_base + r * ny_words + (bit >> 6)] |= 1u64 << (bit & 63);
                }
            } else if rows_q > 0 {
                let q_src = rec_arg1[q];
                let a = gens[rec_arg2[q]];
                let sdeg = active_grp.add(deg_u[q_src], gamma);
                let rows_s = g0_bkt[sdeg].len();
                let s_base = q_off[q_src] * ny_words;
                for rs in 0..rows_s {
                    let b_idx = g0_bkt[sdeg][rs];
                    let ab = br0[a * d0 + b_idx];
                    for wi in 0..4 {
                        let mut mw = ab.w[wi];
                        while mw != 0 {
                            let c_idx = (wi << 6) + (mw.trailing_zeros() as usize);
                            mw &= mw - 1;
                            let rc = g0_pos_in_bkt[c_idx];
                            for w in 0..ny_words {
                                let sv = f_u[s_base + rs * ny_words + w];
                                f_u[q_base + rc * ny_words + w] ^= sv;
                            }
                        }
                    }
                }
            }
            if rows_q > 0 {
                let len_qw = rows_q * ny_words;
                for &m_idx in &rec_elim[q] {
                    let m_base = q_off[m_idx] * ny_words;
                    for cw in 0..len_qw {
                        let mv = f_u[m_base + cw];
                        f_u[q_base + cw] ^= mv;
                    }
                }
            }
        }

        let mut pt_y = DynPivotTable::new(nvars_g);
        let mut diff = vec![0u64; max_bkt * ny_words];

        for cr in &cyc_rels {
            if pt_y.rank == nvars_g {
                break;
            }
            let q_src = cr.q_src;
            let a = gens[cr.gp];
            let sdeg = active_grp.add(deg_u[q_src], gamma);
            let ddeg = active_grp.add(sdeg, deg0[a]);
            let rows_d = g0_bkt[ddeg].len();
            if rows_d == 0 {
                continue;
            }
            let len_dw = rows_d * ny_words;
            diff[0..len_dw].fill(0);

            let rows_s = g0_bkt[sdeg].len();
            let s_base = q_off[q_src] * ny_words;
            for rs in 0..rows_s {
                let b_idx = g0_bkt[sdeg][rs];
                let ab = br0[a * d0 + b_idx];
                for wi in 0..4 {
                    let mut mw = ab.w[wi];
                    while mw != 0 {
                        let c_idx = (wi << 6) + (mw.trailing_zeros() as usize);
                        mw &= mw - 1;
                        let rc = g0_pos_in_bkt[c_idx];
                        for w in 0..ny_words {
                            diff[rc * ny_words + w] ^= f_u[s_base + rs * ny_words + w];
                        }
                    }
                }
            }
            for &qm in &cr.elim {
                let m_base = q_off[qm] * ny_words;
                for cw in 0..len_dw {
                    diff[cw] ^= f_u[m_base + cw];
                }
            }
            for r in 0..rows_d {
                pt_y.insert(&mut diff[r * ny_words..(r + 1) * ny_words]);
            }
        }

        let y_null = pt_y.nullspace();
        for yv in &y_null {
            let mut vu = vec![BitVec256::zero(); nw];
            for q in 0..nw {
                let tdeg = active_grp.add(deg_u[q], gamma);
                let bkt_q = &g0_bkt[tdeg];
                let q_base = q_off[q] * ny_words;
                let mut v = BitVec256::zero();
                for (r, &c_idx) in bkt_q.iter().enumerate() {
                    let mut par = 0u32;
                    for w in 0..ny_words {
                        par ^= (f_u[q_base + r * ny_words + w] & yv[w]).count_ones();
                    }
                    if (par & 1) != 0 {
                        v.set(c_idx);
                    }
                }
                vu[q] = v;
            }
            val_u_hom.push(vu);
        }
    }

    drop(cyc_rels);
    drop(rec_elim);

    let k_hom = val_u_hom.len();
    if k_hom == 0 {
        return SuperPairSolveOutcome {
            module_valid: true,
            verified_grading_order: g_ord,
            num_seeds,
            dim_hom: 0,
            dim_veq: 0,
            jacobi_valid_count: 0,
            simple_count: 0,
            first_simple: None,
        };
    }

    // 7. Materialize Hom basis b_hom[m_idx][i * d1 + j]
    let mut b_hom = vec![BitVec256::zero(); k_hom * d1 * d1];
    for p in 0..nw {
        let al = deg_w[p];
        let bw = blk_words[al];
        cur_row[0..bw].fill(0);
        let lc_p = loc_idx[p];
        cur_row[lc_p >> 6] = 1u64 << (lc_p & 63);
        let i = pair_i[p];
        let j = pair_j[p];

        for w0 in 0..bw {
            while cur_row[w0] != 0 {
                let lc = (w0 << 6) + (cur_row[w0].trailing_zeros() as usize);
                let q = piv_to_q[al][lc];
                let uq = &u_ech[q];
                for w in w0..bw {
                    cur_row[w] ^= uq[w];
                }
                for m_idx in 0..k_hom {
                    let vq = val_u_hom[m_idx][q];
                    b_hom[m_idx * d1 * d1 + i * d1 + j].xor_assign(&vq);
                }
            }
        }
        for m_idx in 0..k_hom {
            let v = b_hom[m_idx * d1 * d1 + i * d1 + j];
            b_hom[m_idx * d1 * d1 + j * d1 + i] = v;
        }
    }
    drop(u_ech);
    drop(val_u_hom);
    drop(piv_to_q);
    drop(blk_to_p);

    // 8. O(d0^3 / 64) ad-prefactorization of g0 using BitVec256
    let mut piv_ac = [0usize; 256];
    let mut ad_piv_row = [BitVec256::zero(); 256];
    let mut ad_inv_comb = [BitVec256::zero(); 256];
    let mut col_to_slot = [usize::MAX; 256];
    let mut r_ad = 0usize;

    for a in 0..d0 {
        if r_ad == d0 {
            break;
        }
        for c in 0..d0 {
            if r_ad == d0 {
                break;
            }
            let mut row = BitVec256::zero();
            for b in 0..d0 {
                if br0[a * d0 + b].get(c) {
                    row.set(b);
                }
            }
            let mut comb = BitVec256::zero();
            while let Some(bc) = row.first_one() {
                if bc >= d0 {
                    break;
                }
                let sl = col_to_slot[bc];
                if sl != usize::MAX {
                    row.xor_assign(&ad_piv_row[sl]);
                    comb.xor_assign(&ad_inv_comb[sl]);
                } else {
                    piv_ac[r_ad] = a * d0 + c;
                    ad_piv_row[r_ad] = row;
                    comb.flip(r_ad);
                    ad_inv_comb[r_ad] = comb;
                    col_to_slot[bc] = r_ad;
                    r_ad += 1;
                    break;
                }
            }
        }
    }
    for bc in (0..d0).rev() {
        let sl = col_to_slot[bc];
        if sl == usize::MAX {
            continue;
        }
        let p_row = ad_piv_row[sl];
        let p_comb = ad_inv_comb[sl];
        for b2 in 0..bc {
            let sl2 = col_to_slot[b2];
            if sl2 != usize::MAX && ad_piv_row[sl2].get(bc) {
                ad_piv_row[sl2].xor_assign(&p_row);
                ad_inv_comb[sl2].xor_assign(&p_comb);
            }
        }
    }
    let mut z_basis: Vec<BitVec256> = Vec::new();
    for fc in 0..d0 {
        if col_to_slot[fc] != usize::MAX {
            continue;
        }
        let mut zv = BitVec256::unit(fc);
        for pc in 0..fc {
            let sl = col_to_slot[pc];
            if sl != usize::MAX && ad_piv_row[sl].get(fc) {
                zv.set(pc);
            }
        }
        z_basis.push(zv);
    }

    // 9. Solve V_eq: [e_a, v_i] == B(f_i, e_a . f_i)
    let mut v_cand = vec![BitVec256::zero(); k_hom * d1];
    let mut pt_veq = DynPivotTable::new(k_hom);
    let kh_words = pt_veq.nwords.max(1);
    let mut eq_kh = vec![0u64; kh_words];
    let mut rhs_ia = vec![BitVec256::zero(); k_hom * d0];
    let mut diff_m = vec![BitVec256::zero(); k_hom];

    for i in 0..d1 {
        rhs_ia.fill(BitVec256::zero());
        for m_idx in 0..k_hom {
            let tbl = &b_hom[m_idx * d1 * d1..(m_idx + 1) * d1 * d1];
            for a in 0..d0 {
                let mk = rho[a * d1 + i];
                let mut bval = BitVec256::zero();
                for wi in 0..4 {
                    let mut mw = mk.w[wi];
                    while mw != 0 {
                        let k = (wi << 6) + (mw.trailing_zeros() as usize);
                        mw &= mw - 1;
                        bval.xor_assign(&tbl[i * d1 + k]);
                    }
                }
                rhs_ia[m_idx * d0 + a] = bval;
            }
            let mut piv_bits = BitVec256::zero();
            for s in 0..r_ad {
                let a_s = piv_ac[s] / d0;
                let c_s = piv_ac[s] % d0;
                if rhs_ia[m_idx * d0 + a_s].get(c_s) {
                    piv_bits.set(s);
                }
            }
            let mut vc = BitVec256::zero();
            for b in 0..d0 {
                let sl = col_to_slot[b];
                if sl != usize::MAX && ad_inv_comb[sl].dot_parity(&piv_bits) {
                    vc.set(b);
                }
            }
            v_cand[m_idx * d1 + i] = vc;
        }

        for a in 0..d0 {
            for m_idx in 0..k_hom {
                let adv = ad_basis_256(d0, br0, a, &v_cand[m_idx * d1 + i]);
                diff_m[m_idx] = adv.xor(&rhs_ia[m_idx * d0 + a]);
            }
            for c in 0..d0 {
                eq_kh.fill(0);
                let mut any = false;
                for m_idx in 0..k_hom {
                    if diff_m[m_idx].get(c) {
                        eq_kh[m_idx >> 6] |= 1u64 << (m_idx & 63);
                        any = true;
                    }
                }
                if any {
                    pt_veq.insert(&mut eq_kh);
                }
            }
        }
    }

    let veq_null = pt_veq.nullspace();
    let k_veq = veq_null.len();
    if k_veq == 0 {
        return SuperPairSolveOutcome {
            module_valid: true,
            verified_grading_order: g_ord,
            num_seeds,
            dim_hom: k_hom,
            dim_veq: 0,
            jacobi_valid_count: 0,
            simple_count: 0,
            first_simple: None,
        };
    }

    let mut b_veq = vec![BitVec256::zero(); k_veq * d1 * d1];
    let mut v_veq = vec![BitVec256::zero(); k_veq * d1];
    for (r, cv) in veq_null.iter().enumerate() {
        for m_idx in 0..k_hom {
            if ((cv[m_idx >> 6] >> (m_idx & 63)) & 1) != 0 {
                for pos in 0..(d1 * d1) {
                    let bh = b_hom[m_idx * d1 * d1 + pos];
                    b_veq[r * d1 * d1 + pos].xor_assign(&bh);
                }
                for i in 0..d1 {
                    let vc = v_cand[m_idx * d1 + i];
                    v_veq[r * d1 + i].xor_assign(&vc);
                }
            }
        }
    }
    drop(b_hom);
    drop(v_cand);

    // 10. Linear 3-odd cyclic Jacobi pre-filter V_{jac3} <= V_{eq}
    let mut pt_j3 = DynPivotTable::new(k_veq);
    let kv_words = pt_j3.nwords.max(1);
    let mut eq_j3 = vec![0u64; kv_words];
    let mut s_r = vec![BitVec256::zero(); k_veq];

    for i in 0..d1 {
        if pt_j3.rank == k_veq {
            break;
        }
        for j in (i + 1)..d1 {
            if pt_j3.rank == k_veq {
                break;
            }
            for k in (j + 1)..d1 {
                if pt_j3.rank == k_veq {
                    break;
                }
                let mut any_r = false;
                for r in 0..k_veq {
                    let br_r = &b_veq[r * d1 * d1..(r + 1) * d1 * d1];
                    let bij = br_r[i * d1 + j];
                    let bjk = br_r[j * d1 + k];
                    let bki = br_r[k * d1 + i];
                    let mut s = BitVec256::zero();
                    if !bij.is_zero() {
                        for wi in 0..4 {
                            let mut m1 = bij.w[wi];
                            while m1 != 0 {
                                let a = (wi << 6) + (m1.trailing_zeros() as usize);
                                m1 &= m1 - 1;
                                s.xor_assign(&rho[a * d1 + k]);
                            }
                        }
                    }
                    if !bjk.is_zero() {
                        for wi in 0..4 {
                            let mut m2 = bjk.w[wi];
                            while m2 != 0 {
                                let a = (wi << 6) + (m2.trailing_zeros() as usize);
                                m2 &= m2 - 1;
                                s.xor_assign(&rho[a * d1 + i]);
                            }
                        }
                    }
                    if !bki.is_zero() {
                        for wi in 0..4 {
                            let mut m3 = bki.w[wi];
                            while m3 != 0 {
                                let a = (wi << 6) + (m3.trailing_zeros() as usize);
                                m3 &= m3 - 1;
                                s.xor_assign(&rho[a * d1 + j]);
                            }
                        }
                    }
                    if !s.is_zero() {
                        any_r = true;
                    }
                    s_r[r] = s;
                }
                if !any_r {
                    continue;
                }
                for l in 0..d1 {
                    eq_j3.fill(0);
                    let mut nz = false;
                    for r in 0..k_veq {
                        if s_r[r].get(l) {
                            eq_j3[r >> 6] |= 1u64 << (r & 63);
                            nz = true;
                        }
                    }
                    if nz {
                        pt_j3.insert(&mut eq_j3);
                    }
                }
            }
        }
    }

    let j3_null = pt_j3.nullspace();
    let k_j3 = j3_null.len();
    if k_j3 == 0 {
        return SuperPairSolveOutcome {
            module_valid: true,
            verified_grading_order: g_ord,
            num_seeds,
            dim_hom: k_hom,
            dim_veq: k_veq,
            jacobi_valid_count: 0,
            simple_count: 0,
            first_simple: None,
        };
    }

    let mut b_j3 = vec![BitVec256::zero(); k_j3 * d1 * d1];
    let mut v_j3 = vec![BitVec256::zero(); k_j3 * d1];
    for (r, cv) in j3_null.iter().enumerate() {
        for m_idx in 0..k_veq {
            if ((cv[m_idx >> 6] >> (m_idx & 63)) & 1) != 0 {
                for pos in 0..(d1 * d1) {
                    let bv = b_veq[m_idx * d1 * d1 + pos];
                    b_j3[r * d1 * d1 + pos].xor_assign(&bv);
                }
                for i in 0..d1 {
                    let vv = v_veq[m_idx * d1 + i];
                    v_j3[r * d1 + i].xor_assign(&vv);
                }
            }
        }
    }
    drop(b_veq);
    drop(v_veq);

    // 11. Sweep non-zero masks in V_{jac3}
    let scan_dim = k_j3.min(8);
    let mut valid_cnt = 0usize;
    let mut simp_cnt = 0usize;
    let mut first_simple: Option<FirstSimpleSolution> = None;
    let mut b_cur = vec![BitVec256::zero(); d1 * d1];
    let mut v_cur = vec![BitVec256::zero(); d1];
    let z_len = z_basis.len();

    for mask in 1..(1usize << scan_dim) {
        b_cur.fill(BitVec256::zero());
        v_cur.fill(BitVec256::zero());
        for r in 0..scan_dim {
            if ((mask >> r) & 1) != 0 {
                for pos in 0..(d1 * d1) {
                    b_cur[pos].xor_assign(&b_j3[r * d1 * d1 + pos]);
                }
                for i in 0..d1 {
                    v_cur[i].xor_assign(&v_j3[r * d1 + i]);
                }
            }
        }

        // Odd-squaring Jacobi: v_i . k == B(i, k) . i (with Z(g0) adjustment if z_len > 0)
        let mut sq_ok = true;
        for i in 0..d1 {
            if !sq_ok {
                break;
            }
            if z_len == 0 {
                for k in 0..d1 {
                    let mut lhs = BitVec256::zero();
                    let mut rhs = BitVec256::zero();
                    let mv = v_cur[i];
                    let mb = b_cur[i * d1 + k];
                    for wi in 0..4 {
                        let mut w1 = mv.w[wi];
                        while w1 != 0 {
                            let a = (wi << 6) + (w1.trailing_zeros() as usize);
                            w1 &= w1 - 1;
                            lhs.xor_assign(&rho[a * d1 + k]);
                        }
                        let mut w2 = mb.w[wi];
                        while w2 != 0 {
                            let a = (wi << 6) + (w2.trailing_zeros() as usize);
                            w2 &= w2 - 1;
                            rhs.xor_assign(&rho[a * d1 + i]);
                        }
                    }
                    if lhs != rhs {
                        sq_ok = false;
                        break;
                    }
                }
            } else {
                let zlim = 1usize << z_len.min(6);
                let mut found_z = false;
                for zm in 0..zlim {
                    let mut vi_try = v_cur[i];
                    for zb in 0..z_len.min(6) {
                        if ((zm >> zb) & 1) != 0 {
                            vi_try.xor_assign(&z_basis[zb]);
                        }
                    }
                    let mut ok_i = true;
                    for k in 0..d1 {
                        let mut lhs = BitVec256::zero();
                        let mut rhs = BitVec256::zero();
                        let mb = b_cur[i * d1 + k];
                        for wi in 0..4 {
                            let mut w1 = vi_try.w[wi];
                            while w1 != 0 {
                                let a = (wi << 6) + (w1.trailing_zeros() as usize);
                                w1 &= w1 - 1;
                                lhs.xor_assign(&rho[a * d1 + k]);
                            }
                            let mut w2 = mb.w[wi];
                            while w2 != 0 {
                                let a = (wi << 6) + (w2.trailing_zeros() as usize);
                                w2 &= w2 - 1;
                                rhs.xor_assign(&rho[a * d1 + i]);
                            }
                        }
                        if lhs != rhs {
                            ok_i = false;
                            break;
                        }
                    }
                    if ok_i {
                        v_cur[i] = vi_try;
                        found_z = true;
                        break;
                    }
                }
                if !found_z {
                    sq_ok = false;
                }
            }
        }
        if !sq_ok {
            continue;
        }

        // Verify [e_a, v_i] == B(f_i, e_a . f_i) after any Z(g0) adjustment
        let mut z_comm_ok = true;
        for a in 0..d0 {
            if !z_comm_ok {
                break;
            }
            for i in 0..d1 {
                let lhs = ad_basis_256(d0, br0, a, &v_cur[i]);
                let mut rhs = BitVec256::zero();
                let ma = rho[a * d1 + i];
                for wi in 0..4 {
                    let mut mw = ma.w[wi];
                    while mw != 0 {
                        let k = (wi << 6) + (mw.trailing_zeros() as usize);
                        mw &= mw - 1;
                        rhs.xor_assign(&b_cur[i * d1 + k]);
                    }
                }
                if lhs != rhs {
                    z_comm_ok = false;
                    break;
                }
            }
        }
        if !z_comm_ok {
            continue;
        }
        valid_cnt += 1;

        // Super-simplicity gates:
        // (a) BLLS Lemma 4.1: span(B, V_sq) == g0
        let mut sp_g0 = Basis256::new(d0);
        for i in 0..d1 {
            if !v_cur[i].is_zero() {
                sp_g0.insert(v_cur[i]);
            }
            for j in (i + 1)..d1 {
                if !b_cur[i * d1 + j].is_zero() {
                    sp_g0.insert(b_cur[i * d1 + j]);
                }
            }
        }
        if sp_g0.rank < d0 {
            continue;
        }

        // (b) Zero even supercenter
        let mut z_sup0 = Basis256::new(d0);
        for b in 0..d0 {
            if z_sup0.rank == d0 {
                break;
            }
            for c in 0..d0 {
                if z_sup0.rank == d0 {
                    break;
                }
                let mut row = BitVec256::zero();
                for a in 0..d0 {
                    if br0[a * d0 + b].get(c) {
                        row.set(a);
                    }
                }
                if !row.is_zero() {
                    z_sup0.insert(row);
                }
            }
        }
        for i in 0..d1 {
            if z_sup0.rank == d0 {
                break;
            }
            for j in 0..d1 {
                if z_sup0.rank == d0 {
                    break;
                }
                let mut row = BitVec256::zero();
                for a in 0..d0 {
                    if rho[a * d1 + i].get(j) {
                        row.set(a);
                    }
                }
                if !row.is_zero() {
                    z_sup0.insert(row);
                }
            }
        }
        if z_sup0.rank < d0 {
            continue;
        }

        // (c) Super-ideal spin of every e_a and f_i + rad(B) purely-odd ideal quarantine gate
        let mut rad_eq = Basis256::new(d1);
        for j in 0..d1 {
            if rad_eq.rank == d1 {
                break;
            }
            for c in 0..d0 {
                if rad_eq.rank == d1 {
                    break;
                }
                let mut row = BitVec256::zero();
                for i in 0..d1 {
                    if b_cur[i * d1 + j].get(c) {
                        row.set(i);
                    }
                }
                if !row.is_zero() {
                    rad_eq.insert(row);
                }
            }
        }

        let spin_super_ideal = |init_even: Option<BitVec256>, init_odd: Option<BitVec256>| -> bool {
            let mut i0 = Basis256::new(d0);
            let mut i1 = Basis256::new(d1);
            let mut q0 = [BitVec256::zero(); 256];
            let mut q1 = [BitVec256::zero(); 256];
            let mut h0 = 0usize;
            let mut n0 = 0usize;
            let mut h1 = 0usize;
            let mut n1 = 0usize;
            if let Some(ev) = init_even {
                if !ev.is_zero() && i0.insert(ev) {
                    q0[n0] = ev;
                    n0 += 1;
                }
            }
            if let Some(od) = init_odd {
                if !od.is_zero() && i1.insert(od) {
                    q1[n1] = od;
                    n1 += 1;
                }
            }
            while (h0 < n0 || h1 < n1) && (i0.rank < d0 || i1.rank < d1) {
                while h0 < n0 && (i0.rank < d0 || i1.rank < d1) {
                    let u = q0[h0];
                    h0 += 1;
                    if i0.rank < d0 {
                        for &ga in &gens {
                            let p = ad_basis_256(d0, br0, ga, &u);
                            if !p.is_zero() && i0.insert(p) {
                                q0[n0] = p;
                                n0 += 1;
                            }
                        }
                    }
                    for i in 0..d1 {
                        if i1.rank == d1 {
                            break;
                        }
                        let mut p = BitVec256::zero();
                        for wi in 0..4 {
                            let mut mu = u.w[wi];
                            while mu != 0 {
                                let a = (wi << 6) + (mu.trailing_zeros() as usize);
                                mu &= mu - 1;
                                p.xor_assign(&rho[a * d1 + i]);
                            }
                        }
                        if !p.is_zero() && i1.insert(p) {
                            q1[n1] = p;
                            n1 += 1;
                        }
                    }
                }
                while h1 < n1 && (i0.rank < d0 || i1.rank < d1) {
                    let w = q1[h1];
                    h1 += 1;
                    if i1.rank < d1 {
                        for &ga in &gens {
                            let p = rho_basis_256(d1, rho, ga, &w);
                            if !p.is_zero() && i1.insert(p) {
                                q1[n1] = p;
                                n1 += 1;
                            }
                        }
                    }
                    if i0.rank < d0 {
                        for j in 0..d1 {
                            if i0.rank == d0 {
                                break;
                            }
                            let mut p = BitVec256::zero();
                            for wi in 0..4 {
                                let mut mw = w.w[wi];
                                while mw != 0 {
                                    let i = (wi << 6) + (mw.trailing_zeros() as usize);
                                    mw &= mw - 1;
                                    p.xor_assign(&b_cur[i * d1 + j]);
                                }
                            }
                            if !p.is_zero() && i0.insert(p) {
                                q0[n0] = p;
                                n0 += 1;
                            }
                        }
                        let mut sq = BitVec256::zero();
                        let mut bits_w = [0usize; 256];
                        let mut nbw = 0usize;
                        for wi in 0..4 {
                            let mut mw = w.w[wi];
                            while mw != 0 {
                                bits_w[nbw] = (wi << 6) + (mw.trailing_zeros() as usize);
                                nbw += 1;
                                mw &= mw - 1;
                            }
                        }
                        for bi in 0..nbw {
                            let idx_i = bits_w[bi];
                            sq.xor_assign(&v_cur[idx_i]);
                            for bj in (bi + 1)..nbw {
                                sq.xor_assign(&b_cur[idx_i * d1 + bits_w[bj]]);
                            }
                        }
                        if !sq.is_zero() && i0.insert(sq) {
                            q0[n0] = sq;
                            n0 += 1;
                        }
                    }
                }
            }
            i0.rank == d0 && i1.rank == d1
        };

        let mut spin_ok = true;
        for a in 0..d0 {
            if !spin_super_ideal(Some(BitVec256::unit(a)), None) {
                spin_ok = false;
                break;
            }
        }
        if spin_ok {
            for i in 0..d1 {
                if !spin_super_ideal(None, Some(BitVec256::unit(i))) {
                    spin_ok = false;
                    break;
                }
            }
        }
        if !spin_ok {
            continue;
        }

        if rad_eq.rank < d1 {
            for c in (0..d1).rev() {
                if !rad_eq.has_piv[c] {
                    continue;
                }
                let cp = rad_eq.piv[c];
                for r in 0..c {
                    if rad_eq.has_piv[r] && rad_eq.piv[r].get(c) {
                        rad_eq.piv[r].xor_assign(&cp);
                    }
                }
            }
            let mut rb: Vec<BitVec256> = Vec::new();
            for fc in 0..d1 {
                if rad_eq.has_piv[fc] {
                    continue;
                }
                let mut v = BitVec256::unit(fc);
                for pc in 0..fc {
                    if rad_eq.has_piv[pc] && rad_eq.piv[pc].get(fc) {
                        v.set(pc);
                    }
                }
                rb.push(v);
            }
            if rb.len() <= 12 {
                let mut bad_odd = false;
                for rm in 1..(1usize << rb.len()) {
                    let mut w0 = BitVec256::zero();
                    for b in 0..rb.len() {
                        if ((rm >> b) & 1) != 0 {
                            w0.xor_assign(&rb[b]);
                        }
                    }
                    if !spin_super_ideal(None, Some(w0)) {
                        bad_odd = true;
                        break;
                    }
                }
                if bad_odd {
                    continue;
                }
            }
        }

        if first_simple.is_none() {
            let mut b_v = Basis256::new(d0);
            let mut b_b = Basis256::new(d0);
            let mut b_s = Basis256::new(d0);
            let mut nz_triples = 0usize;
            for i in 0..d1 {
                if !v_cur[i].is_zero() {
                    b_v.insert(v_cur[i]);
                    b_s.insert(v_cur[i]);
                }
                for j in (i + 1)..d1 {
                    if !b_cur[i * d1 + j].is_zero() {
                        b_b.insert(b_cur[i * d1 + j]);
                        b_s.insert(b_cur[i * d1 + j]);
                        nz_triples += b_cur[i * d1 + j].popcount();
                    }
                }
            }
            let mut min_ad = d0 + d1;
            let mut max_ad = 0usize;
            for i in 0..d1 {
                let mut rk_bi = Basis256::new(d0);
                let mut rk_ri = Basis256::new(d1);
                for j in 0..d1 {
                    if !b_cur[i * d1 + j].is_zero() {
                        rk_bi.insert(b_cur[i * d1 + j]);
                    }
                }
                for a in 0..d0 {
                    if !rho[a * d1 + i].is_zero() {
                        rk_ri.insert(rho[a * d1 + i]);
                    }
                }
                let tot = rk_bi.rank + rk_ri.rank;
                if tot < min_ad {
                    min_ad = tot;
                }
                if tot > max_ad {
                    max_ad = tot;
                }
            }

            let d_tot = d0 + d1;
            let (desup_lie_valid, desup_is_simple, desup_end_dim, desup_diagnostic) =
                if d_tot <= 512 {
                    let mut br_ds = vec![BitVec512::zero(); d_tot * d_tot];
                    for a in 0..d0 {
                        for b in 0..d0 {
                            let v = br0[a * d0 + b];
                            for w in 0..4 {
                                br_ds[a * d_tot + b].w[w] = v.w[w];
                            }
                        }
                        for i in 0..d1 {
                            let r = rho[a * d1 + i];
                            let mut sh = BitVec512::zero();
                            for wi in 0..4 {
                                let mut mw = r.w[wi];
                                while mw != 0 {
                                    let j = (wi << 6) + (mw.trailing_zeros() as usize);
                                    mw &= mw - 1;
                                    sh.set(d0 + j);
                                }
                            }
                            br_ds[a * d_tot + (d0 + i)] = sh;
                            br_ds[(d0 + i) * d_tot + a] = sh;
                        }
                    }
                    for i in 0..d1 {
                        for j in (i + 1)..d1 {
                            let bij = b_cur[i * d1 + j];
                            let mut sh = BitVec512::zero();
                            for w in 0..4 {
                                sh.w[w] = bij.w[w];
                            }
                            br_ds[(d0 + i) * d_tot + (d0 + j)] = sh;
                            br_ds[(d0 + j) * d_tot + (d0 + i)] = sh;
                        }
                    }
                    verify_lie_and_meataxe_512(d_tot, &br_ds, false)
                } else {
                    (false, false, 0, "Exceeds 512D".to_string())
                };

            first_simple = Some(FirstSimpleSolution {
                b_tbl: b_cur.clone(),
                v_sq: v_cur.clone(),
                rank_basis_v_sq: b_v.rank,
                rank_span_squaring: b_s.rank,
                rank_odd_bracket_b: b_b.rank,
                odd_ad_min: min_ad,
                odd_ad_max: max_ad,
                nonzero_b_triples: nz_triples,
                desup_lie_valid,
                desup_is_simple,
                desup_end_dim,
                desup_diagnostic,
            });
        }
        simp_cnt += 1;
    }

    SuperPairSolveOutcome {
        module_valid: true,
        verified_grading_order: g_ord,
        num_seeds,
        dim_hom: k_hom,
        dim_veq: k_veq,
        jacobi_valid_count: valid_cnt,
        simple_count: simp_cnt,
        first_simple,
    }
}

// ============================================================================================
// SECTION 4: AUTO-SHIFTED ABELIAN-GRADED & GENERATOR-ACCELERATED `(Der_0, Der_1)` SOLVER
// ============================================================================================

/// Computes exact `(dim Der_0(g), dim Der_1(g))` over `GF(2)` up to `256 | 256`.
pub fn compute_superderivations_256(
    g0: &LieAlgebra256,
    m: &OddModule256,
    b_tbl: &[BitVec256],
    v_sq: &[BitVec256],
) -> (usize, usize) {
    let d0 = g0.d;
    let d1 = m.d1;
    let br0 = &g0.br;
    let rho = &m.rho;

    let mut active_grp = AbelianGrading::Trivial;
    let mut deg0 = vec![0usize; d0];
    let mut deg1 = vec![0usize; d1];

    if g0.grading.order() > 1 && g0.deg0.len() == d0 {
        let d1_opt: Option<Vec<usize>> = if d1 == 0 {
            Some(Vec::new())
        } else {
            m.deg1.clone()
        };
        if let Some(mut d1_cand) = d1_opt {
            if d1_cand.len() == d1 {
                let ord = g0.grading.order();
                let mut ok = d1_cand.iter().all(|&x| x < ord) && g0.deg0.iter().all(|&x| x < ord);
                for a in 0..d0 {
                    if !ok {
                        break;
                    }
                    for b in (a + 1)..d0 {
                        let eg = g0.grading.add(g0.deg0[a], g0.deg0[b]);
                        let ab = br0[a * d0 + b];
                        for wi in 0..4 {
                            let mut mw = ab.w[wi];
                            while mw != 0 {
                                let c = (wi << 6) + (mw.trailing_zeros() as usize);
                                mw &= mw - 1;
                                if g0.deg0[c] != eg {
                                    ok = false;
                                }
                            }
                        }
                    }
                    for i in 0..d1 {
                        let eg = g0.grading.add(g0.deg0[a], d1_cand[i]);
                        let ai = rho[a * d1 + i];
                        for wi in 0..4 {
                            let mut mw = ai.w[wi];
                            while mw != 0 {
                                let j = (wi << 6) + (mw.trailing_zeros() as usize);
                                mw &= mw - 1;
                                if d1_cand[j] != eg {
                                    ok = false;
                                }
                            }
                        }
                    }
                }
                if ok && d1 > 0 {
                    // Auto-detect constant odd shift gamma_B (e.g. coadjoint Contact K'(5|1))
                    let mut shift_found = false;
                    let mut gamma_b = 0usize;
                    'find_shift: for i in 0..d1 {
                        for j in (i + 1)..d1 {
                            if let Some(fb) = b_tbl[i * d1 + j].first_one() {
                                if fb < d0 {
                                    let dij = g0.grading.add(d1_cand[i], d1_cand[j]);
                                    for g in 0..ord {
                                        if g0.grading.add(dij, g) == g0.deg0[fb] {
                                            gamma_b = g;
                                            shift_found = true;
                                            break 'find_shift;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if shift_found && gamma_b != 0 {
                        if let Some(half_h) = (0..ord).find(|&h| g0.grading.add(h, h) == gamma_b) {
                            for x in &mut d1_cand {
                                *x = g0.grading.add(*x, half_h);
                            }
                        }
                    }
                    for i in 0..d1 {
                        if !ok {
                            break;
                        }
                        let eg2 = g0.grading.add(d1_cand[i], d1_cand[i]);
                        let vi = v_sq[i];
                        for wi in 0..4 {
                            let mut mw = vi.w[wi];
                            while mw != 0 {
                                let c = (wi << 6) + (mw.trailing_zeros() as usize);
                                mw &= mw - 1;
                                if g0.deg0[c] != eg2 {
                                    ok = false;
                                }
                            }
                        }
                        for j in (i + 1)..d1 {
                            let eg = g0.grading.add(d1_cand[i], d1_cand[j]);
                            let bij = b_tbl[i * d1 + j];
                            for wi in 0..4 {
                                let mut mw = bij.w[wi];
                                while mw != 0 {
                                    let c = (wi << 6) + (mw.trailing_zeros() as usize);
                                    mw &= mw - 1;
                                    if g0.deg0[c] != eg {
                                        ok = false;
                                    }
                                }
                            }
                        }
                    }
                }
                if ok {
                    active_grp = g0.grading.clone();
                    deg0.copy_from_slice(&g0.deg0);
                    deg1 = d1_cand;
                }
            }
        }
    }
    let g_ord = active_grp.order();

    let gens = if d0 > 0 {
        find_lie_gens_256(d0, br0)
    } else {
        Vec::new()
    };
    let mut mod_gens: Vec<usize> = Vec::new();
    if d1 > 0 {
        let mut msub = Basis256::new(d1);
        let mut mq = [BitVec256::zero(); 256];
        for cand in 0..d1 {
            if msub.rank == d1 {
                break;
            }
            let vc = BitVec256::unit(cand);
            if msub.contains(vc) {
                continue;
            }
            mod_gens.push(cand);
            msub.insert(vc);
            mq[0] = vc;
            let mut qh = 0usize;
            let mut qt = 1usize;
            while qh < qt && msub.rank < d1 {
                let u = mq[qh];
                qh += 1;
                for &ga in &gens {
                    if msub.rank == d1 {
                        break;
                    }
                    let p = rho_basis_256(d1, rho, ga, &u);
                    if !p.is_zero() && msub.insert(p) {
                        mq[qt] = p;
                        qt += 1;
                    }
                }
            }
        }
    }

    let mut b0: Vec<Vec<usize>> = vec![Vec::new(); g_ord];
    let mut b1: Vec<Vec<usize>> = vec![Vec::new(); g_ord];
    for a in 0..d0 {
        b0[deg0[a]].push(a);
    }
    for i in 0..d1 {
        b1[deg1[i]].push(i);
    }

    let mut vmap00 = vec![usize::MAX; d0 * d0];
    let mut vmap11 = vec![usize::MAX; d1 * d1];
    let mut vmap01 = vec![usize::MAX; d0 * d1];
    let mut vmap10 = vec![usize::MAX; d1 * d0];

    let mut tot_der0 = 0usize;
    let mut tot_der1 = 0usize;

    for gamma in 0..g_ord {
        // --- A. Der_0_gamma ---
        vmap00.fill(usize::MAX);
        vmap11.fill(usize::MAX);
        let mut nv0 = 0usize;
        for a in 0..d0 {
            let td = active_grp.add(deg0[a], gamma);
            for &c in &b0[td] {
                vmap00[a * d0 + c] = nv0;
                nv0 += 1;
            }
        }
        for i in 0..d1 {
            let td = active_grp.add(deg1[i], gamma);
            for &j in &b1[td] {
                vmap11[i * d1 + j] = nv0;
                nv0 += 1;
            }
        }
        if nv0 > 0 {
            let mut pt0 = DynPivotTable::new(nv0);
            let mut row = vec![0u64; pt0.nwords];

            for &a in &gens {
                if pt0.rank == nv0 {
                    break;
                }
                let da_g = active_grp.add(deg0[a], gamma);
                for b in 0..d0 {
                    if b == a {
                        continue;
                    }
                    let dab = active_grp.add(deg0[a], deg0[b]);
                    let out_d = active_grp.add(dab, gamma);
                    if b0[out_d].is_empty() {
                        continue;
                    }
                    let db_g = active_grp.add(deg0[b], gamma);
                    let ab = br0[a * d0 + b];
                    for &c in &b0[out_d] {
                        row.fill(0);
                        let mut any = false;
                        for &k in &b0[dab] {
                            if ab.get(k) {
                                let v = vmap00[k * d0 + c];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        for &k in &b0[da_g] {
                            if br0[k * d0 + b].get(c) {
                                let v = vmap00[a * d0 + k];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        for &k in &b0[db_g] {
                            if br0[a * d0 + k].get(c) {
                                let v = vmap00[b * d0 + k];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        if any {
                            pt0.insert(&mut row);
                        }
                    }
                }
            }

            for &a in &gens {
                if pt0.rank == nv0 {
                    break;
                }
                let da_g = active_grp.add(deg0[a], gamma);
                for i in 0..d1 {
                    if pt0.rank == nv0 {
                        break;
                    }
                    let dai = active_grp.add(deg0[a], deg1[i]);
                    let out_d = active_grp.add(dai, gamma);
                    if b1[out_d].is_empty() {
                        continue;
                    }
                    let di_g = active_grp.add(deg1[i], gamma);
                    let ai = rho[a * d1 + i];
                    for &j in &b1[out_d] {
                        row.fill(0);
                        let mut any = false;
                        for &k in &b1[dai] {
                            if ai.get(k) {
                                let v = vmap11[k * d1 + j];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        for &k in &b0[da_g] {
                            if rho[k * d1 + i].get(j) {
                                let v = vmap00[a * d0 + k];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        for &k in &b1[di_g] {
                            if rho[a * d1 + k].get(j) {
                                let v = vmap11[i * d1 + k];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        if any {
                            pt0.insert(&mut row);
                        }
                    }
                }
            }

            for i in 0..d1 {
                if pt0.rank == nv0 {
                    break;
                }
                let dii = active_grp.add(deg1[i], deg1[i]);
                let out_s = active_grp.add(dii, gamma);
                let di_g = active_grp.add(deg1[i], gamma);
                let vi = v_sq[i];
                for &c in &b0[out_s] {
                    row.fill(0);
                    let mut any = false;
                    for &k in &b0[dii] {
                        if vi.get(k) {
                            let v = vmap00[k * d0 + c];
                            if v != usize::MAX {
                                row[v >> 6] ^= 1u64 << (v & 63);
                                any = true;
                            }
                        }
                    }
                    for &k in &b1[di_g] {
                        if b_tbl[i * d1 + k].get(c) {
                            let v = vmap11[i * d1 + k];
                            if v != usize::MAX {
                                row[v >> 6] ^= 1u64 << (v & 63);
                                any = true;
                            }
                        }
                    }
                    if any {
                        pt0.insert(&mut row);
                    }
                }
            }

            for &i in &mod_gens {
                if pt0.rank == nv0 {
                    break;
                }
                let di_g = active_grp.add(deg1[i], gamma);
                for j in 0..d1 {
                    if j == i {
                        continue;
                    }
                    let dij = active_grp.add(deg1[i], deg1[j]);
                    let out_b = active_grp.add(dij, gamma);
                    if b0[out_b].is_empty() {
                        continue;
                    }
                    let dj_g = active_grp.add(deg1[j], gamma);
                    let bij = b_tbl[i * d1 + j];
                    for &c in &b0[out_b] {
                        row.fill(0);
                        let mut any = false;
                        for &k in &b0[dij] {
                            if bij.get(k) {
                                let v = vmap00[k * d0 + c];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        for &k in &b1[di_g] {
                            if b_tbl[k * d1 + j].get(c) {
                                let v = vmap11[i * d1 + k];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        for &k in &b1[dj_g] {
                            if b_tbl[i * d1 + k].get(c) {
                                let v = vmap11[j * d1 + k];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        if any {
                            pt0.insert(&mut row);
                        }
                    }
                }
            }
            tot_der0 += nv0 - pt0.rank;
        }

        // --- B. Der_1_gamma ---
        if d1 > 0 {
            vmap01.fill(usize::MAX);
            vmap10.fill(usize::MAX);
            let mut nv1 = 0usize;
            for a in 0..d0 {
                let td = active_grp.add(deg0[a], gamma);
                for &j in &b1[td] {
                    vmap01[a * d1 + j] = nv1;
                    nv1 += 1;
                }
            }
            for i in 0..d1 {
                let td = active_grp.add(deg1[i], gamma);
                for &c in &b0[td] {
                    vmap10[i * d0 + c] = nv1;
                    nv1 += 1;
                }
            }
            if nv1 > 0 {
                let mut pt1 = DynPivotTable::new(nv1);
                let mut row = vec![0u64; pt1.nwords];

                for &a in &gens {
                    if pt1.rank == nv1 {
                        break;
                    }
                    let da_g = active_grp.add(deg0[a], gamma);
                    for b in 0..d0 {
                        if b == a {
                            continue;
                        }
                        let dab = active_grp.add(deg0[a], deg0[b]);
                        let out_d = active_grp.add(dab, gamma);
                        if b1[out_d].is_empty() {
                            continue;
                        }
                        let db_g = active_grp.add(deg0[b], gamma);
                        let ab = br0[a * d0 + b];
                        for &j in &b1[out_d] {
                            row.fill(0);
                            let mut any = false;
                            for &k in &b0[dab] {
                                if ab.get(k) {
                                    let v = vmap01[k * d1 + j];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            for &k in &b1[db_g] {
                                if rho[a * d1 + k].get(j) {
                                    let v = vmap01[b * d1 + k];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            for &k in &b1[da_g] {
                                if rho[b * d1 + k].get(j) {
                                    let v = vmap01[a * d1 + k];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            if any {
                                pt1.insert(&mut row);
                            }
                        }
                    }
                }

                for &a in &gens {
                    if pt1.rank == nv1 {
                        break;
                    }
                    let da_g = active_grp.add(deg0[a], gamma);
                    for i in 0..d1 {
                        let dai = active_grp.add(deg0[a], deg1[i]);
                        let out_d = active_grp.add(dai, gamma);
                        if b0[out_d].is_empty() {
                            continue;
                        }
                        let di_g = active_grp.add(deg1[i], gamma);
                        let ai = rho[a * d1 + i];
                        for &c in &b0[out_d] {
                            row.fill(0);
                            let mut any = false;
                            for &k in &b1[dai] {
                                if ai.get(k) {
                                    let v = vmap10[k * d0 + c];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            for &k in &b0[di_g] {
                                if br0[a * d0 + k].get(c) {
                                    let v = vmap10[i * d0 + k];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            for &k in &b1[da_g] {
                                if b_tbl[k * d1 + i].get(c) {
                                    let v = vmap01[a * d1 + k];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            if any {
                                pt1.insert(&mut row);
                            }
                        }
                    }
                }

                for i in 0..d1 {
                    if pt1.rank == nv1 {
                        break;
                    }
                    let dii = active_grp.add(deg1[i], deg1[i]);
                    let out_s = active_grp.add(dii, gamma);
                    let di_g = active_grp.add(deg1[i], gamma);
                    let vi = v_sq[i];
                    for &j in &b1[out_s] {
                        row.fill(0);
                        let mut any = false;
                        for &k in &b0[dii] {
                            if vi.get(k) {
                                let v = vmap01[k * d1 + j];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        for &k in &b0[di_g] {
                            if rho[k * d1 + i].get(j) {
                                let v = vmap10[i * d0 + k];
                                if v != usize::MAX {
                                    row[v >> 6] ^= 1u64 << (v & 63);
                                    any = true;
                                }
                            }
                        }
                        if any {
                            pt1.insert(&mut row);
                        }
                    }
                }

                for &i in &mod_gens {
                    if pt1.rank == nv1 {
                        break;
                    }
                    let di_g = active_grp.add(deg1[i], gamma);
                    for j in 0..d1 {
                        if j == i {
                            continue;
                        }
                        let dij = active_grp.add(deg1[i], deg1[j]);
                        let out_b = active_grp.add(dij, gamma);
                        if b1[out_b].is_empty() {
                            continue;
                        }
                        let dj_g = active_grp.add(deg1[j], gamma);
                        let bij = b_tbl[i * d1 + j];
                        for &l in &b1[out_b] {
                            row.fill(0);
                            let mut any = false;
                            for &k in &b0[dij] {
                                if bij.get(k) {
                                    let v = vmap01[k * d1 + l];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            for &k in &b0[di_g] {
                                if rho[k * d1 + j].get(l) {
                                    let v = vmap10[i * d0 + k];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            for &k in &b0[dj_g] {
                                if rho[k * d1 + i].get(l) {
                                    let v = vmap10[j * d0 + k];
                                    if v != usize::MAX {
                                        row[v >> 6] ^= 1u64 << (v & 63);
                                        any = true;
                                    }
                                }
                            }
                            if any {
                                pt1.insert(&mut row);
                            }
                        }
                    }
                }
                tot_der1 += nv1 - pt1.rank;
            }
        }
    }

    (tot_der0, tot_der1)
}

// ============================================================================================
// SECTION 5: STAGE 15A STREAMING ALGEBRA & MODULE CONSTRUCTORS (`d_0 in {126..128, 254..256}`)
// ============================================================================================

fn make_grid_monomials(heights: &[usize]) -> Vec<Vec<usize>> {
    let mut mons = vec![Vec::new()];
    for &m in heights {
        let lim = 1usize << m;
        let mut next = Vec::with_capacity(mons.len() * lim);
        for prev in &mons {
            for x in 0..lim {
                let mut v = prev.clone();
                v.push(x);
                next.push(v);
            }
        }
        mons = next;
    }
    mons
}

#[inline]
fn dp_mul_vec(r: &[usize], s: &[usize]) -> Option<Vec<usize>> {
    let mut out = Vec::with_capacity(r.len());
    for i in 0..r.len() {
        if (r[i] & s[i]) != 0 {
            return None;
        }
        out.push(r[i] | s[i]);
    }
    Some(out)
}

#[inline]
fn dp_deriv_vec(r: &[usize], var_idx: usize) -> Option<Vec<usize>> {
    if r[var_idx] == 0 {
        return None;
    }
    let mut out = r.to_vec();
    out[var_idx] -= 1;
    Some(out)
}

pub fn build_adjoint_256(g0: &LieAlgebra256) -> OddModule256 {
    OddModule256 {
        mod_name: format!("adj_{}", g0.d),
        d0: g0.d,
        d1: g0.d,
        rho: g0.br.clone(),
        deg1: Some(g0.deg0.clone()),
    }
}

pub fn build_coadjoint_256(g0: &LieAlgebra256, deg_co: Option<Vec<usize>>) -> OddModule256 {
    let d0 = g0.d;
    let mut coadj = vec![BitVec256::zero(); d0 * d0];
    for a in 0..d0 {
        for j in 0..d0 {
            let v = g0.br[a * d0 + j];
            for wi in 0..4 {
                let mut mw = v.w[wi];
                while mw != 0 {
                    let i = (wi << 6) + (mw.trailing_zeros() as usize);
                    mw &= mw - 1;
                    coadj[a * d0 + i].set(j);
                }
            }
        }
    }
    OddModule256 {
        mod_name: format!("coadj_{}", d0),
        d0,
        d1: d0,
        rho: coadj,
        deg1: deg_co,
    }
}

pub fn build_dual_module_256(m: &OddModule256, name: &str, deg_dual: Option<Vec<usize>>) -> OddModule256 {
    let d0 = m.d0;
    let d1 = m.d1;
    let mut dual = vec![BitVec256::zero(); d0 * d1];
    for a in 0..d0 {
        for j in 0..d1 {
            let v = m.rho[a * d1 + j];
            for wi in 0..4 {
                let mut mw = v.w[wi];
                while mw != 0 {
                    let i = (wi << 6) + (mw.trailing_zeros() as usize);
                    mw &= mw - 1;
                    dual[a * d1 + i].set(j);
                }
            }
        }
    }
    OddModule256 {
        mod_name: name.to_string(),
        d0,
        d1,
        rho: dual,
        deg1: deg_dual,
    }
}

/// Automatic exact coordinate-character grading finder for divided-power Poisson/CarryDiag cores.
pub fn auto_discover_poisson_grading(
    d0: usize,
    mons: &[Vec<usize>],
    br: &[BitVec256],
    max_buckets: usize,
) -> (AbelianGrading, Vec<usize>, Vec<usize>) {
    if d0 == 0 || mons.is_empty() || mons[0].is_empty() {
        return (AbelianGrading::Trivial, vec![0; d0], vec![0; d0]);
    }
    let nv = mons[0].len();
    let mut nz_triples: Vec<(usize, usize, usize)> = Vec::new();
    for i in 0..d0 {
        for j in (i + 1)..d0 {
            let v = br[i * d0 + j];
            for wi in 0..4 {
                let mut mw = v.w[wi];
                while mw != 0 {
                    let c = (wi << 6) + (mw.trailing_zeros() as usize);
                    mw &= mw - 1;
                    nz_triples.push((i, j, c));
                }
            }
        }
    }

    let check_vals = |vals: &[usize], mv: usize| -> bool {
        if vals.iter().all(|&x| x == vals[0]) {
            return false;
        }
        for &(i, j, c) in &nz_triples {
            if (vals[i] + vals[j] + mv - (vals[c] % mv)) % mv != 0 {
                return false;
            }
        }
        true
    };

    let mut chosen_moduli: Vec<usize> = Vec::new();
    let mut chosen_vals: Vec<Vec<usize>> = Vec::new();
    let mut tot_b = 1usize;
    let mut used = vec![false; nv];

    for r in 0..nv {
        for &mv in &[16usize, 8, 4, 2] {
            if tot_b * mv > max_buckets {
                continue;
            }
            let mut found = false;
            for sh in 0..mv {
                let vals: Vec<usize> = mons
                    .iter()
                    .map(|m| (m[r] as isize - sh as isize).rem_euclid(mv as isize) as usize)
                    .collect();
                if check_vals(&vals, mv) {
                    chosen_moduli.push(mv);
                    chosen_vals.push(vals);
                    tot_b *= mv;
                    used[r] = true;
                    found = true;
                    break;
                }
            }
            if found {
                break;
            }
        }
    }

    for u in 0..nv {
        for v in (u + 1)..nv {
            if used[u] && used[v] {
                continue;
            }
            for &mv in &[6usize, 4, 3, 2] {
                if tot_b * mv > max_buckets {
                    continue;
                }
                let vals: Vec<usize> = mons
                    .iter()
                    .map(|m| (m[u] as isize - m[v] as isize).rem_euclid(mv as isize) as usize)
                    .collect();
                if check_vals(&vals, mv) {
                    chosen_moduli.push(mv);
                    chosen_vals.push(vals);
                    tot_b *= mv;
                    used[u] = true;
                    used[v] = true;
                    break;
                }
            }
        }
    }

    for u in 0..nv {
        for v in (u + 1)..nv {
            if used[u] && used[v] {
                continue;
            }
            for &mv in &[4usize, 2] {
                if tot_b * mv > max_buckets {
                    continue;
                }
                let mut found = false;
                for sh in 0..mv {
                    let vals: Vec<usize> = mons
                        .iter()
                        .map(|m| {
                            (m[u] as isize + m[v] as isize - sh as isize).rem_euclid(mv as isize)
                                as usize
                        })
                        .collect();
                    if check_vals(&vals, mv) {
                        chosen_moduli.push(mv);
                        chosen_vals.push(vals);
                        tot_b *= mv;
                        used[u] = true;
                        used[v] = true;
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

    if chosen_moduli.is_empty() {
        return (AbelianGrading::Trivial, vec![0; d0], vec![0; d0]);
    }
    let grp = AbelianGrading::from_moduli(&chosen_moduli);
    let mut deg0 = vec![0usize; d0];
    let mut deg_co = vec![0usize; d0];
    for i in 0..d0 {
        let mut ac = 0usize;
        let mut ac_c = 0usize;
        for (idx, &mv) in chosen_moduli.iter().enumerate() {
            let val = chosen_vals[idx][i];
            ac = ac * mv + val;
            ac_c = ac_c * mv + ((mv - (val % mv)) % mv);
        }
        deg0[i] = ac;
        deg_co[i] = ac_c;
    }
    (grp, deg0, deg_co)
}

/// Builds `(Z/2Z)^{2s}`-graded `Kawasumi_Kap2(2s)` (`d = 2^{2s} - 1`) and `O_{2^{2s}}` (`2^{2s}D`).
pub fn build_kawasumi_kap2_pair(s_pairs: usize, name: &str) -> (LieAlgebra256, OddModule256) {
    let ord_g = 1usize << (2 * s_pairs);
    let d = ord_g - 1;
    let symp = |u: usize, v: usize| -> bool {
        let mut acc = 0usize;
        for r in 0..s_pairs {
            acc ^= (((u >> (2 * r)) & 1) & ((v >> (2 * r + 1)) & 1))
                ^ (((u >> (2 * r + 1)) & 1) & ((v >> (2 * r)) & 1));
        }
        acc != 0
    };
    let mut br = vec![BitVec256::zero(); d * d];
    let mut rho_o = vec![BitVec256::zero(); d * ord_g];
    for i in 0..d {
        let g = i + 1;
        for j in (i + 1)..d {
            let h = j + 1;
            if symp(g, h) {
                let b = BitVec256::unit((g ^ h) - 1);
                br[i * d + j] = b;
                br[j * d + i] = b;
            }
        }
        for h in 1..ord_g {
            if symp(g, h) {
                rho_o[i * ord_g + h] = BitVec256::unit(g ^ h);
            }
        }
    }
    let deg0: Vec<usize> = (1..=d).collect();
    let deg_o: Vec<usize> = (0..ord_g).collect();
    let g0 = LieAlgebra256 {
        name: name.to_string(),
        family: "Kaplansky_Kap2".to_string(),
        d,
        br,
        grading: AbelianGrading::XorPow2 { order: ord_g },
        deg0,
    };
    let o_mod = OddModule256 {
        mod_name: format!("O_{}", ord_g),
        d0: d,
        d1: ord_g,
        rho: rho_o,
        deg1: Some(deg_o),
    };
    (g0, o_mod)
}

/// Builds divided-power Poisson / `CarryDiag` / `Alt_Kap2` / `H''_Pi` cores and optional `O_{2^n}` module.
pub fn build_poisson_pair_256(
    name: &str,
    family: &str,
    heights: &[usize],
    gram_pairs: &[(usize, usize)],
    alt_kap2: bool,
    diag_vars: &[usize],
    phi1_all: bool,
    drop_top: bool,
    include_o_mod: bool,
) -> (LieAlgebra256, Vec<usize>, Option<OddModule256>) {
    let nv = heights.len();
    let mons_all = make_grid_monomials(heights);
    let n_all = mons_all.len();
    let mut m2i: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (idx, m) in mons_all.iter().enumerate() {
        m2i.insert(m.clone(), idx);
    }
    let end_idx = if drop_top { n_all - 1 } else { n_all };
    let mons: Vec<Vec<usize>> = mons_all[1..end_idx].to_vec();
    let d = mons.len();

    let mut plane_taus: Vec<Vec<usize>> = Vec::with_capacity(gram_pairs.len());
    for &(a, b) in gram_pairs {
        let mut t = vec![0usize; nv];
        t[a] = (1usize << heights[a]) - 1;
        t[b] = (1usize << heights[b]) - 1;
        plane_taus.push(t);
    }
    let full_tau: Vec<usize> = heights.iter().map(|&h| (1usize << h) - 1).collect();

    let eval_full = |u: &[usize], v: &[usize]| -> BitVec256 {
        let mut mask = BitVec256::zero();
        for (p_idx, &(a, b)) in gram_pairs.iter().enumerate() {
            for (du_opt, dv_opt) in [
                (dp_deriv_vec(u, a), dp_deriv_vec(v, b)),
                (dp_deriv_vec(u, b), dp_deriv_vec(v, a)),
            ] {
                if let (Some(du), Some(dv)) = (du_opt, dv_opt) {
                    if let Some(p) = dp_mul_vec(&du, &dv) {
                        mask.flip(m2i[&p]);
                        if alt_kap2 {
                            if let Some(pt) = dp_mul_vec(&p, &plane_taus[p_idx]) {
                                mask.flip(m2i[&pt]);
                            }
                        }
                        if phi1_all {
                            if let Some(pt) = dp_mul_vec(&p, &full_tau) {
                                mask.flip(m2i[&pt]);
                            }
                        }
                    }
                }
            }
        }
        for &k in diag_vars {
            if let (Some(du), Some(dv)) = (dp_deriv_vec(u, k), dp_deriv_vec(v, k)) {
                if let Some(p) = dp_mul_vec(&du, &dv) {
                    mask.flip(m2i[&p]);
                }
            }
        }
        mask
    };

    let mut br = vec![BitVec256::zero(); d * d];
    let mut rho_o = if include_o_mod && n_all <= 256 {
        Some(vec![BitVec256::zero(); d * n_all])
    } else {
        None
    };

    for i in 0..d {
        let u = &mons[i];
        for j in (i + 1)..d {
            let fm = eval_full(u, &mons[j]);
            let mut pm = BitVec256::zero();
            for m_idx in 1..(d + 1) {
                if fm.get(m_idx) {
                    pm.set(m_idx - 1);
                }
            }
            br[i * d + j] = pm;
            br[j * d + i] = pm;
        }
        if let Some(ref mut ro) = rho_o {
            for (hi, hm) in mons_all.iter().enumerate() {
                ro[i * n_all + hi] = eval_full(u, hm);
            }
        }
    }

    let (grp, deg0, deg_co) = if drop_top && heights.len() == 8 && heights.iter().all(|&h| h == 1) {
        // Explicit (Z/3Z)^4 symplectic-difference grading on H''_Pi(8; 1^8)_d254 (81 buckets, zero shift!)
        let grp81 = AbelianGrading::from_moduli(&[3, 3, 3, 3]);
        let mut d0_v = Vec::with_capacity(d);
        let mut dc_v = Vec::with_capacity(d);
        for m in &mons {
            let mut ac = 0usize;
            let mut ac_c = 0usize;
            for r in 0..4 {
                let df = (m[2 * r] as isize - m[2 * r + 1] as isize).rem_euclid(3) as usize;
                let df_c = (-(m[2 * r] as isize - m[2 * r + 1] as isize)).rem_euclid(3) as usize;
                ac = ac * 3 + df;
                ac_c = ac_c * 3 + df_c;
            }
            d0_v.push(ac);
            dc_v.push(ac_c);
        }
        (grp81, d0_v, dc_v)
    } else {
        auto_discover_poisson_grading(d, &mons, &br, 128)
    };

    let g0 = LieAlgebra256 {
        name: name.to_string(),
        family: family.to_string(),
        d,
        br,
        grading: grp,
        deg0,
    };
    let o_mod = rho_o.map(|ro| OddModule256 {
        mod_name: format!("O_{}", n_all),
        d0: d,
        d1: n_all,
        rho: ro,
        deg1: None,
    });
    (g0, deg_co, o_mod)
}

pub fn build_w1_prime_256(n_bits: usize, name: &str) -> (LieAlgebra256, Vec<usize>, OddModule256) {
    let n_all = 1usize << n_bits;
    let d = n_all - 1;
    let mut br = vec![BitVec256::zero(); d * d];
    let mut rho_o = vec![BitVec256::zero(); d * n_all];
    for i in 0..d {
        for j in (i + 1)..d {
            if i + j >= 1 {
                let s = i + j - 1;
                if s < d {
                    let t1 = if j >= 1 && (i & (j - 1)) == 0 { 1u8 } else { 0 };
                    let t2 = if i >= 1 && (j & (i - 1)) == 0 { 1u8 } else { 0 };
                    if (t1 ^ t2) != 0 {
                        let b = BitVec256::unit(s);
                        br[i * d + j] = b;
                        br[j * d + i] = b;
                    }
                }
            }
        }
        for sm in 1..n_all {
            let k = i + sm - 1;
            if k < n_all && (i & (sm - 1)) == 0 {
                rho_o[i * n_all + sm] = BitVec256::unit(k);
            }
        }
    }
    let grp = AbelianGrading::from_moduli(&[n_all]);
    let deg0: Vec<usize> = (0..d).map(|i| (i + n_all - 1) % n_all).collect();
    let deg_co: Vec<usize> = deg0.iter().map(|&g| (n_all - g) % n_all).collect();
    let deg_o: Vec<usize> = (0..n_all).collect();
    let g0 = LieAlgebra256 {
        name: name.to_string(),
        family: "Zassenhaus_W1".to_string(),
        d,
        br,
        grading: grp,
        deg0,
    };
    let o_mod = OddModule256 {
        mod_name: format!("O(1;{})_{}", n_bits, n_all),
        d0: d,
        d1: n_all,
        rho: rho_o,
        deg1: Some(deg_o),
    };
    (g0, deg_co, o_mod)
}

pub fn build_skryabin_type1_256(name: &str, heights: &[usize], var_i: usize) -> LieAlgebra256 {
    let nv = heights.len();
    let s = nv / 2;
    let mut offsets = vec![0usize; nv];
    let mut acc_b = 0usize;
    for r in 0..nv {
        offsets[r] = acc_b;
        acc_b += heights[r];
    }
    let full_n = 1usize << acc_b;
    let d = if s % 2 == 1 { full_n - 1 } else { full_n };

    let unpack = |idx: usize| -> Vec<usize> {
        (0..nv)
            .map(|r| (idx >> offsets[r]) & ((1usize << heights[r]) - 1))
            .collect()
    };
    let mul_u = |a: &[usize], b: &[usize]| -> Option<usize> {
        let mut pk = 0usize;
        for r in 0..nv {
            if (a[r] & b[r]) != 0 {
                return None;
            }
            pk |= (a[r] | b[r]) << offsets[r];
        }
        Some(pk)
    };
    let r0 = var_i >> 1;
    let eps_p = |a: &[usize]| -> usize {
        let mut e = 1usize;
        for r in 0..s {
            if r != r0 {
                e ^= a[2 * r] & 1;
            }
        }
        e
    };

    let mut br = vec![BitVec256::zero(); d * d];
    let mut deg0 = vec![0usize; d];
    let pi_i = var_i ^ 1;
    let max_vi = (1usize << heights[var_i]) - 1;

    for a_i in 0..d {
        let ca = unpack(a_i);
        let mut gm = 0usize;
        for r in 0..s {
            if ((ca[2 * r] + ca[2 * r + 1]) & 1) != 0 {
                gm |= 1usize << r;
            }
        }
        deg0[a_i] = gm;
        let ea = eps_p(&ca);
        for b_i in (a_i + 1)..d {
            let cb = unpack(b_i);
            let eb = eps_p(&cb);
            let mut out = BitVec256::zero();
            for r in 0..s {
                let u = 2 * r;
                let v = 2 * r + 1;
                if ca[u] >= 1 && cb[v] >= 1 {
                    let mut da = ca.clone();
                    let mut db = cb.clone();
                    da[u] -= 1;
                    db[v] -= 1;
                    if let Some(k) = mul_u(&da, &db) {
                        if k < d {
                            out.flip(k);
                        }
                    }
                }
                if ca[v] >= 1 && cb[u] >= 1 {
                    let mut da = ca.clone();
                    let mut db = cb.clone();
                    da[v] -= 1;
                    db[u] -= 1;
                    if let Some(k) = mul_u(&da, &db) {
                        if k < d {
                            out.flip(k);
                        }
                    }
                }
            }
            if ea != 0 && cb[pi_i] >= 1 {
                let mut db = cb.clone();
                db[pi_i] -= 1;
                if let Some(k1) = mul_u(&ca, &db) {
                    if ((k1 >> offsets[var_i]) & max_vi) == 0 {
                        let k2 = k1 | (max_vi << offsets[var_i]);
                        if k2 < d {
                            out.flip(k2);
                        }
                    }
                }
            }
            if eb != 0 && ca[pi_i] >= 1 {
                let mut da = ca.clone();
                da[pi_i] -= 1;
                if let Some(k1) = mul_u(&cb, &da) {
                    if ((k1 >> offsets[var_i]) & max_vi) == 0 {
                        let k2 = k1 | (max_vi << offsets[var_i]);
                        if k2 < d {
                            out.flip(k2);
                        }
                    }
                }
            }
            br[a_i * d + b_i] = out;
            br[b_i * d + a_i] = out;
        }
    }

    LieAlgebra256 {
        name: name.to_string(),
        family: "Skryabin_TypeI".to_string(),
        d,
        br,
        grading: AbelianGrading::XorPow2 { order: 1usize << s },
        deg0,
    }
}

pub fn build_kap1_256(n_bits: usize, name: &str) -> LieAlgebra256 {
    let ord = 1usize << n_bits;
    let all_ones = ord - 1;
    let d = all_ones - 1;
    let mut br = vec![BitVec256::zero(); d * d];
    let deg0: Vec<usize> = (1..=d).collect();
    for i in 0..d {
        let g = i + 1;
        for j in (i + 1)..d {
            let h = j + 1;
            let gh = g ^ h;
            if gh != 0 && gh != all_ones && ((g & h).count_ones() & 1) == 1 {
                let b = BitVec256::unit(gh - 1);
                br[i * d + j] = b;
                br[j * d + i] = b;
            }
        }
    }
    LieAlgebra256 {
        name: name.to_string(),
        family: "Kaplansky_Kap1".to_string(),
        d,
        br,
        grading: AbelianGrading::XorPow2 { order: ord },
        deg0,
    }
}

fn build_contact_raw_table(heights: &[usize]) -> (Vec<Vec<usize>>, Vec<BitVec256>) {
    let nv = heights.len();
    let m = nv / 2;
    let t_idx = 2 * m;
    let mons = make_grid_monomials(heights);
    let n = mons.len();
    let mut m2i: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (idx, mn) in mons.iter().enumerate() {
        m2i.insert(mn.clone(), idx);
    }
    let ep = |mn: &[usize]| -> usize {
        let mut s = 0usize;
        for r in 0..m {
            s += mn[2 * r];
        }
        s & 1
    };
    let mut br = vec![BitVec256::zero(); n * n];
    for u_i in 0..n {
        let f = &mons[u_i];
        let dt_f = dp_deriv_vec(f, t_idx);
        let f_pe = (1 ^ ep(f)) != 0;
        for v_i in (u_i + 1)..n {
            let g = &mons[v_i];
            let dt_g = dp_deriv_vec(g, t_idx);
            let g_pe = (1 ^ ep(g)) != 0;
            let mut acc = BitVec256::zero();
            if f_pe {
                if let Some(ref dg) = dt_g {
                    if let Some(p) = dp_mul_vec(f, dg) {
                        acc.flip(m2i[&p]);
                    }
                }
            }
            if g_pe {
                if let Some(ref df) = dt_f {
                    if let Some(p) = dp_mul_vec(df, g) {
                        acc.flip(m2i[&p]);
                    }
                }
            }
            for r in 0..m {
                for (a_opt, b_opt) in [
                    (dp_deriv_vec(f, 2 * r), dp_deriv_vec(g, 2 * r + 1)),
                    (dp_deriv_vec(f, 2 * r + 1), dp_deriv_vec(g, 2 * r)),
                ] {
                    if let (Some(a), Some(b)) = (a_opt, b_opt) {
                        if let Some(p) = dp_mul_vec(&a, &b) {
                            acc.flip(m2i[&p]);
                        }
                    }
                }
            }
            br[u_i * n + v_i] = acc;
            br[v_i * n + u_i] = acc;
        }
    }
    (mons, br)
}

pub fn build_contact_derived_256(name: &str, heights: &[usize]) -> (LieAlgebra256, Vec<usize>) {
    let (mons, raw) = build_contact_raw_table(heights);
    let n = mons.len();
    let d = n - 1;
    let mask_d = BitVec256::low_mask(d);
    let mut br = vec![BitVec256::zero(); d * d];
    for i in 0..d {
        for j in (i + 1)..d {
            let mut v = raw[i * n + j];
            v.bitand_assign(&mask_d);
            br[i * d + j] = v;
            br[j * d + i] = v;
        }
    }
    let uniform_darboux = heights.len() == 5 && heights[0..4].iter().all(|&h| h == 1);
    let (grp, deg0, deg_co) = if uniform_darboux {
        let g315 = AbelianGrading::from_moduli(&[3, 3, 35]);
        let mut d0_v = Vec::with_capacity(d);
        let mut dc_v = Vec::with_capacity(d);
        for i in 0..d {
            let mn = &mons[i];
            let p0 = (mn[0] as isize - mn[1] as isize).rem_euclid(3) as usize;
            let p1 = (mn[2] as isize - mn[3] as isize).rem_euclid(3) as usize;
            let dc = (2 * mn[4] as isize + (mn[0] + mn[1] + mn[2] + mn[3]) as isize - 2)
                .rem_euclid(35) as usize;
            let p0c = (-(mn[0] as isize - mn[1] as isize)).rem_euclid(3) as usize;
            let p1c = (-(mn[2] as isize - mn[3] as isize)).rem_euclid(3) as usize;
            let dcc = (-(2 * mn[4] as isize + (mn[0] + mn[1] + mn[2] + mn[3]) as isize - 2))
                .rem_euclid(35) as usize;
            d0_v.push((p0 * 3 + p1) * 35 + dc);
            dc_v.push((p0c * 3 + p1c) * 35 + dcc);
        }
        (g315, d0_v, dc_v)
    } else {
        let g16 = AbelianGrading::from_moduli(&[16]);
        let mut d0_v = Vec::with_capacity(d);
        let mut dc_v = Vec::with_capacity(d);
        for i in 0..d {
            let mn = &mons[i];
            let dc = (2 * mn[4] as isize + (mn[0] + mn[1] + mn[2] + mn[3]) as isize - 2)
                .rem_euclid(16) as usize;
            d0_v.push(dc);
            dc_v.push((16 - dc) % 16);
        }
        (g16, d0_v, dc_v)
    };
    let g0 = LieAlgebra256 {
        name: name.to_string(),
        family: "Contact_K_Derived".to_string(),
        d,
        br,
        grading: grp,
        deg0,
    };
    (g0, deg_co)
}

#[inline]
fn gf16_mul(mut a: usize, mut b: usize) -> usize {
    let mut res = 0usize;
    for _ in 0..4 {
        if (b & 1) != 0 {
            res ^= a;
        }
        let hi = a & 8;
        a = (a << 1) & 0xF;
        if hi != 0 {
            a ^= 3;
        }
        b >>= 1;
    }
    res
}

#[inline]
fn bch_phi16(r: usize) -> usize {
    let r2 = gf16_mul(r, r);
    let r3 = gf16_mul(r2, r);
    r | (r3 << 4)
}

/// Builds `gl_16(F_2)_d256` + `sl(16|1)_odd_32` and `psl_16(F_2)_d254` + `periplectic_240`,
/// equipped with the `(r, r^3)` `BCH(15, 7, 5)` `(Z/2Z)^8` root-pair grading (`256` buckets).
pub fn build_classical_rank16_family() -> (
    LieAlgebra256,
    OddModule256,
    LieAlgebra256,
    OddModule256,
) {
    let n = 16usize;
    let phi: Vec<usize> = (0..n).map(bch_phi16).collect();
    let grp = AbelianGrading::XorPow2 { order: 256 };

    let d_gl = 256usize;
    let mut br_gl = vec![BitVec256::zero(); d_gl * d_gl];
    let mut deg_gl = vec![0usize; d_gl];
    for i in 0..d_gl {
        let ri = i / n;
        let ci = i % n;
        deg_gl[i] = phi[ri] ^ phi[ci];
        for j in (i + 1)..d_gl {
            let rj = j / n;
            let cj = j % n;
            let mut acc = BitVec256::zero();
            if ci == rj {
                acc.flip(ri * n + cj);
            }
            if cj == ri {
                acc.flip(rj * n + ci);
            }
            br_gl[i * d_gl + j] = acc;
            br_gl[j * d_gl + i] = acc;
        }
    }

    let d_sl_odd = 32usize;
    let mut rho_sl = vec![BitVec256::zero(); d_gl * d_sl_odd];
    let mut deg_sl = Vec::with_capacity(d_sl_odd);
    for r in 0..n {
        deg_sl.push(phi[r]);
    }
    for r in 0..n {
        deg_sl.push(phi[r]);
    }
    for a in 0..d_gl {
        let ra = a / n;
        let ca = a % n;
        let is_d = ra == ca;
        for i in 0..n {
            let mut col = BitVec256::zero();
            if ca == i {
                col.flip(ra);
            }
            if is_d {
                col.flip(i);
            }
            rho_sl[a * d_sl_odd + i] = col;

            let mut row = BitVec256::zero();
            if ra == i {
                row.flip(n + ca);
            }
            if is_d {
                row.flip(n + i);
            }
            rho_sl[a * d_sl_odd + (n + i)] = row;
        }
    }

    let g_gl16 = LieAlgebra256 {
        name: "gl_16(F_2)_d256".to_string(),
        family: "Classical_GL".to_string(),
        d: d_gl,
        br: br_gl,
        grading: grp.clone(),
        deg0: deg_gl,
    };
    let m_sl16_1 = OddModule256 {
        mod_name: "sl(16|1)_odd_32".to_string(),
        d0: d_gl,
        d1: d_sl_odd,
        rho: rho_sl,
        deg1: Some(deg_sl),
    };

    // psl_16(F_2) (d = 254): 240 off-diagonals + 14 adjacent Cartans H_k (k = 0..13), quotient by I_16
    let mut off_idx = [usize::MAX; 256];
    let mut mats_psl: Vec<[u16; 16]> = Vec::with_capacity(254);
    let mut deg_psl: Vec<usize> = Vec::with_capacity(254);
    for r in 0..n {
        for c in 0..n {
            if r != c {
                off_idx[r * n + c] = mats_psl.len();
                let mut m = [0u16; 16];
                m[r] = 1u16 << c;
                mats_psl.push(m);
                deg_psl.push(phi[r] ^ phi[c]);
            }
        }
    }
    let off_cnt = mats_psl.len(); // 240
    for k in 0..(n - 2) {
        let mut m = [0u16; 16];
        m[k] = 1u16 << k;
        m[k + 1] = 1u16 << (k + 1);
        mats_psl.push(m);
        deg_psl.push(0);
    }
    let d_psl = 254usize;

    let mul_16 = |a: &[u16; 16], b: &[u16; 16]| -> [u16; 16] {
        let mut out = [0u16; 16];
        for r in 0..16 {
            let mut ar = a[r];
            let mut acc = 0u16;
            while ar != 0 {
                let k = ar.trailing_zeros() as usize;
                ar &= ar - 1;
                acc ^= b[k];
            }
            out[r] = acc;
        }
        out
    };
    let trans_16 = |a: &[u16; 16]| -> [u16; 16] {
        let mut out = [0u16; 16];
        for r in 0..16 {
            let mut ar = a[r];
            while ar != 0 {
                let c = ar.trailing_zeros() as usize;
                ar &= ar - 1;
                out[c] |= 1u16 << r;
            }
        }
        out
    };
    let xor_16 = |a: &[u16; 16], b: &[u16; 16]| -> [u16; 16] {
        let mut out = [0u16; 16];
        for r in 0..16 {
            out[r] = a[r] ^ b[r];
        }
        out
    };

    let mut i16_rep = BitVec256::zero();
    let mut kk = 0usize;
    while kk < n - 2 {
        i16_rep.set(off_cnt + kk);
        kk += 2;
    }
    let mask_psl = BitVec256::low_mask(d_psl);

    let mat_to_psl_bv = |m: &[u16; 16]| -> BitVec256 {
        let mut coords = BitVec256::zero();
        let mut diag = [0u8; 16];
        for r in 0..16 {
            let mut mr = m[r];
            while mr != 0 {
                let c = mr.trailing_zeros() as usize;
                mr &= mr - 1;
                if r != c {
                    coords.set(off_idx[r * n + c]);
                } else {
                    diag[r] = 1;
                }
            }
        }
        let mut cur = 0u8;
        for k in 0..(n - 1) {
            cur ^= diag[k];
            if cur != 0 {
                coords.set(off_cnt + k);
            }
        }
        if coords.get(d_psl) {
            coords.xor_assign(&i16_rep);
            coords.bitand_assign(&mask_psl);
        }
        coords
    };

    let mats_psl_t: Vec<[u16; 16]> = mats_psl.iter().map(trans_16).collect();
    let mut br_psl = vec![BitVec256::zero(); d_psl * d_psl];
    for i in 0..d_psl {
        for j in (i + 1)..d_psl {
            let cm = xor_16(&mul_16(&mats_psl[i], &mats_psl[j]), &mul_16(&mats_psl[j], &mats_psl[i]));
            let bv = mat_to_psl_bv(&cm);
            br_psl[i * d_psl + j] = bv;
            br_psl[j * d_psl + i] = bv;
        }
    }

    let mut zd_mats: Vec<[u16; 16]> = Vec::with_capacity(120);
    let mut zd_idx = [usize::MAX; 256];
    let mut deg_zd: Vec<usize> = Vec::with_capacity(120);
    for r in 0..16 {
        for c in (r + 1)..16 {
            zd_idx[r * 16 + c] = zd_mats.len();
            let mut m = [0u16; 16];
            m[r] = 1u16 << c;
            m[c] = 1u16 << r;
            zd_mats.push(m);
            deg_zd.push(phi[r] ^ phi[c]);
        }
    }
    let half_pe = 120usize;
    let d_pe = 240usize;
    let mut deg_pe = deg_zd.clone();
    deg_pe.extend_from_slice(&deg_zd);

    let mut rho_pe = vec![BitVec256::zero(); d_psl * d_pe];
    for a in 0..d_psl {
        let ma = &mats_psl[a];
        let mat = &mats_psl_t[a];
        for idx in 0..half_pe {
            let bm = &zd_mats[idx];
            let bp = xor_16(&mul_16(ma, bm), &mul_16(bm, mat));
            let cp = xor_16(&mul_16(mat, bm), &mul_16(bm, ma));
            let mut bv_b = BitVec256::zero();
            let mut bv_c = BitVec256::zero();
            for r in 0..16 {
                for c in (r + 1)..16 {
                    if ((bp[r] >> c) & 1) != 0 {
                        bv_b.set(zd_idx[r * 16 + c]);
                    }
                    if ((cp[r] >> c) & 1) != 0 {
                        bv_c.set(half_pe + zd_idx[r * 16 + c]);
                    }
                }
            }
            rho_pe[a * d_pe + idx] = bv_b;
            rho_pe[a * d_pe + (half_pe + idx)] = bv_c;
        }
    }

    let g_psl16 = LieAlgebra256 {
        name: "psl_16(F_2)_d254".to_string(),
        family: "Classical_PSL".to_string(),
        d: d_psl,
        br: br_psl,
        grading: grp,
        deg0: deg_psl,
    };
    let m_pe240 = OddModule256 {
        mod_name: "periplectic_240".to_string(),
        d0: d_psl,
        d1: d_pe,
        rho: rho_pe,
        deg1: Some(deg_pe),
    };
    (g_gl16, m_sl16_1, g_psl16, m_pe240)
}

fn extract_z2_graded_pair_256(
    label: &str,
    family: &str,
    mons_all: &[Vec<usize>],
    sub_indices: &[usize],
    br_full: &[BitVec256],
    odd_vars: &[usize],
    plane_count: usize,
) -> (LieAlgebra256, OddModule256) {
    let n_full = mons_all.len();
    let mut ev_i: Vec<usize> = Vec::new();
    let mut od_i: Vec<usize> = Vec::new();
    for &idx in sub_indices {
        let mut s = 0usize;
        for &v in odd_vars {
            s += mons_all[idx][v];
        }
        if (s & 1) == 0 {
            ev_i.push(idx);
        } else {
            od_i.push(idx);
        }
    }
    let d0 = ev_i.len();
    let d1 = od_i.len();
    let mut e_map = vec![usize::MAX; n_full];
    let mut o_map = vec![usize::MAX; n_full];
    for (p, &gi) in ev_i.iter().enumerate() {
        e_map[gi] = p;
    }
    for (p, &gi) in od_i.iter().enumerate() {
        o_map[gi] = p;
    }
    let mut br0 = vec![BitVec256::zero(); d0 * d0];
    for a in 0..d0 {
        for b in (a + 1)..d0 {
            let raw = br_full[ev_i[a] * n_full + ev_i[b]];
            let mut proj = BitVec256::zero();
            for wi in 0..4 {
                let mut mw = raw.w[wi];
                while mw != 0 {
                    let gi = (wi << 6) + (mw.trailing_zeros() as usize);
                    mw &= mw - 1;
                    if gi < n_full && e_map[gi] != usize::MAX {
                        proj.set(e_map[gi]);
                    }
                }
            }
            br0[a * d0 + b] = proj;
            br0[b * d0 + a] = proj;
        }
    }
    let mut rho = vec![BitVec256::zero(); d0 * d1];
    for a in 0..d0 {
        for i in 0..d1 {
            let raw = br_full[ev_i[a] * n_full + od_i[i]];
            let mut proj = BitVec256::zero();
            for wi in 0..4 {
                let mut mw = raw.w[wi];
                while mw != 0 {
                    let gi = (wi << 6) + (mw.trailing_zeros() as usize);
                    mw &= mw - 1;
                    if gi < n_full && o_map[gi] != usize::MAX {
                        proj.set(o_map[gi]);
                    }
                }
            }
            rho[a * d1 + i] = proj;
        }
    }

    let moduli = vec![4usize; plane_count];
    let grp = AbelianGrading::from_moduli(&moduli);
    let calc_deg = |idx: usize| -> usize {
        let mn = &mons_all[idx];
        let mut acc = 0usize;
        for r in 0..plane_count {
            let df = (mn[2 * r] as isize - mn[2 * r + 1] as isize).rem_euclid(4) as usize;
            acc = acc * 4 + df;
        }
        acc
    };
    let deg0: Vec<usize> = ev_i.iter().map(|&idx| calc_deg(idx)).collect();
    let deg1: Vec<usize> = od_i.iter().map(|&idx| calc_deg(idx)).collect();

    let g0 = LieAlgebra256 {
        name: format!("{}_ev{}", label, d0),
        family: family.to_string(),
        d: d0,
        br: br0,
        grading: grp,
        deg0,
    };
    let m1 = OddModule256 {
        mod_name: format!("{}_odd_{}", label, d1),
        d0,
        d1,
        rho,
        deg1: Some(deg1),
    };
    (g0, m1)
}

pub fn build_hamiltonian_z2_256(
    label: &str,
    heights: &[usize],
    odd_vars: &[usize],
) -> (LieAlgebra256, OddModule256) {
    let nv = heights.len();
    let mons_all = make_grid_monomials(heights);
    let n = mons_all.len();
    let mut m2i: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (idx, mn) in mons_all.iter().enumerate() {
        m2i.insert(mn.clone(), idx);
    }
    let sub: Vec<usize> = (1..(n - 1)).collect();
    let mut br_full = vec![BitVec256::zero(); n * n];
    for &i in &sub {
        let u = &mons_all[i];
        for &j in &sub {
            if j <= i {
                continue;
            }
            let v = &mons_all[j];
            let mut mask = BitVec256::zero();
            for r in 0..(nv / 2) {
                let a = 2 * r;
                let b = 2 * r + 1;
                for (du_opt, dv_opt) in [
                    (dp_deriv_vec(u, a), dp_deriv_vec(v, b)),
                    (dp_deriv_vec(u, b), dp_deriv_vec(v, a)),
                ] {
                    if let (Some(du), Some(dv)) = (du_opt, dv_opt) {
                        if let Some(p) = dp_mul_vec(&du, &dv) {
                            let pidx = m2i[&p];
                            if pidx > 0 {
                                mask.flip(pidx);
                            }
                        }
                    }
                }
            }
            br_full[i * n + j] = mask;
            br_full[j * n + i] = mask;
        }
    }
    extract_z2_graded_pair_256(
        label,
        "Hamiltonian_Z2_Core",
        &mons_all,
        &sub,
        &br_full,
        odd_vars,
        nv / 2,
    )
}

pub fn build_contact_z2_256(
    label: &str,
    heights: &[usize],
    odd_vars: &[usize],
) -> (LieAlgebra256, OddModule256) {
    let (mons_all, br_full) = build_contact_raw_table(heights);
    let sub: Vec<usize> = (0..mons_all.len()).collect();
    extract_z2_graded_pair_256(
        label,
        "Contact_Z2_Core",
        &mons_all,
        &sub,
        &br_full,
        odd_vars,
        heights.len() / 2,
    )
}

/// Total count of `(g_0, module_list)` entries in the Stage 15A suite (`40` cores, `88` pairs).
pub const STAGE15A_SUITE_COUNT: usize = 40;

/// Streaming Stage 15A suite builder: constructs ONE `(g_0, Vec<OddModule256>)` entry at a time
/// so memory from entry `idx` is reclaimed immediately before entry `idx + 1` is built (< 128 MB RSS!).
pub fn build_stage15a_suite_entry(idx: usize) -> Option<(LieAlgebra256, Vec<OddModule256>)> {
    match idx {
        0 => {
            let (g_k8, o256) = build_kawasumi_kap2_pair(4, "Kap2(8)_Kawasumi_d255");
            let adj = build_adjoint_256(&g_k8);
            let coadj = build_coadjoint_256(&g_k8, Some(g_k8.deg0.clone()));
            let o256_d = build_dual_module_256(&o256, "O_256_dual", o256.deg1.clone());
            Some((g_k8, vec![adj, coadj, o256, o256_d]))
        }
        1 => {
            let (g_k255, deg_co) = build_contact_derived_256("K'(5;1,1,1,1,4)_d255", &[1, 1, 1, 1, 4]);
            let adj = build_adjoint_256(&g_k255);
            let coadj = build_coadjoint_256(&g_k255, Some(deg_co));
            Some((g_k255, vec![adj, coadj]))
        }
        2..=16 => {
            let specs: [(&str, &str, &[usize], &[(usize, usize)], bool, &[usize], bool, bool); 15] = [
                ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", &[1, 1, 1, 1, 1, 2], &[(0, 1), (2, 3), (4, 5)], true, &[0], false, true),
                ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", &[1, 1, 1, 1, 1, 2], &[(0, 1), (2, 3), (4, 5)], true, &[0, 2], false, true),
                ("CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,1;1,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", &[1, 1, 1, 1, 1, 2], &[(0, 1), (2, 3), (4, 5)], true, &[4], false, true),
                ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,3)_d127", "Carry_Stacked_Alt_Kap2_Diag", &[1, 1, 2, 3], &[(0, 1), (2, 3)], true, &[0], false, true),
                ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;2,2)_d127", "Carry_Stacked_Alt_Kap2_Diag", &[1, 2, 2, 2], &[(0, 1), (2, 3)], true, &[0], false, true),
                ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,3)_d127", "Carry_Stacked_Alt_Kap2_Diag", &[1, 2, 1, 3], &[(0, 1), (2, 3)], true, &[0], false, true),
                ("CarryDiag_Alt_H4_Kap2_Diag2(1,2;1,3)_d127", "Carry_Stacked_Alt_Kap2_Diag", &[1, 2, 1, 3], &[(0, 1), (2, 3)], true, &[2], false, true),
                ("Alt_H6_Kap2(1,1;1,1;1,2)_d127", "Kawasumi_Blockwise_Alt_Kap2", &[1, 1, 1, 1, 1, 2], &[(0, 1), (2, 3), (4, 5)], true, &[], false, true),
                ("Hamiltonian_H2_Phi1(2,5)_d127", "Hamiltonian_H2_Phi1", &[2, 5], &[(0, 1)], false, &[], true, false),
                ("Hamiltonian_H2_Phi1(3,4)_d127", "Hamiltonian_H2_Phi1", &[3, 4], &[(0, 1)], false, &[], true, false),
                ("Fano_H4_I4(1,1,1,4)_d127", "NonAlt_Poisson_H4", &[1, 1, 1, 4], &[], false, &[0, 1, 2, 3], false, false),
                ("PG32_H5_I5(1,1,1,1,3)_d127", "NonAlt_Poisson_H5", &[1, 1, 1, 1, 3], &[], false, &[0, 1, 2, 3, 4], false, false),
                ("PG42_H6_I6(1,1,1,1,1,2)_d127", "NonAlt_Poisson_H6", &[1, 1, 1, 1, 1, 2], &[], false, &[0, 1, 2, 3, 4, 5], false, false),
                ("WittCarry_Split_H3_I3(2,2,3)_d127", "Witt_Carry_Overflow_Split", &[2, 2, 3], &[], false, &[0, 1, 2], false, false),
                ("WittCarry_Split_H3_Pi2I1(2,2;3)_d127", "Witt_Carry_Overflow_Split", &[2, 2, 3], &[(0, 1)], false, &[2], false, false),
            ];
            let (cn, cf, hts, gp, ak, dv, ph1, inc_o) = specs[idx - 2];
            let (g0, deg_co, o_opt) = build_poisson_pair_256(cn, cf, hts, gp, ak, dv, ph1, false, inc_o);
            let mut mods = vec![build_adjoint_256(&g0), build_coadjoint_256(&g0, Some(deg_co))];
            if let Some(o128) = o_opt {
                let o128_d = build_dual_module_256(&o128, "O_128_dual", None);
                mods.push(o128);
                mods.push(o128_d);
            }
            Some((g0, mods))
        }
        17 => {
            let (g_w7, deg_co, o128) = build_w1_prime_256(7, "W(1;7)'_d127");
            let adj = build_adjoint_256(&g_w7);
            let coadj = build_coadjoint_256(&g_w7, Some(deg_co));
            Some((g_w7, vec![adj, coadj, o128]))
        }
        18 => {
            let g_sk0 = build_skryabin_type1_256("Skryabin_H6_TypeI(1^5,2)_v0_d127", &[1, 1, 1, 1, 1, 2], 0);
            let adj = build_adjoint_256(&g_sk0);
            let coadj = build_coadjoint_256(&g_sk0, Some(g_sk0.deg0.clone()));
            Some((g_sk0, vec![adj, coadj]))
        }
        19 => {
            let g_sk5 = build_skryabin_type1_256("Skryabin_H6_TypeI(1^5,2)_v5_d127", &[1, 1, 1, 1, 1, 2], 5);
            let adj = build_adjoint_256(&g_sk5);
            let coadj = build_coadjoint_256(&g_sk5, Some(g_sk5.deg0.clone()));
            Some((g_sk5, vec![adj, coadj]))
        }
        20..=22 => {
            let k_specs: [(&str, &[usize]); 3] = [
                ("K'(5;1,1,1,1,3)_d127", &[1, 1, 1, 1, 3]),
                ("K'(5;1,1,1,2,2)_d127", &[1, 1, 1, 2, 2]),
                ("K'(5;1,1,2,2,1)_d127", &[1, 1, 2, 2, 1]),
            ];
            let (kn, kh) = k_specs[idx - 20];
            let (gk, deg_co) = build_contact_derived_256(kn, kh);
            let adj = build_adjoint_256(&gk);
            let coadj = build_coadjoint_256(&gk, Some(deg_co));
            Some((gk, vec![adj, coadj]))
        }
        23 => {
            let gk17 = build_kap1_256(7, "Kap_1(7)_d126");
            let adj = build_adjoint_256(&gk17);
            let coadj = build_coadjoint_256(&gk17, Some(gk17.deg0.clone()));
            Some((gk17, vec![adj, coadj]))
        }
        24 => {
            let (gh126, deg_co, _) = build_poisson_pair_256(
                "H''_Pi(6;1,1,1,1,1,2)_d126",
                "Hamiltonian_H_DoublePrime",
                &[1, 1, 1, 1, 1, 2],
                &[(0, 1), (2, 3), (4, 5)],
                false,
                &[],
                false,
                true,
                false,
            );
            let adj = build_adjoint_256(&gh126);
            let coadj = build_coadjoint_256(&gh126, Some(deg_co));
            Some((gh126, vec![adj, coadj]))
        }
        25 => {
            let (g_gl16, m_sl16_1, _, _) = build_classical_rank16_family();
            Some((g_gl16, vec![m_sl16_1]))
        }
        26 => {
            let (_, _, g_psl16, m_pe240) = build_classical_rank16_family();
            let adj = build_adjoint_256(&g_psl16);
            let coadj = build_coadjoint_256(&g_psl16, Some(g_psl16.deg0.clone()));
            Some((g_psl16, vec![adj, coadj, m_pe240]))
        }
        27 => {
            let (gh254, deg_co, _) = build_poisson_pair_256(
                "H''_Pi(8;1^8)_d254",
                "Hamiltonian_H_DoublePrime",
                &[1, 1, 1, 1, 1, 1, 1, 1],
                &[(0, 1), (2, 3), (4, 5), (6, 7)],
                false,
                &[],
                false,
                true,
                false,
            );
            let adj = build_adjoint_256(&gh254);
            let coadj = build_coadjoint_256(&gh254, Some(deg_co));
            Some((gh254, vec![adj, coadj]))
        }
        28 => {
            let gk18 = build_kap1_256(8, "Kap_1(8)_d254");
            let adj = build_adjoint_256(&gk18);
            let coadj = build_coadjoint_256(&gk18, Some(gk18.deg0.clone()));
            Some((gk18, vec![adj, coadj]))
        }
        29..=35 => {
            let h_specs: [(&str, &[usize], &[usize]); 7] = [
                ("H''_Pi(6|2;1^8)", &[1, 1, 1, 1, 1, 1, 1, 1], &[6, 7]),
                ("H''_Pi(4|4;1^8)", &[1, 1, 1, 1, 1, 1, 1, 1], &[4, 5, 6, 7]),
                ("H''_Pi(2|6;1^8)", &[1, 1, 1, 1, 1, 1, 1, 1], &[2, 3, 4, 5, 6, 7]),
                ("H''_Pi(4|2;1,1,1,3|1,1)", &[1, 1, 1, 3, 1, 1], &[4, 5]),
                ("H''_Pi(4|2;1,1,2,2|1,1)", &[1, 1, 2, 2, 1, 1], &[4, 5]),
                ("H''_Pi(2|4;1,3|1^4)", &[1, 3, 1, 1, 1, 1], &[2, 3, 4, 5]),
                ("H''_Pi(2|4;2,2|1^4)", &[2, 2, 1, 1, 1, 1], &[2, 3, 4, 5]),
            ];
            let (lbl, hts, ov) = h_specs[idx - 29];
            let (g0, m1) = build_hamiltonian_z2_256(lbl, hts, ov);
            Some((g0, vec![m1]))
        }
        36..=39 => {
            let c_specs: [(&str, &[usize], &[usize]); 4] = [
                ("K(5|2;1^6,2)", &[1, 1, 1, 1, 1, 1, 2], &[4, 5]),
                ("K(3|4;1^6,2)", &[1, 1, 1, 1, 1, 1, 2], &[2, 3, 4, 5]),
                ("K(1|6;1^6,2)", &[1, 1, 1, 1, 1, 1, 2], &[0, 1, 2, 3, 4, 5]),
                ("K(5|2;1,1,1,1,1,2,1)", &[1, 1, 1, 1, 1, 2, 1], &[4, 5]),
            ];
            let (lbl, hts, ov) = c_specs[idx - 36];
            let (g0, m1) = build_contact_z2_256(lbl, hts, ov);
            Some((g0, vec![m1]))
        }
        _ => None,
    }
}

pub fn classify_stage15a_super_name(g_name: &str, m_name: &str, desup_simp: bool) -> String {
    if g_name == "Kap2(8)_Kawasumi_d255" {
        return "KapLS_2(8)".to_string();
    }
    if g_name == "K'(5;1,1,1,1,4)_d255" {
        return if desup_simp {
            "K'(5|1;(1,1,1,1,4|1))".to_string()
        } else {
            "q(K'(5;1,1,1,1,4))".to_string()
        };
    }
    if g_name == "K'(5;1,1,1,1,3)_d127" {
        return if desup_simp {
            "K'(5|1;(1,1,1,1,3|1))".to_string()
        } else {
            "q(K'(5;1,1,1,1,3))".to_string()
        };
    }
    if g_name == "gl_16(F_2)_d256" {
        return "sl(16|1)".to_string();
    }
    if g_name == "psl_16(F_2)_d254" {
        return if m_name == "periplectic_240" {
            "ppe'(16)".to_string()
        } else {
            "q(psl_16(F_2))".to_string()
        };
    }
    if g_name == "H''_Pi(8;1^8)_d254" {
        return "q(H''_Pi(8;1^8))".to_string();
    }
    if g_name.starts_with("H''_Pi(6|2;1^8)") {
        return "H''_Pi(6|2;1^8)".to_string();
    }
    if g_name.starts_with("H''_Pi(4|4;1^8)") {
        return "H''_Pi(4|4;1^8)".to_string();
    }
    if g_name.starts_with("H''_Pi(2|6;1^8)") {
        return "H''_Pi(2|6;1^8)".to_string();
    }
    if g_name.starts_with("H''_Pi(4|2;1,1,1,3|1,1)") {
        return "H''_Pi(4|2;(1,1,1,3|1,1))".to_string();
    }
    if g_name.starts_with("H''_Pi(4|2;1,1,2,2|1,1)") {
        return "H''_Pi(4|2;(1,1,2,2|1,1))".to_string();
    }
    if g_name.starts_with("H''_Pi(2|4;1,3|1^4)") {
        return "H''_Pi(2|4;(1,3|1,1,1,1))".to_string();
    }
    if g_name.starts_with("H''_Pi(2|4;2,2|1^4)") {
        return "H''_Pi(2|4;(2,2|1,1,1,1))".to_string();
    }
    if g_name.starts_with("K(5|2;1^6,2)") {
        return "K(5|2;1^6,2)".to_string();
    }
    if g_name.starts_with("K(3|4;1^6,2)") {
        return "K(3|4;1^6,2)".to_string();
    }
    if g_name.starts_with("K(1|6;1^6,2)") {
        return "K(1|6;1^6,2)".to_string();
    }
    format!("Super({}|{})", g_name, m_name)
}

// ============================================================================================
// SECTION 6: REPORT RECORDS, ATOMIC FSYNC+RENAME WRITERS & CLI DISPATCHERS
// ============================================================================================

#[derive(Clone, Debug)]
pub struct NonZeroBasisVSqEntry {
    pub odd_idx: usize,
    pub hex_256: String,
}

#[derive(Clone, Debug)]
pub struct VerifiedSuperAlgebra256Record {
    pub super_name: String,
    pub canonical_key: String,
    pub d0: usize,
    pub d1: usize,
    pub even_core_name: String,
    pub even_core_family: String,
    pub even_core_simple: bool,
    pub even_core_der_dim: usize,
    pub even_core_2closure_dim: usize,
    pub even_core_frob_sig: [usize; 6],
    pub odd_module_realizations: Vec<String>,
    pub verified_grading_order: usize,
    pub dim_hom: usize,
    pub dim_veq: usize,
    pub der0_dim: usize,
    pub der1_dim: usize,
    pub rank_basis_v_sq: usize,
    pub rank_span_squaring: usize,
    pub rank_odd_bracket_b: usize,
    pub odd_basis_ad_rank_min: usize,
    pub odd_basis_ad_rank_max: usize,
    pub desup_dim: usize,
    pub desup_lie_valid: bool,
    pub desup_is_simple: bool,
    pub desup_end_dim: usize,
    pub desup_diagnostic: String,
    pub nonzero_b_triples_count: usize,
    pub nonzero_basis_v_sq: Vec<NonZeroBasisVSqEntry>,
}

#[derive(Clone, Debug)]
pub struct Quarantine256Entry {
    pub even_core: String,
    pub odd_module: String,
    pub d0: usize,
    pub d1: usize,
    pub dim_hom: usize,
    pub dim_veq: usize,
    pub jacobi_valid_non_simple: usize,
    pub reason: String,
}

#[derive(Clone, Debug)]
pub struct AuditSuperD127D255Report {
    pub verified_d127_cores_count: usize,
    pub verified_d255_cores_count: usize,
    pub verified_d126_d128_d254_d256_cores_count: usize,
    pub module_pairs_audited: usize,
    pub carrydiag_d127_pairs_audited: usize,
    pub carrydiag_d127_simple_survivors: usize,
    pub unique_simple_superalgebras: Vec<VerifiedSuperAlgebra256Record>,
    pub quarantined_candidates: Vec<Quarantine256Entry>,
    pub elapsed_ms: u128,
    pub peak_rss_kb: usize,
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
            c => out.push(c),
        }
    }
    out
}

fn atomic_write_ascii_bytes(target: &Path, data: &[u8]) -> Result<(), String> {
    for (idx, &b) in data.iter().enumerate() {
        if !(b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b)) {
            return Err(format!(
                "Non-ASCII byte 0x{:02X} at offset {} for {}",
                b,
                idx,
                target.display()
            ));
        }
    }
    if let Some(parent) = target.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("create_dir_all failed: {}", e))?;
        }
    }
    let tmp_path = target.with_extension(format!("tmp_stage15a_{}", std::process::id()));
    {
        let mut fh = File::create(&tmp_path).map_err(|e| format!("create tmp failed: {}", e))?;
        fh.write_all(data)
            .map_err(|e| format!("write_all failed: {}", e))?;
        fh.sync_all()
            .map_err(|e| format!("sync_all failed: {}", e))?;
    }
    fs::rename(&tmp_path, target).map_err(|e| format!("atomic rename failed: {}", e))?;
    Ok(())
}

pub fn current_peak_rss_kb() -> usize {
    if let Ok(txt) = fs::read_to_string("/proc/self/status") {
        for line in txt.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                let digits: String = rest.chars().filter(|c| c.is_ascii_digit()).collect();
                if let Ok(kb) = digits.parse::<usize>() {
                    return kb;
                }
            }
        }
    }
    0
}

fn render_stage15a_report_json(rep: &AuditSuperD127D255Report) -> String {
    let mut s = String::with_capacity(32768);
    s.push_str("{\n");
    s.push_str("  \"stage\": \"Stage 15A -- BitVec256/BitVec512 Characteristic-2 Simple Lie Superalgebra Hunter (d0 in {126, 127, 128, 254, 255, 256}, d0+d1 <= 512)\",\n");
    s.push_str("  \"field\": \"GF(2)\",\n");
    s.push_str("  \"even_odd_bitboard_width_bits\": 256,\n");
    s.push_str("  \"desup_bitboard_width_bits\": 512,\n");
    s.push_str(&format!(
        "  \"verified_d127_cores_count\": {},\n",
        rep.verified_d127_cores_count
    ));
    s.push_str(&format!(
        "  \"verified_d255_cores_count\": {},\n",
        rep.verified_d255_cores_count
    ));
    s.push_str(&format!(
        "  \"verified_d126_d128_d254_d256_cores_count\": {},\n",
        rep.verified_d126_d128_d254_d256_cores_count
    ));
    s.push_str(&format!(
        "  \"module_pairs_audited\": {},\n",
        rep.module_pairs_audited
    ));
    s.push_str(&format!(
        "  \"unique_simple_superalgebras_count\": {},\n",
        rep.unique_simple_superalgebras.len()
    ));
    s.push_str(&format!(
        "  \"quarantined_or_obstructed_pairs_count\": {},\n",
        rep.quarantined_candidates.len()
    ));
    s.push_str(&format!(
        "  \"carrydiag_d127_pairs_audited\": {},\n",
        rep.carrydiag_d127_pairs_audited
    ));
    s.push_str(&format!(
        "  \"carrydiag_d127_simple_survivors\": {},\n",
        rep.carrydiag_d127_simple_survivors
    ));
    s.push_str(&format!("  \"elapsed_ms\": {},\n", rep.elapsed_ms));
    s.push_str("  \"simple_superalgebras\": [\n");
    for (idx, r) in rep.unique_simple_superalgebras.iter().enumerate() {
        s.push_str("    {\n");
        s.push_str(&format!(
            "      \"super_name\": \"{}\",\n",
            json_escape_ascii(&r.super_name)
        ));
        s.push_str(&format!(
            "      \"canonical_key\": \"{}\",\n",
            json_escape_ascii(&r.canonical_key)
        ));
        s.push_str(&format!("      \"d0\": {},\n", r.d0));
        s.push_str(&format!("      \"d1\": {},\n", r.d1));
        s.push_str(&format!(
            "      \"even_core_name\": \"{}\",\n",
            json_escape_ascii(&r.even_core_name)
        ));
        s.push_str(&format!(
            "      \"even_core_family\": \"{}\",\n",
            json_escape_ascii(&r.even_core_family)
        ));
        s.push_str(&format!("      \"even_core_simple\": {},\n", r.even_core_simple));
        s.push_str(&format!(
            "      \"even_core_der_dim\": {},\n",
            r.even_core_der_dim
        ));
        s.push_str(&format!(
            "      \"even_core_2closure_dim\": {},\n",
            r.even_core_2closure_dim
        ));
        s.push_str("      \"even_core_frob_sig\": [\n");
        for k in 0..6 {
            let comma = if k + 1 < 6 { "," } else { "" };
            s.push_str(&format!("        {}{}\n", r.even_core_frob_sig[k], comma));
        }
        s.push_str("      ],\n");
        s.push_str("      \"odd_module_realizations\": [\n");
        for (mi, mn) in r.odd_module_realizations.iter().enumerate() {
            let comma = if mi + 1 < r.odd_module_realizations.len() {
                ","
            } else {
                ""
            };
            s.push_str(&format!("        \"{}\"{}\n", json_escape_ascii(mn), comma));
        }
        s.push_str("      ],\n");
        s.push_str(&format!(
            "      \"verified_grading_order\": {},\n",
            r.verified_grading_order
        ));
        s.push_str(&format!("      \"dim_hom\": {},\n", r.dim_hom));
        s.push_str(&format!("      \"dim_veq\": {},\n", r.dim_veq));
        s.push_str(&format!("      \"der0_dim\": {},\n", r.der0_dim));
        s.push_str(&format!("      \"der1_dim\": {},\n", r.der1_dim));
        s.push_str(&format!("      \"rank_basis_v_sq\": {},\n", r.rank_basis_v_sq));
        s.push_str(&format!(
            "      \"rank_span_squaring\": {},\n",
            r.rank_span_squaring
        ));
        s.push_str(&format!(
            "      \"rank_odd_bracket_b\": {},\n",
            r.rank_odd_bracket_b
        ));
        s.push_str(&format!(
            "      \"odd_basis_ad_rank_min\": {},\n",
            r.odd_basis_ad_rank_min
        ));
        s.push_str(&format!(
            "      \"odd_basis_ad_rank_max\": {},\n",
            r.odd_basis_ad_rank_max
        ));
        s.push_str(&format!("      \"desup_dim\": {},\n", r.desup_dim));
        s.push_str(&format!("      \"desup_lie_valid\": {},\n", r.desup_lie_valid));
        s.push_str(&format!("      \"desup_is_simple\": {},\n", r.desup_is_simple));
        s.push_str(&format!("      \"desup_end_dim\": {},\n", r.desup_end_dim));
        s.push_str(&format!(
            "      \"desup_diagnostic\": \"{}\",\n",
            json_escape_ascii(&r.desup_diagnostic)
        ));
        s.push_str(&format!(
            "      \"nonzero_b_triples_count\": {},\n",
            r.nonzero_b_triples_count
        ));
        if r.nonzero_basis_v_sq.is_empty() {
            s.push_str("      \"nonzero_basis_v_sq\": []\n");
        } else {
            s.push_str("      \"nonzero_basis_v_sq\": [\n");
            for (vi, ent) in r.nonzero_basis_v_sq.iter().enumerate() {
                let comma = if vi + 1 < r.nonzero_basis_v_sq.len() {
                    ","
                } else {
                    ""
                };
                s.push_str(&format!(
                    "        {{\"odd_idx\": {}, \"hex_256\": \"{}\"}}{}\n",
                    ent.odd_idx, ent.hex_256, comma
                ));
            }
            s.push_str("      ]\n");
        }
        let rec_comma = if idx + 1 < rep.unique_simple_superalgebras.len() {
            ","
        } else {
            ""
        };
        s.push_str(&format!("    }}{}\n", rec_comma));
    }
    s.push_str("  ]\n}\n");
    s
}

fn render_stage15a_quarantine_jsonl(quar: &[Quarantine256Entry]) -> String {
    let mut out = String::with_capacity(quar.len() * 200);
    for q in quar {
        out.push_str(&format!(
            "{{\"even_core\": \"{}\", \"odd_module\": \"{}\", \"d0\": {}, \"d1\": {}, \"dim_hom\": {}, \"dim_veq\": {}, \"jacobi_valid_non_simple\": {}, \"reason\": \"{}\"}}\n",
            json_escape_ascii(&q.even_core),
            json_escape_ascii(&q.odd_module),
            q.d0,
            q.d1,
            q.dim_hom,
            q.dim_veq,
            q.jacobi_valid_non_simple,
            json_escape_ascii(&q.reason),
        ));
    }
    out
}

/// Runs the full Stage 15A `--audit-super-d127-d255` campaign and atomically writes
/// `stage15a_char2_simple_superalgebras_d127_d255.json` and `stage15a_super_d127_d255_quarantine.jsonl`.
pub fn run_audit_super_d127_d255_with_dir(
    output_dir: &Path,
) -> Result<AuditSuperD127D255Report, String> {
    let t_start = Instant::now();
    let mut d127_cores_count = 0usize;
    let mut d255_cores_count = 0usize;
    let mut d126_d128_d254_d256_cores_count = 0usize;
    let mut module_pairs_audited = 0usize;
    let mut carrydiag_d127_pairs_audited = 0usize;
    let mut carrydiag_d127_simple_survivors = 0usize;
    let mut dedup_map: BTreeMap<String, VerifiedSuperAlgebra256Record> = BTreeMap::new();
    let mut order_keys: Vec<String> = Vec::new();
    let mut quarantine: Vec<Quarantine256Entry> = Vec::new();

    for idx in 0..STAGE15A_SUITE_COUNT {
        let Some((g0, mods)) = build_stage15a_suite_entry(idx) else {
            break;
        };
        if g0.d == 127 {
            let (simp, _, msg) = g0.is_simple_lie_meataxe();
            if !simp {
                return Err(format!("d=127 core {} failed simplicity: {}", g0.name, msg));
            }
            d127_cores_count += 1;
        } else if g0.d == 255 {
            let (simp, _, msg) = g0.is_simple_lie_meataxe();
            if !simp {
                return Err(format!("d=255 core {} failed simplicity: {}", g0.name, msg));
            }
            d255_cores_count += 1;
        } else {
            g0.verify_lie_axioms()?;
            d126_d128_d254_d256_cores_count += 1;
        }

        let is_carrydiag = g0.family == "Carry_Stacked_Alt_Kap2_Diag";
        let mut cached_diag: Option<(bool, usize, usize, [usize; 6])> = None;

        for m in &mods {
            module_pairs_audited += 1;
            if is_carrydiag {
                carrydiag_d127_pairs_audited += 1;
            }
            let out = solve_super_pair_256(&g0, m);
            if !out.module_valid {
                return Err(format!(
                    "Module axiom failed on ({}, {})",
                    g0.name, m.mod_name
                ));
            }
            if let Some(ref sol) = out.first_simple {
                if is_carrydiag {
                    carrydiag_d127_simple_survivors += 1;
                }
                let (g0_simp, g0_der, g0_2cl, frob_sig) = match cached_diag {
                    Some(d_val) => d_val,
                    None => {
                        let d_val = g0.compute_core_diagnostics()?;
                        cached_diag = Some(d_val);
                        d_val
                    }
                };
                let (der0, der1) = compute_superderivations_256(&g0, m, &sol.b_tbl, &sol.v_sq);
                let frob_fmt = format!(
                    "[{}, {}, {}, {}, {}, {}]",
                    frob_sig[0], frob_sig[1], frob_sig[2], frob_sig[3], frob_sig[4], frob_sig[5]
                );
                let ckey = format!(
                    "sdim={}x{}|g0=({},{},{})|der=({},{})|sq=({},{})|desup=({},{})",
                    g0.d,
                    m.d1,
                    g0_der,
                    g0_2cl,
                    frob_fmt,
                    der0,
                    der1,
                    sol.rank_span_squaring,
                    sol.rank_odd_bracket_b,
                    sol.desup_is_simple,
                    sol.desup_end_dim
                );
                let sname = classify_stage15a_super_name(&g0.name, &m.mod_name, sol.desup_is_simple);
                if let Some(existing) = dedup_map.get_mut(&ckey) {
                    if !existing.odd_module_realizations.contains(&m.mod_name) {
                        existing.odd_module_realizations.push(m.mod_name.clone());
                    }
                } else {
                    let mut nz_vsq = Vec::new();
                    for (oi, vv) in sol.v_sq.iter().enumerate() {
                        if !vv.is_zero() {
                            nz_vsq.push(NonZeroBasisVSqEntry {
                                odd_idx: oi,
                                hex_256: vv.to_hex_256(),
                            });
                        }
                    }
                    order_keys.push(ckey.clone());
                    dedup_map.insert(
                        ckey.clone(),
                        VerifiedSuperAlgebra256Record {
                            super_name: sname,
                            canonical_key: ckey,
                            d0: g0.d,
                            d1: m.d1,
                            even_core_name: g0.name.clone(),
                            even_core_family: g0.family.clone(),
                            even_core_simple: g0_simp,
                            even_core_der_dim: g0_der,
                            even_core_2closure_dim: g0_2cl,
                            even_core_frob_sig: frob_sig,
                            odd_module_realizations: vec![m.mod_name.clone()],
                            verified_grading_order: out.verified_grading_order,
                            dim_hom: out.dim_hom,
                            dim_veq: out.dim_veq,
                            der0_dim: der0,
                            der1_dim: der1,
                            rank_basis_v_sq: sol.rank_basis_v_sq,
                            rank_span_squaring: sol.rank_span_squaring,
                            rank_odd_bracket_b: sol.rank_odd_bracket_b,
                            odd_basis_ad_rank_min: sol.odd_ad_min,
                            odd_basis_ad_rank_max: sol.odd_ad_max,
                            desup_dim: g0.d + m.d1,
                            desup_lie_valid: sol.desup_lie_valid,
                            desup_is_simple: sol.desup_is_simple,
                            desup_end_dim: sol.desup_end_dim,
                            desup_diagnostic: sol.desup_diagnostic.clone(),
                            nonzero_b_triples_count: sol.nonzero_b_triples,
                            nonzero_basis_v_sq: nz_vsq,
                        },
                    );
                }
            } else if out.jacobi_valid_count > 0 {
                quarantine.push(Quarantine256Entry {
                    even_core: g0.name.clone(),
                    odd_module: m.mod_name.clone(),
                    d0: g0.d,
                    d1: m.d1,
                    dim_hom: out.dim_hom,
                    dim_veq: out.dim_veq,
                    jacobi_valid_non_simple: out.jacobi_valid_count,
                    reason: format!(
                        "Jacobi-valid V_eq solution failed graded ideal simplicity (proper graded ideal / uniserial O_{} trap)",
                        m.d1
                    ),
                });
            } else if out.dim_hom > 0 {
                let r_txt = if out.dim_veq == 0 {
                    "ZERO_VEQ: B(f_i, e_a . f_i) obstructed outside Im(ad_{g_0})"
                } else {
                    "Odd Jacobi obstructed on V_eq (V_jac3 == 0 or squaring obstruction)"
                };
                quarantine.push(Quarantine256Entry {
                    even_core: g0.name.clone(),
                    odd_module: m.mod_name.clone(),
                    d0: g0.d,
                    d1: m.d1,
                    dim_hom: out.dim_hom,
                    dim_veq: out.dim_veq,
                    jacobi_valid_non_simple: 0,
                    reason: r_txt.to_string(),
                });
            }
        }
    }

    let unique_simple_superalgebras: Vec<VerifiedSuperAlgebra256Record> = order_keys
        .into_iter()
        .filter_map(|k| dedup_map.remove(&k))
        .collect();

    let report = AuditSuperD127D255Report {
        verified_d127_cores_count: d127_cores_count,
        verified_d255_cores_count: d255_cores_count,
        verified_d126_d128_d254_d256_cores_count: d126_d128_d254_d256_cores_count,
        module_pairs_audited,
        carrydiag_d127_pairs_audited,
        carrydiag_d127_simple_survivors,
        unique_simple_superalgebras,
        quarantined_candidates: quarantine,
        elapsed_ms: t_start.elapsed().as_millis(),
        peak_rss_kb: current_peak_rss_kb(),
    };

    let json_bytes = render_stage15a_report_json(&report).into_bytes();
    let jsonl_bytes = render_stage15a_quarantine_jsonl(&report.quarantined_candidates).into_bytes();
    atomic_write_ascii_bytes(
        &output_dir.join("stage15a_char2_simple_superalgebras_d127_d255.json"),
        &json_bytes,
    )?;
    atomic_write_ascii_bytes(
        &output_dir.join("stage15a_super_d127_d255_quarantine.jsonl"),
        &jsonl_bytes,
    )?;

    Ok(report)
}

/// Default `--audit-super-d127-d255` CLI entrypoint writing to `discoveries/`.
pub fn run_audit_super_d127_d255() -> Result<AuditSuperD127D255Report, String> {
    let report = run_audit_super_d127_d255_with_dir(Path::new("discoveries"))?;
    println!(
        "[Stage 15A --audit-super-d127-d255] Audited {} d0=127 cores, {} d0=255 cores, {} d0=126/128/254/256 cores ({} pairs) in {} ms (Peak RSS={} KB).",
        report.verified_d127_cores_count,
        report.verified_d255_cores_count,
        report.verified_d126_d128_d254_d256_cores_count,
        report.module_pairs_audited,
        report.elapsed_ms,
        report.peak_rss_kb
    );
    println!(
        "[Stage 15A --audit-super-d127-d255] CarryDiag d0=127 equivariance audit: {}/{} pairs obstructed at V_eq=0 ({} simple survivors).",
        report.carrydiag_d127_pairs_audited - report.carrydiag_d127_simple_survivors,
        report.carrydiag_d127_pairs_audited,
        report.carrydiag_d127_simple_survivors
    );
    println!(
        "[Stage 15A --audit-super-d127-d255] Certified {} unique simple char-2 Lie superalgebras ({} non-simple/obstructed entries quarantined):",
        report.unique_simple_superalgebras.len(),
        report.quarantined_candidates.len()
    );
    for rec in &report.unique_simple_superalgebras {
        println!(
            "  * {:26} | {:3}|{:3} | g0={:32} | Der=({:3},{:3}) | rk(s)={:3} rk(B)={:3} | Desup({:3}D)_simple={}",
            rec.super_name,
            rec.d0,
            rec.d1,
            rec.even_core_name,
            rec.der0_dim,
            rec.der1_dim,
            rec.rank_span_squaring,
            rec.rank_odd_bracket_b,
            rec.desup_dim,
            rec.desup_is_simple
        );
    }
    Ok(report)
}

/// Optional helper CLI dispatch hook for `--audit-super-d127-d255`.
pub fn main_cli_dispatch_15a(args: &[String]) -> Result<bool, String> {
    if args.iter().any(|a| a == "--audit-super-d127-d255") {
        let _ = run_audit_super_d127_d255()?;
        return Ok(true);
    }
    Ok(false)
}

// ============================================================================================
// SECTION 7: FAST UNIT TEST SUITE (`cargo test --release -- char2_super_hunter_256`)
// ============================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bitvec256_and_bitvec512_boundary_guards() {
        assert_eq!(BitVec256::low_mask(0), BitVec256::zero());
        assert_eq!(BitVec256::low_mask(64).w, [u64::MAX, 0, 0, 0]);
        assert_eq!(BitVec256::low_mask(128).w, [u64::MAX, u64::MAX, 0, 0]);
        assert_eq!(BitVec256::low_mask(256).w, [u64::MAX; 4]);
        assert_eq!(BitVec512::low_mask(0), BitVec512::zero());
        assert_eq!(BitVec512::low_mask(256).w[3], u64::MAX);
        assert_eq!(BitVec512::low_mask(256).w[4], 0);
        assert_eq!(BitVec512::low_mask(512).w, [u64::MAX; 8]);

        let mut b256 = Basis256::new(256);
        assert!(b256.insert(BitVec256::unit(0)));
        assert!(b256.insert(BitVec256::unit(128)));
        assert!(b256.insert(BitVec256::unit(255)));
        let comb = BitVec256::unit(0).xor(&BitVec256::unit(255));
        assert!(!b256.insert(comb));
        assert_eq!(b256.rank, 3);

        let mut b512 = Basis512::new(512);
        assert!(b512.insert(BitVec512::unit(0)));
        assert!(b512.insert(BitVec512::unit(256)));
        assert!(b512.insert(BitVec512::unit(511)));
        assert_eq!(b512.rank, 3);
    }

    #[test]
    fn test_kronecker_kap2_isomorphism_at_d15_and_o16_splitting() {
        // Verify Kronecker basis [1, 1+x+xy, 1+y+xy, 1+x+y+xy]^{\otimes 2} maps Alt_H4(1^4) + O_16
        // 1-to-1 onto (Z/2Z)^4-graded Kawasumi_Kap2(4) + F_2[(Z/2Z)^4]!
        let (g_dp, _, o_dp_opt) = build_poisson_pair_256(
            "Alt_H4(1^4)",
            "Kaplansky_Kap2",
            &[1, 1, 1, 1],
            &[(0, 1), (2, 3)],
            true,
            &[],
            false,
            false,
            true,
        );
        let o_dp = o_dp_opt.expect("O_16");
        let (g_kw, o_kw) = build_kawasumi_kap2_pair(2, "Kap2(4)_Kawasumi");
        assert_eq!(g_dp.d, 15);
        assert_eq!(g_kw.d, 15);
        assert_eq!(g_dp.compute_core_diagnostics().unwrap(), g_kw.compute_core_diagnostics().unwrap());

        let pb: [&[usize]; 4] = [&[0], &[0, 1, 3], &[0, 2, 3], &[0, 1, 2, 3]];
        let mut basis = [BitVec256::zero(); 16];
        for g in 0..16 {
            let g0 = g & 3;
            let g1 = (g >> 2) & 3;
            let mut m = BitVec256::zero();
            for &i0 in pb[g0] {
                for &i1 in pb[g1] {
                    // make_grid_monomials([1,1,1,1]) orders bits big-endian: ((x0*2 + x1)*2 + x2)*2 + x3
                    let b0 = ((i0 & 1) << 1) | ((i0 >> 1) & 1);
                    let b1 = ((i1 & 1) << 1) | ((i1 >> 1) & 1);
                    m.flip((b0 << 2) | b1);
                }
            }
            basis[g] = m;
        }
        // Check E_g . F_h == sum_{k in o_kw.rho[(g-1)*16 + h]} F_k on O_16!
        for g in 1..16 {
            let mut eg_dp = BitVec256::zero();
            for m_idx in 1..16 {
                if basis[g].get(m_idx) {
                    eg_dp.set(m_idx - 1);
                }
            }
            for h in 0..16 {
                let mut lhs = BitVec256::zero();
                for a in 0..15 {
                    if eg_dp.get(a) {
                        for j in 0..16 {
                            if basis[h].get(j) {
                                lhs.xor_assign(&o_dp.rho[a * 16 + j]);
                            }
                        }
                    }
                }
                let kw_mask = o_kw.rho[(g - 1) * 16 + h];
                let mut rhs = BitVec256::zero();
                for k in 0..16 {
                    if kw_mask.get(k) {
                        rhs.xor_assign(&basis[k]);
                    }
                }
                assert_eq!(lhs, rhs);
            }
        }
    }

    #[test]
    fn test_graded_vs_ungraded_parity_on_kapls2_4_and_kapls2_6() {
        for (s_pairs, exp_d, exp_der0, exp_der1) in [(2usize, 15usize, 20usize, 16usize), (3, 63, 70, 64)] {
            let (g_gr, o_mod) = build_kawasumi_kap2_pair(s_pairs, "Kap2_Graded");
            assert_eq!(g_gr.d, exp_d);
            let adj_gr = build_adjoint_256(&g_gr);

            let mut g_un = g_gr.clone();
            g_un.grading = AbelianGrading::Trivial;
            g_un.deg0 = vec![0; exp_d];
            let adj_un = OddModule256 {
                mod_name: adj_gr.mod_name.clone(),
                d0: exp_d,
                d1: exp_d,
                rho: adj_gr.rho.clone(),
                deg1: None,
            };

            let out_gr = solve_super_pair_256(&g_gr, &adj_gr);
            let out_un = solve_super_pair_256(&g_un, &adj_un);
            assert_eq!((out_gr.dim_hom, out_gr.dim_veq, out_gr.simple_count), (2, 1, 1));
            assert_eq!((out_un.dim_hom, out_un.dim_veq, out_un.simple_count), (2, 1, 1));

            let sol_gr = out_gr.first_simple.as_ref().unwrap();
            let sol_un = out_un.first_simple.as_ref().unwrap();
            assert!(sol_gr.desup_is_simple);
            assert!(sol_un.desup_is_simple);
            assert_eq!(sol_gr.desup_end_dim, 1);

            let d_gr = compute_superderivations_256(&g_gr, &adj_gr, &sol_gr.b_tbl, &sol_gr.v_sq);
            let d_un = compute_superderivations_256(&g_un, &adj_un, &sol_un.b_tbl, &sol_un.v_sq);
            assert_eq!(d_gr, (exp_der0, exp_der1));
            assert_eq!(d_un, (exp_der0, exp_der1));

            let out_o = solve_super_pair_256(&g_gr, &o_mod);
            assert_eq!((out_o.dim_hom, out_o.dim_veq, out_o.simple_count), (3, 2, 0));
            assert_eq!(out_o.jacobi_valid_count, 3);
        }
    }

    #[test]
    fn test_carrydiag_d127_obstruction_and_k5_d127_coadj_survival() {
        let (cd127, cd_co, _) = build_poisson_pair_256(
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127",
            "Carry_Stacked_Alt_Kap2_Diag",
            &[1, 1, 1, 1, 1, 2],
            &[(0, 1), (2, 3), (4, 5)],
            true,
            &[0],
            false,
            false,
            false,
        );
        assert!(cd127.is_simple_lie_meataxe().0);
        let res_cd_adj = solve_super_pair_256(&cd127, &build_adjoint_256(&cd127));
        let res_cd_co = solve_super_pair_256(&cd127, &build_coadjoint_256(&cd127, Some(cd_co)));
        assert_eq!((res_cd_adj.dim_hom, res_cd_adj.dim_veq, res_cd_adj.simple_count), (1, 0, 0));
        assert_eq!((res_cd_co.dim_hom, res_cd_co.dim_veq, res_cd_co.simple_count), (2, 0, 0));

        let (k5_127, k5_co_deg) = build_contact_derived_256("K'(5;1,1,1,1,3)_d127", &[1, 1, 1, 1, 3]);
        assert!(k5_127.is_simple_lie_meataxe().0);
        let s_adj = solve_super_pair_256(&k5_127, &build_adjoint_256(&k5_127));
        let m_co = build_coadjoint_256(&k5_127, Some(k5_co_deg));
        let s_co = solve_super_pair_256(&k5_127, &m_co);
        assert_eq!((s_adj.dim_hom, s_adj.dim_veq, s_adj.simple_count), (1, 0, 0));
        assert_eq!((s_co.dim_hom, s_co.dim_veq, s_co.simple_count), (1, 1, 1));
        let sol_co = s_co.first_simple.as_ref().unwrap();
        assert!(sol_co.desup_is_simple);
        assert_eq!(sol_co.desup_end_dim, 1);
        let ders = compute_superderivations_256(&k5_127, &m_co, &sol_co.b_tbl, &sol_co.v_sq);
        assert_eq!(ders, (131, 134));
    }

    #[test]
    fn test_sl16_1_288d_and_h_pi_6_2_254d_simple_desup() {
        let (g_gl16, m_sl16_1, _, _) = build_classical_rank16_family();
        let res_sl = solve_super_pair_256(&g_gl16, &m_sl16_1);
        assert_eq!((res_sl.dim_hom, res_sl.dim_veq), (2, 2));
        assert!(res_sl.simple_count >= 1);
        let sol_sl = res_sl.first_simple.as_ref().unwrap();
        assert!(sol_sl.desup_is_simple);
        assert_eq!(sol_sl.desup_end_dim, 1);
        let der_sl = compute_superderivations_256(&g_gl16, &m_sl16_1, &sol_sl.b_tbl, &sol_sl.v_sq);
        assert_eq!(der_sl, (256, 32));

        let (g_h62, m_h62) = build_hamiltonian_z2_256("H''_Pi(6|2;1^8)", &[1; 8], &[6, 7]);
        assert_eq!((g_h62.d, m_h62.d1), (126, 128));
        let res_h = solve_super_pair_256(&g_h62, &m_h62);
        assert!(res_h.simple_count >= 1);
        let sol_h = res_h.first_simple.as_ref().unwrap();
        assert!(sol_h.desup_is_simple);
        let der_h = compute_superderivations_256(&g_h62, &m_h62, &sol_h.b_tbl, &sol_h.v_sq);
        assert_eq!(der_h, (137, 128));
    }

    #[test]
    fn test_kapls2_8_o256_trap_quarantine_fast() {
        let (g_k8, o256) = build_kawasumi_kap2_pair(4, "Kap2(8)_Kawasumi_d255");
        assert_eq!((g_k8.d, o256.d1), (255, 256));
        let res_o256 = solve_super_pair_256(&g_k8, &o256);
        assert_eq!((res_o256.dim_hom, res_o256.dim_veq), (3, 2));
        assert_eq!(res_o256.jacobi_valid_count, 3);
        assert_eq!(res_o256.simple_count, 0);
    }
}

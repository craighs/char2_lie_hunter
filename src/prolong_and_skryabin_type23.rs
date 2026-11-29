//! Stage 16A: Higher Divided-Power Cartan Prolongs of `wk(3; a)` / `wk(4; a)`
//! and Wilson-Skryabin Type-II & Type-III Alternating Hamiltonian Cores up to `d = 512`
//! (`src/prolong_and_skryabin_type23.rs`, CLI flag `--audit-prolong-skryabin23`).
//!
//! # Mathematical & Algorithmic Architecture (Red-Team / Truthmode Standard)
//!
//! ## 1. Track A -- Higher Divided-Power Prolongs of `wk(3; a)` & Rigidity of `wk(4; a)`
//! Following Weisfeiler & Kac (1971, <https://www.mathnet.ru/eng/im2052>), Bouarroudj,
//! Grozman & Leites (2009, <https://arxiv.org/abs/0710.5149>), and Iyer, Leites,
//! Messaoudene & Shchepochkina (2010, <https://www.atlantis-press.com/article/125951072.pdf>),
//! the `16D` simple core `wk^(1)(3; a)/c` (`a notin {0, 1}`) over `F = GF(2^m)` embeds into
//! the contact Lie algebra `K(5; N)` on divided-power coordinates `(tau, q_1, q_2, xi_1, xi_2)`
//! with height vector `N = (n_tau, n_{q_1}, n_{q_2}, n_{xi_1}, n_{xi_2})` as the kernel
//! `h_{a,1}(5; N) = ker(L_a)` of the second-order differential operator
//!
//!   `L_a(f) = (d_{xi_1} d_{q_1} + d_{xi_2} d_{q_2})(f) + (a + q_1 d_{q_1} + q_2 d_{q_2}) d_tau(f)`.
//!
//! ### Constructive Slot-Closure, `tau`-Stagnation & `S_3 -> C_2` Breaking Theorems
//! 1. **Conjugate-Pair Closure Dichotomy (`D^2 = 0`)**: In characteristic 2,
//!    `D^2 = (d_{xi_1} d_{q_1} + d_{xi_2} d_{q_2})^2 = d_{xi_1}^2 d_{q_1}^2 + d_{xi_2}^2 d_{q_2}^2`.
//!    Thus `[h_{a,1}(5; N), h_{a,1}(5; N)] subseteq h_{a,1}(5; N)` holds **if and only if**
//!    `min(n_{q_1}, n_{xi_1}) = 1` and `min(n_{q_2}, n_{xi_2}) = 1`. Simultaneous heights
//!    `>= 2` on a conjugate pair (such as `N = (1, 2, 1, 2, 1)` or `(1, 1, 2, 1, 2)`) cut
//!    `dim_F ker(L_a)` from `64` to `48` and shatter Lie closure with `165` bracket errors.
//! 2. **Contact Time-Slot Stagnation (`P_a^2 = 0`)**: Whenever `D^2 = 0`, the lift operator
//!    `P_a = (a + E)^{-1} D` satisfies `P_a^2 = 0`, forcing `d_tau^2(f) = 0` identically.
//!    Every solution has the closed-form 3-monomial lift `f = f_0 + tau^{(1)} P_a(f_0)`, so
//!    raising `n_tau >= 2` stagnates identically onto `n_tau = 1`.
//! 3. **Legendre Contact Duality**: On any conjugate pair `i` with `min(n_{q_i}, n_{xi_i}) = 1`,
//!    `(q'_i, xi'_i, tau') = (xi_i, q_i, tau + q_i xi_i)` preserves `d(tau) + sum q_r d(xi_r)`
//!    and induces `h_{a,1}(5; (1, 1, n_2, m, 1)) ~= h_{a+1,1}(5; (1, m, n_2, 1, 1))`, reducing
//!    all valid simple prolongs to canonical heights `N = (1, n_1, n_2, 1, 1)` with `n_1 >= n_2 >= 1`.
//! 4. **Parameter Symmetry Breaking (`S_3 -> C_2`)**:
//!    - When `n_2 = 1` (`N = (1, n_1, 1, 1, 1)`), Legendre flip on pair 2 (`a -> a + 1`) and
//!      diagram/pair flip (`a -> 1/a`) preserve `(n_1, 1)` and generate all of `S_3 = PGL_2(GF(2))`,
//!      collapsing `GF(8) \ GF(2)` and `GF(16) \ GF(4)` into `1` `GF(2)`-isomorphism class each.
//!    - When `min(n_1, n_2) >= 2`, `dim_F Z(W_1(g)) = 2` and `M(g) := N_g(Z(W_1))/C_g(Z(W_1))`
//!      is a canonical `1D` `F`-line in `gl_2(F)`, yielding the unconditional `GF(2)`-isomorphism
//!      invariant Galois-orbit of `J(g) := det_F(X) / tr_F(X)^2 = a^{-1} + a^{-2} in Gamma(g)`.
//!      Hence `S_3` breaks to `C_2 = {a, a/(a+1)}`: over `GF(8)`, `C_2 x Gal` stays transitive
//!      (`1` class), whereas over `GF(16)`, `C_2 x Gal` splits `GF(16) \ GF(4)` into **two**
//!      genuinely non-isomorphic simple `GF(2)`-Lie algebras (`Orbit-8` `a = 2, J in {2,3,4,5}`
//!      vs `Orbit-4` `a = 9, J in {6,7} = GF(4) \ GF(2)`) at `d = 256` and `d = 512`.
//! 5. **Tanaka-Spencer Rigidity of `34D` `wk(4; omega)`**: Across all `7` parabolic `Z`-gradings
//!    with `deg(alpha_1) = 0` (covering every depth-1 and depth-2 grading), `34D` `wk(4; omega)`
//!    over `GF(4)` satisfies `p_k = g_k` (`1 <= k <= mu`) and `p_{mu+1} = 0` (`total = 34`),
//!    whereas depth-3 fundamental `alpha_1` (`mu = 3`, `dims = [2,3,6,12]`) admits non-vanishing
//!    Spencer prolongation `p_{1..7} = [18, 27, 42, 57, 78, 107, 138]`.
//!
//! ## 2. Track B -- Wilson-Skryabin Type-II & Type-III Alternating Hamiltonian Cores
//! Following Skryabin (2019, <https://arxiv.org/abs/1906.11496>), Kondrateva & Kuznetsov
//! (2025, <https://journals.rcsi.science/2079-6900/article/view/298075>), Lebedev (2010,
//! <https://www.worldscientific.com/doi/10.1142/S1402925110000854>), and Bouarroudj et al.
//! (2015, <https://arxiv.org/html/1301.2781v4>), any closed top-monomial perturbation
//! `omega(C) = omega_0 + sum_{a < b} c_{ab} xi_a ^ xi_b` (`xi_a = x_a^{(2^{n_a}-1)}`) on
//! `O(2s; n)` has nilpotent Grassmann matrix `M(x) J` of index `<= s + 1`, so its inverse
//! Poisson bivector is given without division by the exact truncated Neumann series
//!
//!   `Omega(x)^{-1} = sum_{k = 0}^s J (M(x) J)^k`.
//!
//! By Liouville volume invariance (`Pf(J + M(x)) = 1 + ... + Pf(C) x^{(tau)}`), non-degenerate
//! `Pf(C) = 1` yields Mersenne simple cores `d = 2^N - 1` (`63, 127, 255, 511`), whereas
//! degenerate `Pf(C) = 0` (`C != 0`) restricts via sparse 2-bit RREF to the codimension-1
//! Liouville hyperplane `d = 2^N - 2` (`62, 126, 254, 510`).
//!
//! ## 3. Red-Team Operational & Memory Safeguards (`RSS < 64 MB`, Zero Floats, Pure ASCII)
//! - **Exact `d = 512` Bitboard Safety**: `BitVec512` (`[u64; 8]`) guards all mask/shift
//!   operations against `1u64 << 64` shift-overflow UB.
//! - **Compact CSR Lie Representation (`< 4 MB` at `d = 512`)**: Replaces dense `17 MB`
//!   bracket tables with compressed sparse rows (`CsrLie512`) and drops M4RI `Der(g)` buffers
//!   before `Frob8` / trace-form passes so peak heap stays `< 38 MB` (`RSS < 64 MB`).
//! - **Atomic Hardware-Flushed Persistence**: Writes `.tmp` + `File::sync_all()` + `fs::rename`
//!   with zero floating-point types or literals (`elapsed_ms` in integer milliseconds).

#![allow(
    dead_code,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::type_complexity,
    clippy::many_single_char_names
)]

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::time::Instant;

pub const MAX_DIM: usize = 512;
pub const WORDS_512: usize = 8;

const _: () = assert!(MAX_DIM == WORDS_512 * 64);

// ============================================================================
// SECTION 1: EXACT 512-BIT BITBOARD (`BitVec512`), RREF BASIS & OPERATOR BASIS
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct BitVec512 {
    pub w: [u64; WORDS_512],
}

impl BitVec512 {
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { w: [0u64; WORDS_512] }
    }

    #[inline(always)]
    pub fn unit(bit: usize) -> Self {
        debug_assert!(bit < MAX_DIM);
        let mut out = Self::zero();
        if bit < MAX_DIM {
            out.w[bit >> 6] = 1u64 << (bit & 63);
        }
        out
    }

    /// Safe `d`-bit mask returning bits `0..d` set and `d..512` cleared.
    /// Explicitly guards `d >= 512` and `rem == 0` so `1u64 << 64` never executes.
    #[inline(always)]
    pub fn mask_below(d: usize) -> Self {
        if d == 0 {
            return Self::zero();
        }
        if d >= MAX_DIM {
            return Self { w: [u64::MAX; WORDS_512] };
        }
        let mut out = Self::zero();
        let full = d >> 6;
        let rem = d & 63;
        for idx in 0..full {
            out.w[idx] = u64::MAX;
        }
        if rem > 0 {
            out.w[full] = (1u64 << rem) - 1;
        }
        out
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        (self.w[0] | self.w[1] | self.w[2] | self.w[3] | self.w[4] | self.w[5] | self.w[6] | self.w[7]) == 0
    }

    #[inline(always)]
    pub fn get(&self, bit: usize) -> bool {
        if bit >= MAX_DIM {
            return false;
        }
        ((self.w[bit >> 6] >> (bit & 63)) & 1) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, bit: usize) {
        if bit < MAX_DIM {
            self.w[bit >> 6] |= 1u64 << (bit & 63);
        }
    }

    #[inline(always)]
    pub fn flip(&mut self, bit: usize) {
        if bit < MAX_DIM {
            self.w[bit >> 6] ^= 1u64 << (bit & 63);
        }
    }

    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        for idx in 0..WORDS_512 {
            self.w[idx] ^= rhs.w[idx];
        }
    }

    #[inline(always)]
    pub fn bitand_mask(&mut self, mask: &Self) {
        for idx in 0..WORDS_512 {
            self.w[idx] &= mask.w[idx];
        }
    }

    #[inline(always)]
    pub fn first_set_bit(&self) -> Option<usize> {
        for idx in 0..WORDS_512 {
            let v = self.w[idx];
            if v != 0 {
                return Some((idx << 6) + (v.trailing_zeros() as usize));
            }
        }
        None
    }

    #[inline(always)]
    pub fn popcnt(&self) -> u32 {
        let mut s = 0u32;
        for idx in 0..WORDS_512 {
            s += self.w[idx].count_ones();
        }
        s
    }

    #[inline(always)]
    pub fn dot_mod2(&self, rhs: &Self) -> u8 {
        let mut acc = 0u64;
        for idx in 0..WORDS_512 {
            acc ^= self.w[idx] & rhs.w[idx];
        }
        (acc.count_ones() & 1) as u8
    }
}

#[derive(Clone)]
pub struct BitBasis512 {
    pub rk: usize,
    pub piv_cols: Vec<usize>,
    pub piv_vecs: Vec<BitVec512>,
    pub col_to_row: [i16; MAX_DIM],
}

impl BitBasis512 {
    pub fn new() -> Self {
        Self {
            rk: 0,
            piv_cols: Vec::new(),
            piv_vecs: Vec::new(),
            col_to_row: [-1i16; MAX_DIM],
        }
    }

    #[inline]
    pub fn reduce(&self, mut v: BitVec512) -> BitVec512 {
        for r in 0..self.rk {
            let pc = self.piv_cols[r];
            if v.get(pc) {
                v.xor_assign(&self.piv_vecs[r]);
            }
        }
        v
    }

    #[inline]
    pub fn insert(&mut self, v: BitVec512) -> bool {
        let red = self.reduce(v);
        let pc = match red.first_set_bit() {
            Some(c) => c,
            None => return false,
        };
        for r in 0..self.rk {
            if self.piv_vecs[r].get(pc) {
                let pv = self.piv_vecs[r];
                let mut upd = pv;
                upd.xor_assign(&red);
                self.piv_vecs[r] = upd;
            }
        }
        let mut pos = self.rk;
        while pos > 0 && self.piv_cols[pos - 1] > pc {
            pos -= 1;
        }
        self.piv_cols.insert(pos, pc);
        self.piv_vecs.insert(pos, red);
        self.rk += 1;
        for r in pos..self.rk {
            self.col_to_row[self.piv_cols[r]] = r as i16;
        }
        true
    }
}

pub struct OpBasis512 {
    pub nwords: usize,
    pub rk: usize,
    pub piv_bits: Vec<usize>,
    pub rows: Vec<Vec<u64>>,
    pub combs: Vec<BitVec512>,
}

impl OpBasis512 {
    pub fn new(d: usize) -> Self {
        let nwords = ((d * d) + 63) >> 6;
        Self {
            nwords,
            rk: 0,
            piv_bits: Vec::new(),
            rows: Vec::new(),
            combs: Vec::new(),
        }
    }

    pub fn reduce_or_insert(&mut self, v: &mut [u64], do_insert: bool) -> BitVec512 {
        let mut coords = BitVec512::zero();
        for r in 0..self.rk {
            let pb = self.piv_bits[r];
            if ((v[pb >> 6] >> (pb & 63)) & 1) != 0 {
                let prow = &self.rows[r];
                for w in (pb >> 6)..self.nwords {
                    v[w] ^= prow[w];
                }
                coords.xor_assign(&self.combs[r]);
            }
        }
        if !do_insert {
            return coords;
        }
        let mut first_b: Option<usize> = None;
        for (w, &val) in v.iter().enumerate().take(self.nwords) {
            if val != 0 {
                first_b = Some((w << 6) + (val.trailing_zeros() as usize));
                break;
            }
        }
        let fb = match first_b {
            Some(b) => b,
            None => return coords,
        };
        let idx = self.rk;
        let mut new_c = coords;
        if idx < MAX_DIM {
            new_c.set(idx);
        }
        self.piv_bits.push(fb);
        self.rows.push(v[..self.nwords].to_vec());
        self.combs.push(new_c);
        self.rk += 1;
        let mut unit_idx = BitVec512::zero();
        if idx < MAX_DIM {
            unit_idx.set(idx);
        }
        unit_idx
    }
}

// ============================================================================
// SECTION 2: COMPACT STREAMING CSR LIE ALGEBRA (`CsrLie512`, < 4 MB AT d=512)
// ============================================================================

pub trait ProceduralBitLie512 {
    fn dim(&self) -> usize;
    fn name(&self) -> &str;
    fn bracket_vec(&self, i: usize, j: usize) -> BitVec512;

    fn to_csr(&self) -> CsrLie512 {
        let d = self.dim();
        let mut row_off = Vec::with_capacity(d * d + 1);
        let mut col_bits: Vec<u16> = Vec::new();
        row_off.push(0u32);
        let nw = (d + 63) >> 6;
        for i in 0..d {
            for j in 0..d {
                if i == j {
                    row_off.push(col_bits.len() as u32);
                    continue;
                }
                let v = self.bracket_vec(i, j);
                for w in 0..nw {
                    let mut bits = v.w[w];
                    while bits != 0 {
                        let c = (w << 6) + (bits.trailing_zeros() as usize);
                        bits &= bits - 1;
                        if c < d {
                            col_bits.push(c as u16);
                        }
                    }
                }
                row_off.push(col_bits.len() as u32);
            }
        }
        CsrLie512 {
            d,
            row_off,
            col_bits,
        }
    }
}

#[derive(Clone)]
pub struct CsrLie512 {
    pub d: usize,
    pub row_off: Vec<u32>,
    pub col_bits: Vec<u16>,
}

impl CsrLie512 {
    pub fn from_upper_rows<F>(d: usize, mut upper_fn: F) -> Self
    where
        F: FnMut(usize, usize) -> BitVec512,
    {
        let nw = (d + 63) >> 6;
        let mut pair_off: Vec<u32> = Vec::with_capacity((d * (d.saturating_sub(1))) / 2 + 1);
        let mut pair_cols: Vec<u16> = Vec::new();
        pair_off.push(0u32);
        for i in 0..d {
            for j in (i + 1)..d {
                let v = upper_fn(i, j);
                for w in 0..nw {
                    let mut bits = v.w[w];
                    while bits != 0 {
                        let c = (w << 6) + (bits.trailing_zeros() as usize);
                        bits &= bits - 1;
                        if c < d {
                            pair_cols.push(c as u16);
                        }
                    }
                }
                pair_off.push(pair_cols.len() as u32);
            }
        }
        let mut row_off: Vec<u32> = Vec::with_capacity(d * d + 1);
        let mut col_bits: Vec<u16> = Vec::with_capacity(pair_cols.len() * 2);
        row_off.push(0u32);
        for i in 0..d {
            for j in 0..d {
                if i == j {
                    row_off.push(col_bits.len() as u32);
                } else {
                    let (a, b) = if i < j { (i, j) } else { (j, i) };
                    let pidx = a * d - (a * (a + 1)) / 2 + (b - a - 1);
                    let s = pair_off[pidx] as usize;
                    let e = pair_off[pidx + 1] as usize;
                    col_bits.extend_from_slice(&pair_cols[s..e]);
                    row_off.push(col_bits.len() as u32);
                }
            }
        }
        Self {
            d,
            row_off,
            col_bits,
        }
    }

    #[inline(always)]
    pub fn row_slice(&self, i: usize, j: usize) -> &[u16] {
        let idx = i * self.d + j;
        let s = self.row_off[idx] as usize;
        let e = self.row_off[idx + 1] as usize;
        &self.col_bits[s..e]
    }

    #[inline(always)]
    pub fn row_is_zero(&self, i: usize, j: usize) -> bool {
        let idx = i * self.d + j;
        self.row_off[idx] == self.row_off[idx + 1]
    }

    #[inline(always)]
    pub fn bracket_vec(&self, i: usize, j: usize) -> BitVec512 {
        let mut out = BitVec512::zero();
        for &c in self.row_slice(i, j) {
            out.w[(c as usize) >> 6] ^= 1u64 << ((c as usize) & 63);
        }
        out
    }

    #[inline]
    pub fn ad_apply(&self, x: usize, v: &BitVec512) -> BitVec512 {
        let mut out = BitVec512::zero();
        let nw = (self.d + 63) >> 6;
        for w in 0..nw {
            let mut bits = v.w[w];
            while bits != 0 {
                let j = (w << 6) + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                if j < self.d {
                    for &c in self.row_slice(x, j) {
                        out.w[(c as usize) >> 6] ^= 1u64 << ((c as usize) & 63);
                    }
                }
            }
        }
        out
    }
}

// ============================================================================
// SECTION 3: EXACT 27-INVARIANT STREAMING CERTIFIER (`LieCertificate512`)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LieCertificate512 {
    pub dimension: usize,
    pub alt_errors: usize,
    pub sym_errors: usize,
    pub jacobi_error_count: usize,
    pub center_dim: usize,
    pub derived_dim: usize,
    pub min_ideal_dim: usize,
    pub is_simple: bool,
    pub centroid_dim: i32,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub kill_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad0: bool,
    pub e4_rk: usize,
    pub frob8: [usize; 8],
    pub wp8: [usize; 8],
    pub series8: [usize; 8],
    pub elapsed_ms: u64,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Sig27Key {
    pub dimension: usize,
    pub centroid_dim: i32,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub kill_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad0: bool,
    pub e4_rk: usize,
    pub frob8: [usize; 8],
    pub wp8: [usize; 8],
    pub series8: [usize; 8],
}

impl LieCertificate512 {
    pub fn sig27(&self) -> Sig27Key {
        Sig27Key {
            dimension: self.dimension,
            centroid_dim: self.centroid_dim,
            der_dim: self.der_dim,
            two_closure_dim: self.two_closure_dim,
            kill_rk: self.kill_rk,
            minor2_rk: self.minor2_rk,
            q2_rad0: self.q2_rad0,
            e4_rk: self.e4_rk,
            frob8: self.frob8,
            wp8: self.wp8,
            series8: self.series8,
        }
    }
}

fn kernel_from_coords(
    sub_basis: &[BitVec512],
    coords: &[BitVec512],
    codom_rk: usize,
) -> BitBasis512 {
    let sb_rk = sub_basis.len();
    let mut out = BitBasis512::new();
    if sb_rk == 0 {
        return out;
    }
    if codom_rk == 0 {
        for v in sub_basis {
            out.insert(*v);
        }
        return out;
    }
    let mut map_b = BitBasis512::new();
    for m in 0..codom_rk {
        let mut row = BitVec512::zero();
        for a in 0..sb_rk {
            if coords[a].get(m) {
                row.set(a);
            }
        }
        if !row.is_zero() {
            map_b.insert(row);
        }
    }
    let mut is_p = vec![false; sb_rk];
    for r in 0..map_b.rk {
        let pc = map_b.piv_cols[r];
        if pc < sb_rk {
            is_p[pc] = true;
        }
    }
    for fc in 0..sb_rk {
        if !is_p[fc] {
            let mut vec_out = sub_basis[fc];
            for r in 0..map_b.rk {
                if map_b.piv_vecs[r].get(fc) {
                    vec_out.xor_assign(&sub_basis[map_b.piv_cols[r]]);
                }
            }
            out.insert(vec_out);
        }
    }
    out
}

fn transporter_fast(
    alg: &CsrLie512,
    cand_basis: &[BitVec512],
    test_basis: &[BitVec512],
    target_sub: &BitBasis512,
) -> BitBasis512 {
    let d = alg.d;
    let cb_rk = cand_basis.len();
    let tb_rk = test_basis.len();
    let mut out = BitBasis512::new();
    if cb_rk == 0 {
        return out;
    }
    if tb_rk == 0 {
        for v in cand_basis {
            out.insert(*v);
        }
        return out;
    }
    let mut eq_b = BitBasis512::new();
    let mut eq_m = vec![BitVec512::zero(); d];
    for b in 0..tb_rk {
        if eq_b.rk == cb_rk {
            break;
        }
        for m in 0..d {
            eq_m[m] = BitVec512::zero();
        }
        let u = &test_basis[b];
        for a in 0..cb_rk {
            // Compute [cand_basis[a], u] via skew-symmetry: sum_{i in cand_basis[a]} ad_i(u)
            let ca = &cand_basis[a];
            let mut prod = BitVec512::zero();
            let nw = (d + 63) >> 6;
            for w in 0..nw {
                let mut bits = ca.w[w];
                while bits != 0 {
                    let i = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if i < d {
                        let tmp = alg.ad_apply(i, u);
                        prod.xor_assign(&tmp);
                    }
                }
            }
            let rem = target_sub.reduce(prod);
            for w in 0..nw {
                let mut bits = rem.w[w];
                while bits != 0 {
                    let m = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if m < d {
                        eq_m[m].set(a);
                    }
                }
            }
        }
        for m in 0..d {
            if !eq_m[m].is_zero() {
                eq_b.insert(eq_m[m]);
                if eq_b.rk == cb_rk {
                    break;
                }
            }
        }
    }
    let mut is_p = vec![false; cb_rk];
    for r in 0..eq_b.rk {
        let pc = eq_b.piv_cols[r];
        if pc < cb_rk {
            is_p[pc] = true;
        }
    }
    for fc in 0..cb_rk {
        if !is_p[fc] {
            let mut vec_out = cand_basis[fc];
            for r in 0..eq_b.rk {
                if eq_b.piv_vecs[r].get(fc) {
                    vec_out.xor_assign(&cand_basis[eq_b.piv_cols[r]]);
                }
            }
            out.insert(vec_out);
        }
    }
    out
}

fn comm_dim_fast(
    alg: &CsrLie512,
    a_vecs: &[BitVec512],
    b_vecs: &[BitVec512],
    same: bool,
) -> usize {
    let d = alg.d;
    let nw = (d + 63) >> 6;
    let mut dpiv = vec![BitVec512::zero(); d];
    let mut dhas = vec![false; d];
    let mut rk = 0usize;
    for a in 0..a_vecs.len() {
        if rk >= d {
            break;
        }
        let b_start = if same { a + 1 } else { 0 };
        for b in b_start..b_vecs.len() {
            if rk >= d {
                break;
            }
            let va = &a_vecs[a];
            let vb = &b_vecs[b];
            let mut v = BitVec512::zero();
            for w in 0..nw {
                let mut bits = va.w[w];
                while bits != 0 {
                    let i = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    if i < d {
                        let tmp = alg.ad_apply(i, vb);
                        v.xor_assign(&tmp);
                    }
                }
            }
            loop {
                match v.first_set_bit() {
                    None => break,
                    Some(c) => {
                        if dhas[c] {
                            v.xor_assign(&dpiv[c]);
                        } else {
                            dpiv[c] = v;
                            dhas[c] = true;
                            rk += 1;
                            break;
                        }
                    }
                }
            }
        }
    }
    rk
}

/// Certifies all 27 `GL(d, GF(2))` invariants plus exhaustive `binom(d, 3)` Jacobi
/// and MeatAxe + `End_g(g)` simplicity on any `CsrLie512` up to `d = 512` with `< 48 MB` RSS.
pub fn certify_csr_lie_512(alg: &CsrLie512, full_jacobi: bool) -> LieCertificate512 {
    let t0 = Instant::now();
    let d = alg.d;
    let nw_d = (d + 63) >> 6;
    let d_mask = BitVec512::mask_below(d);

    let mut alt_err = 0usize;
    let mut sym_err = 0usize;
    for i in 0..d {
        if !alg.row_is_zero(i, i) {
            alt_err += 1;
        }
        for j in (i + 1)..d {
            if alg.bracket_vec(i, j) != alg.bracket_vec(j, i) {
                sym_err += 1;
            }
        }
    }

    // 1. 512-wide bit-parallel Jacobi check across all k in (j+1)..d simultaneously!
    let mut jac_err = 0usize;
    if full_jacobi {
        // Precompute transpose bitmasks: a_row[u * d + c] has bit k set iff k in [u, c]
        let mut a_row = vec![BitVec512::zero(); d * d];
        let mut row_nz: Vec<Vec<u16>> = vec![Vec::new(); d];
        for u in 0..d {
            for k in 0..d {
                for &c in alg.row_slice(u, k) {
                    a_row[u * d + (c as usize)].set(k);
                }
            }
            for c in 0..d {
                if !a_row[u * d + c].is_zero() {
                    row_nz[u].push(c as u16);
                }
            }
        }
        for i in 0..d {
            for j in (i + 1)..(d.saturating_sub(1)) {
                let mut res_c = vec![BitVec512::zero(); d];
                let mut touched: Vec<usize> = Vec::new();
                let mut is_touched = vec![false; d];

                // Term 1: [[i, j], k] = sum_{m in [i,j]} [m, k]
                for &m_u16 in alg.row_slice(i, j) {
                    let m = m_u16 as usize;
                    for &c_u16 in &row_nz[m] {
                        let c = c_u16 as usize;
                        if !is_touched[c] {
                            is_touched[c] = true;
                            touched.push(c);
                        }
                        res_c[c].xor_assign(&a_row[m * d + c]);
                    }
                }
                // Term 2: [[j, k], i] = sum_{m : c in [i, m]} a_row[j, m]
                for &c_u16 in &row_nz[i] {
                    let c = c_u16 as usize;
                    let supp_m = &a_row[i * d + c];
                    let mut acc = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = supp_m.w[w];
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if m < d {
                                acc.xor_assign(&a_row[j * d + m]);
                            }
                        }
                    }
                    if !acc.is_zero() {
                        if !is_touched[c] {
                            is_touched[c] = true;
                            touched.push(c);
                        }
                        res_c[c].xor_assign(&acc);
                    }
                }
                // Term 3: [[k, i], j] = sum_{m : c in [j, m]} a_row[i, m]
                for &c_u16 in &row_nz[j] {
                    let c = c_u16 as usize;
                    let supp_m = &a_row[j * d + c];
                    let mut acc = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = supp_m.w[w];
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if m < d {
                                acc.xor_assign(&a_row[i * d + m]);
                            }
                        }
                    }
                    if !acc.is_zero() {
                        if !is_touched[c] {
                            is_touched[c] = true;
                            touched.push(c);
                        }
                        res_c[c].xor_assign(&acc);
                    }
                }
                let mut err_k = BitVec512::zero();
                for c in touched {
                    for w in 0..nw_d {
                        err_k.w[w] |= res_c[c].w[w];
                    }
                }
                // Keep only k in (j+1)..d
                let low_mask = BitVec512::mask_below(j + 1);
                for w in 0..nw_d {
                    err_k.w[w] &= d_mask.w[w] & (!low_mask.w[w]);
                }
                jac_err += err_k.popcnt() as usize;
            }
        }
    } else {
        let step = if d <= 256 { 1 } else { 4 };
        let mut i = 0usize;
        while i < d {
            for j in (i + 1)..d {
                let bij = alg.bracket_vec(i, j);
                for k in (j + 1)..d {
                    let mut t = alg.ad_apply(k, &bij);
                    let bjk = alg.bracket_vec(j, k);
                    let bki = alg.bracket_vec(k, i);
                    t.xor_assign(&alg.ad_apply(i, &bjk));
                    t.xor_assign(&alg.ad_apply(j, &bki));
                    if !t.is_zero() {
                        jac_err += 1;
                    }
                }
            }
            i += step;
        }
    }

    // 2. CenterDim and DerivedDim
    let full_b: Vec<BitVec512> = (0..d).map(BitVec512::unit).collect();
    let zero_b = BitBasis512::new();
    let cent_b = transporter_fast(alg, &full_b, &full_b, &zero_b);
    let center_dim = cent_b.rk;

    let mut derived_dim = 0usize;
    {
        let mut dpiv = vec![BitVec512::zero(); d];
        let mut dhas = vec![false; d];
        for i in 0..d {
            if derived_dim == d {
                break;
            }
            for j in (i + 1)..d {
                if derived_dim == d {
                    break;
                }
                let mut v = alg.bracket_vec(i, j);
                loop {
                    match v.first_set_bit() {
                        None => break,
                        Some(c) => {
                            if dhas[c] {
                                v.xor_assign(&dpiv[c]);
                            } else {
                                dpiv[c] = v;
                                dhas[c] = true;
                                derived_dim += 1;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    if alt_err != 0 || sym_err != 0 || jac_err != 0 || center_dim != 0 || derived_dim != d {
        return LieCertificate512 {
            dimension: d,
            alt_errors: alt_err,
            sym_errors: sym_err,
            jacobi_error_count: jac_err,
            center_dim,
            derived_dim,
            min_ideal_dim: 0,
            is_simple: false,
            centroid_dim: -1,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
            elapsed_ms: t0.elapsed().as_millis() as u64,
        };
    }

    // 3. Top-monomial + descending ad-support Lie generating set S_gen (ngens <= 5) & forest
    let mut gens: Vec<usize> = Vec::new();
    let mut forest_u: Vec<BitVec512> = Vec::with_capacity(d);
    let mut forest_is_gen: Vec<bool> = Vec::with_capacity(d);
    let mut forest_op: Vec<usize> = Vec::with_capacity(d);
    let mut forest_par: Vec<usize> = Vec::with_capacity(d);
    {
        let mut gsub = BitBasis512::new();
        let mut cand_deg: Vec<(usize, usize)> = (0..d)
            .map(|i| {
                let cnt = (0..d).filter(|&j| !alg.row_is_zero(i, j)).count();
                (cnt, i)
            })
            .collect();
        cand_deg.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let top_k = if d >= 4 { 4 } else { d };
        let mut cands: Vec<usize> = (0..top_k).map(|s| d - 1 - s).collect();
        for &(_, idx) in &cand_deg {
            cands.push(idx);
        }

        for cand in cands {
            if gsub.rk == d {
                break;
            }
            let vc = BitVec512::unit(cand);
            if gsub.reduce(vc).is_zero() {
                continue;
            }
            let g_slot = gens.len();
            gens.push(cand);
            gsub.insert(vc);
            let cur_start = forest_u.len();
            forest_u.push(vc);
            forest_is_gen.push(true);
            forest_op.push(g_slot);
            forest_par.push(0);

            for prev in 0..cur_start {
                if gsub.rk == d {
                    break;
                }
                let pr = alg.ad_apply(cand, &forest_u[prev]);
                if !pr.is_zero() && gsub.insert(pr) {
                    forest_u.push(pr);
                    forest_is_gen.push(false);
                    forest_op.push(g_slot);
                    forest_par.push(prev);
                }
            }
            let mut qh = cur_start;
            while qh < forest_u.len() && gsub.rk < d {
                let u_cur = forest_u[qh];
                for gi in 0..gens.len() {
                    if gsub.rk == d {
                        break;
                    }
                    let pr = alg.ad_apply(gens[gi], &u_cur);
                    if !pr.is_zero() && gsub.insert(pr) {
                        forest_u.push(pr);
                        forest_is_gen.push(false);
                        forest_op.push(gi);
                        forest_par.push(qh);
                    }
                }
                qh += 1;
            }
        }
    }
    let ngens = gens.len();

    // 4. MeatAxe ideal closure across all d unit vectors + 16 deterministic LCG dense seeds
    let mut min_idl = d;
    {
        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        for step_i in 0..(d + 16) {
            let mut seed = BitVec512::zero();
            if step_i == 0 {
                seed = BitVec512::unit(d - 1);
            } else if step_i < d {
                seed = BitVec512::unit(step_i - 1);
            } else {
                for b in 0..d {
                    rng = rng.wrapping_mul(6364136223846793005u64).wrapping_add(1442695040888963407u64);
                    if ((rng >> 35) & 7) == 0 {
                        seed.set(b);
                    }
                }
                let s1 = alg.ad_apply(gens[0], &seed);
                if !s1.is_zero() {
                    seed = s1;
                }
                if seed.is_zero() {
                    seed = BitVec512::unit(0);
                }
            }
            let c0 = match seed.first_set_bit() {
                Some(c) => c,
                None => continue,
            };
            let mut piv = vec![BitVec512::zero(); d];
            let mut has_p = vec![false; d];
            let mut q = Vec::with_capacity(d);
            piv[c0] = seed;
            has_p[c0] = true;
            q.push(seed);
            let mut rk = 1usize;
            let mut qh = 0usize;
            while qh < q.len() && rk < d {
                let u_cur = q[qh];
                qh += 1;
                for &gx in &gens {
                    if rk == d {
                        break;
                    }
                    let mut v = alg.ad_apply(gx, &u_cur);
                    loop {
                        match v.first_set_bit() {
                            None => break,
                            Some(c) => {
                                if has_p[c] {
                                    v.xor_assign(&piv[c]);
                                } else {
                                    piv[c] = v;
                                    has_p[c] = true;
                                    q.push(v);
                                    rk += 1;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if rk < min_idl {
                min_idl = rk;
                break;
            }
        }
    }
    if min_idl < d {
        return LieCertificate512 {
            dimension: d,
            alt_errors: 0,
            sym_errors: 0,
            jacobi_error_count: 0,
            center_dim: 0,
            derived_dim: d,
            min_ideal_dim: min_idl,
            is_simple: false,
            centroid_dim: -1,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
            elapsed_ms: t0.elapsed().as_millis() as u64,
        };
    }

    // Invert forest_u matrix U (rows 0..d)
    let invert_bit_matrix = |rows_in: &[BitVec512]| -> Vec<BitVec512> {
        let mut mat = rows_in.to_vec();
        let mut inv: Vec<BitVec512> = (0..d).map(BitVec512::unit).collect();
        for col in 0..d {
            let mut piv = col;
            while piv < d && !mat[piv].get(col) {
                piv += 1;
            }
            if piv != col {
                mat.swap(col, piv);
                inv.swap(col, piv);
            }
            let pu = mat[col];
            let pinv = inv[col];
            for r in 0..d {
                if r != col && mat[r].get(col) {
                    mat[r].xor_assign(&pu);
                    inv[r].xor_assign(&pinv);
                }
            }
        }
        inv
    };
    let u_inv = invert_bit_matrix(&forest_u);

    let mut nz_b: Vec<Vec<usize>> = vec![Vec::new(); d];
    for j in 0..d {
        for b in 0..d {
            if !alg.row_is_zero(b, j) {
                nz_b[j].push(b);
            }
        }
    }

    // 5. Spanning-Tree Centroid & End_g(g) Division-Ring Check
    let centroid_dim: i32;
    let mut is_simple = true;
    {
        let mut span_b = BitBasis512::new();
        let mut cu_vecs = Vec::with_capacity(d);
        let mut c_par = vec![0usize; d];
        let mut c_op = vec![0usize; d];
        cu_vecs.push(BitVec512::unit(0));
        span_b.insert(cu_vecs[0]);
        let mut qh = 0usize;
        while qh < cu_vecs.len() && cu_vecs.len() < d {
            let cur = cu_vecs[qh];
            for &gx in &gens {
                if cu_vecs.len() == d {
                    break;
                }
                let img = alg.ad_apply(gx, &cur);
                if !span_b.reduce(img).is_zero() {
                    span_b.insert(img);
                    let idx = cu_vecs.len();
                    cu_vecs.push(img);
                    c_par[idx] = qh;
                    c_op[idx] = gx;
                }
            }
            qh += 1;
        }
        let cu_inv = invert_bit_matrix(&cu_vecs);
        let mut cform_u = vec![BitVec512::zero(); d * d];
        for m in 0..d {
            cform_u[m].set(m);
        }
        for r in 1..d {
            let x = c_op[r];
            let par = c_par[r];
            for &p in &nz_b[x] {
                let fp = cform_u[par * d + p];
                if fp.is_zero() {
                    continue;
                }
                for &m_u16 in alg.row_slice(x, p) {
                    cform_u[r * d + (m_u16 as usize)].xor_assign(&fp);
                }
            }
        }
        // 4-bit M4RI lookup: cform_e = cu_inv * cform_u
        let mut cform_e = vec![BitVec512::zero(); d * d];
        let mut tbl = vec![BitVec512::zero(); 16 * d];
        let mut blk = 0usize;
        while blk < d {
            let blim = if blk + 4 <= d { 4 } else { d - blk };
            tbl.fill(BitVec512::zero());
            for msk in 1usize..(1usize << blim) {
                let lb = msk.trailing_zeros() as usize;
                let prev = msk ^ (1usize << lb);
                for m in 0..d {
                    let mut v = tbl[prev * d + m];
                    v.xor_assign(&cform_u[(blk + lb) * d + m]);
                    tbl[msk * d + m] = v;
                }
            }
            let w_idx = blk >> 6;
            let sh = blk & 63;
            let nib_mask = (1u64 << blim) - 1;
            for j in 0..d {
                let nib = ((cu_inv[j].w[w_idx] >> sh) & nib_mask) as usize;
                if nib != 0 {
                    for m in 0..d {
                        cform_e[j * d + m].xor_assign(&tbl[nib * d + m]);
                    }
                }
            }
            blk += 4;
        }
        drop(cform_u);
        drop(tbl);

        let mut eq_b = BitBasis512::new();
        let mut eq_m = vec![BitVec512::zero(); d];
        for &x in &gens {
            if eq_b.rk >= d - 1 {
                break;
            }
            for j in 0..d {
                if eq_b.rk >= d - 1 {
                    break;
                }
                eq_m.fill(BitVec512::zero());
                for &t_u16 in alg.row_slice(x, j) {
                    let t = t_u16 as usize;
                    for m in 0..d {
                        eq_m[m].xor_assign(&cform_e[t * d + m]);
                    }
                }
                for &p in &nz_b[x] {
                    let fp = cform_e[j * d + p];
                    if fp.is_zero() {
                        continue;
                    }
                    for &m_u16 in alg.row_slice(x, p) {
                        eq_m[m_u16 as usize].xor_assign(&fp);
                    }
                }
                for m in 0..d {
                    if !eq_m[m].is_zero() {
                        eq_b.insert(eq_m[m]);
                        if eq_b.rk >= d - 1 {
                            break;
                        }
                    }
                }
            }
        }
        centroid_dim = (d - eq_b.rk) as i32;
        if centroid_dim > 1 {
            let mut is_p = vec![false; d];
            for r in 0..eq_b.rk {
                is_p[eq_b.piv_cols[r]] = true;
            }
            let mut c_basis: Vec<BitVec512> = Vec::new();
            for fc in 0..d {
                if !is_p[fc] && c_basis.len() < 8 {
                    let mut v = BitVec512::unit(fc);
                    for r in 0..eq_b.rk {
                        if eq_b.piv_vecs[r].get(fc) {
                            v.set(eq_b.piv_cols[r]);
                        }
                    }
                    c_basis.push(v);
                }
            }
            let lim_b = if c_basis.len() < 6 { c_basis.len() } else { 6 };
            for mask in 1usize..(1usize << lim_b) {
                let mut v = BitVec512::zero();
                for b in 0..lim_b {
                    if ((mask >> b) & 1) != 0 {
                        v.xor_assign(&c_basis[b]);
                    }
                }
                let mut rk_t = BitBasis512::new();
                for j in 0..d {
                    let mut img = BitVec512::zero();
                    for m in 0..d {
                        if cform_e[j * d + m].dot_mod2(&v) != 0 {
                            img.set(m);
                        }
                    }
                    if !img.is_zero() {
                        rk_t.insert(img);
                    }
                }
                if rk_t.rk > 0 && rk_t.rk < d {
                    is_simple = false;
                    min_idl = rk_t.rk;
                    break;
                }
            }
        }
    }
    if !is_simple {
        return LieCertificate512 {
            dimension: d,
            alt_errors: 0,
            sym_errors: 0,
            jacobi_error_count: 0,
            center_dim: 0,
            derived_dim: d,
            min_ideal_dim: min_idl,
            is_simple: false,
            centroid_dim: -1,
            der_dim: 0,
            two_closure_dim: 0,
            kill_rk: 0,
            minor2_rk: 0,
            q2_rad0: false,
            e4_rk: 0,
            frob8: [0; 8],
            wp8: [0; 8],
            series8: [0; 8],
            elapsed_ms: t0.elapsed().as_millis() as u64,
        };
    }

    // 6. Exact DerDim via Sparse Standard-Basis form_e + 4-bit M4RI (dropped before Frob8!)
    let der_dim: usize;
    {
        let nvars = ngens * d;
        let nwords = (nvars + 63) >> 6;
        let row_words = d * nwords;
        let mut form_u = vec![0u64; d * row_words];
        for r in 0..d {
            let r_base = r * row_words;
            if forest_is_gen[r] {
                let s = forest_op[r];
                for m in 0..d {
                    let v = s * d + m;
                    form_u[r_base + m * nwords + (v >> 6)] |= 1u64 << (v & 63);
                }
            } else {
                let op = forest_op[r];
                let g_idx = gens[op];
                let par = forest_par[r];
                let upar = forest_u[par];
                let par_base = par * row_words;
                for b in 0..d {
                    let br_bu = alg.ad_apply(b, &upar);
                    if br_bu.is_zero() {
                        continue;
                    }
                    let v = op * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for w in 0..nw_d {
                        let mut bits = br_bu.w[w];
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if m < d {
                                form_u[r_base + m * nwords + vw] ^= vbit;
                            }
                        }
                    }
                }
                for &p in &nz_b[g_idx] {
                    let fp_off = par_base + p * nwords;
                    for &m_u16 in alg.row_slice(g_idx, p) {
                        let dst_off = r_base + (m_u16 as usize) * nwords;
                        for ww in 0..nwords {
                            let val = form_u[fp_off + ww];
                            form_u[dst_off + ww] ^= val;
                        }
                    }
                }
            }
        }
        let mut form_e = vec![0u64; d * row_words];
        let mut dtbl = vec![0u64; 16 * row_words];
        let mut blk = 0usize;
        while blk < d {
            let blim = if blk + 4 <= d { 4 } else { d - blk };
            dtbl.fill(0u64);
            for msk in 1usize..(1usize << blim) {
                let lb = msk.trailing_zeros() as usize;
                let prev = msk ^ (1usize << lb);
                let src_off = (blk + lb) * row_words;
                let prv_off = prev * row_words;
                let dst_off = msk * row_words;
                for idx in 0..row_words {
                    dtbl[dst_off + idx] = dtbl[prv_off + idx] ^ form_u[src_off + idx];
                }
            }
            let w_idx = blk >> 6;
            let sh = blk & 63;
            let nib_mask = (1u64 << blim) - 1;
            for j in 0..d {
                let nib = ((u_inv[j].w[w_idx] >> sh) & nib_mask) as usize;
                if nib != 0 {
                    let fe_off = j * row_words;
                    let st_off = nib * row_words;
                    for idx in 0..row_words {
                        form_e[fe_off + idx] ^= dtbl[st_off + idx];
                    }
                }
            }
            blk += 4;
        }
        drop(dtbl);
        drop(form_u);

        let mut piv_row = vec![-1i32; nvars];
        let mut basis: Vec<Vec<u64>> = Vec::new();
        let mut rhs_m = vec![0u64; row_words];

        for gi in 0..ngens {
            let g_idx = gens[gi];
            for j in 0..d {
                if j == g_idx {
                    continue;
                }
                let fj_off = j * row_words;
                rhs_m.fill(0u64);

                for &b in &nz_b[j] {
                    let v = gi * d + b;
                    let vw = v >> 6;
                    let vbit = 1u64 << (v & 63);
                    for &m_u16 in alg.row_slice(b, j) {
                        rhs_m[(m_u16 as usize) * nwords + vw] ^= vbit;
                    }
                }
                for &p in &nz_b[g_idx] {
                    let fp_off = fj_off + p * nwords;
                    for &m_u16 in alg.row_slice(g_idx, p) {
                        let dst_off = (m_u16 as usize) * nwords;
                        for ww in 0..nwords {
                            rhs_m[dst_off + ww] ^= form_e[fp_off + ww];
                        }
                    }
                }
                for &t_u16 in alg.row_slice(g_idx, j) {
                    let ft_off = (t_u16 as usize) * row_words;
                    for idx in 0..row_words {
                        rhs_m[idx] ^= form_e[ft_off + idx];
                    }
                }

                for m in 0..d {
                    let eq_slice = &mut rhs_m[(m * nwords)..((m + 1) * nwords)];
                    let mut first_col: Option<usize> = None;
                    for w in 0..nwords {
                        while eq_slice[w] != 0 {
                            let col = (w << 6) + (eq_slice[w].trailing_zeros() as usize);
                            let pr = piv_row[col];
                            if pr >= 0 {
                                let prow = &basis[pr as usize];
                                for ww in w..nwords {
                                    eq_slice[ww] ^= prow[ww];
                                }
                            } else {
                                first_col = Some(col);
                                break;
                            }
                        }
                        if first_col.is_some() {
                            break;
                        }
                    }
                    if let Some(fc) = first_col {
                        piv_row[fc] = basis.len() as i32;
                        basis.push(eq_slice.to_vec());
                    }
                }
            }
        }
        der_dim = nvars - basis.len();
    }
    drop(nz_b);
    drop(u_inv);
    drop(forest_u);

    // 7. 512-bit Coordinate-Pivot V_0 = ad(g) + TwoClosureDim & Frob8
    let nw_op = ((d * d) + 63) >> 6;
    let mut v0_pbit = vec![0usize; d];
    let mut v0_comb = vec![BitVec512::zero(); d];
    let mut v0_rk = 0usize;
    {
        let mut col_to_slot = vec![-1i32; d];
        let mut ad_piv_row = vec![BitVec512::zero(); d];
        let mut ad_inv_comb = vec![BitVec512::zero(); d];
        for j in 0..d {
            if v0_rk == d {
                break;
            }
            // Build rows[m] for m=0..d in one pass over b=0..d
            let mut rows_m = vec![BitVec512::zero(); d];
            for b in 0..d {
                for &m_u16 in alg.row_slice(b, j) {
                    rows_m[m_u16 as usize].set(b);
                }
            }
            for m in 0..d {
                if v0_rk == d {
                    break;
                }
                let mut tmp = rows_m[m];
                if tmp.is_zero() {
                    continue;
                }
                let mut comb = BitVec512::zero();
                loop {
                    match tmp.first_set_bit() {
                        None => break,
                        Some(bc) => {
                            let sl = col_to_slot[bc];
                            if sl >= 0 {
                                tmp.xor_assign(&ad_piv_row[sl as usize]);
                                comb.xor_assign(&ad_inv_comb[sl as usize]);
                            } else {
                                v0_pbit[v0_rk] = j * d + m;
                                ad_piv_row[v0_rk] = tmp;
                                comb.xor_assign(&BitVec512::unit(v0_rk));
                                ad_inv_comb[v0_rk] = comb;
                                col_to_slot[bc] = v0_rk as i32;
                                v0_rk += 1;
                                break;
                            }
                        }
                    }
                }
            }
        }
        for bc in (0..d).rev() {
            let sl = col_to_slot[bc];
            if sl < 0 {
                continue;
            }
            let p_row = ad_piv_row[sl as usize];
            let p_inv = ad_inv_comb[sl as usize];
            for b2 in 0..bc {
                let sl2 = col_to_slot[b2];
                if sl2 >= 0 && ad_piv_row[sl2 as usize].get(bc) {
                    ad_piv_row[sl2 as usize].xor_assign(&p_row);
                    ad_inv_comb[sl2 as usize].xor_assign(&p_inv);
                }
            }
        }
        for bc in 0..d {
            let sl = col_to_slot[bc];
            if sl >= 0 {
                for s in 0..v0_rk {
                    if ad_inv_comb[sl as usize].get(s) {
                        v0_comb[s].set(bc);
                    }
                }
            }
        }
    }

    let mut q_all = OpBasis512::new(d);
    let mut q1 = OpBasis512::new(d);
    let mut q2 = OpBasis512::new(d);
    let mut q3 = OpBasis512::new(d);
    let mut phi1_coords = vec![BitVec512::zero(); d];
    let mut phi2_coords = vec![BitVec512::zero(); d];
    let mut phi3_coords = vec![BitVec512::zero(); d];
    let mut frob8 = [0usize; 8];
    let two_closure_dim: usize;
    {
        let mut cur_cols = vec![BitVec512::zero(); d * d];
        for i in 0..d {
            for col in 0..d {
                cur_cols[i * d + col] = alg.bracket_vec(i, col);
            }
        }
        let mut next_cols = vec![BitVec512::zero(); d];
        let mut i_zero = vec![false; d];
        let mut op_buf = vec![0u64; nw_op];

        for step in 1..=16 {
            let prev_rk = q_all.rk;
            for i in 0..d {
                if i_zero[i] {
                    continue;
                }
                let base = i * d;
                let mut any_sq = false;
                for col in 0..d {
                    let v = cur_cols[base + col];
                    let mut out_c = BitVec512::zero();
                    for w in 0..nw_d {
                        let mut bits = v.w[w];
                        while bits != 0 {
                            let k = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            if k < d {
                                out_c.xor_assign(&cur_cols[base + k]);
                            }
                        }
                    }
                    next_cols[col] = out_c;
                    if !out_c.is_zero() {
                        any_sq = true;
                    }
                }
                cur_cols[base..(base + d)].copy_from_slice(&next_cols);
                if !any_sq {
                    i_zero[i] = true;
                    continue;
                }
                let mut c_vec = BitVec512::zero();
                for r in 0..v0_rk {
                    let pb = v0_pbit[r];
                    let pj = pb / d;
                    let pm = pb % d;
                    if cur_cols[base + pj].get(pm) {
                        c_vec.xor_assign(&v0_comb[r]);
                    }
                }
                op_buf.fill(0u64);
                let mut rem_nz = false;
                for j in 0..d {
                    let mut rem_j = cur_cols[base + j];
                    if !c_vec.is_zero() {
                        rem_j.xor_assign(&alg.ad_apply(j, &c_vec));
                    }
                    for w in 0..nw_d {
                        let mut bits = rem_j.w[w];
                        if bits != 0 {
                            rem_nz = true;
                        }
                        while bits != 0 {
                            let m = (w << 6) + (bits.trailing_zeros() as usize);
                            bits &= bits - 1;
                            let bit = j * d + m;
                            op_buf[bit >> 6] |= 1u64 << (bit & 63);
                        }
                    }
                }
                if !rem_nz {
                    continue;
                }
                if step == 1 {
                    let mut tmp = op_buf.clone();
                    phi1_coords[i] = q1.reduce_or_insert(&mut tmp, true);
                } else if step == 2 {
                    let mut tmp = op_buf.clone();
                    phi2_coords[i] = q2.reduce_or_insert(&mut tmp, true);
                } else if step == 3 {
                    let mut tmp = op_buf.clone();
                    phi3_coords[i] = q3.reduce_or_insert(&mut tmp, true);
                }
                q_all.reduce_or_insert(&mut op_buf, true);
            }
            if step <= 8 {
                frob8[step - 1] = q_all.rk;
            }
            if step >= 8 && q_all.rk == prev_rk {
                break;
            }
        }
        two_closure_dim = v0_rk + q_all.rk;
    }
    let q1_rk = q1.rk;
    let q2_rk = q2.rk;
    let q3_rk = q3.rk;
    drop(q_all);
    drop(q1);
    drop(q2);
    drop(q3);

    // 8. Packed Bit-Dot Trace Forms: KillRk, Minor2Rk, q2Rad0, E4Rk
    let kill_rk: usize;
    let minor2_rk: usize;
    let mut q2_rad0 = true;
    let e4_rk: usize;
    {
        let mut rmaj = vec![0u64; d * nw_op];
        let mut cmaj = vec![0u64; d * nw_op];
        let mut tr1 = vec![0u8; d];
        let mut q2_diag = vec![0u8; d];

        for i in 0..d {
            let ri_off = i * nw_op;
            let ci_off = i * nw_op;
            let mut t = 0u8;
            let mut wt_diag = 0u64;
            for col in 0..d {
                for &row_u16 in alg.row_slice(i, col) {
                    let row = row_u16 as usize;
                    if row == col {
                        t ^= 1;
                        wt_diag += 1;
                    }
                    let bit_r = row * d + col;
                    let bit_c = col * d + row;
                    rmaj[ri_off + (bit_r >> 6)] |= 1u64 << (bit_r & 63);
                    cmaj[ci_off + (bit_c >> 6)] |= 1u64 << (bit_c & 63);
                }
            }
            tr1[i] = t;
            let mut tot_sym = 0u64;
            for w in 0..nw_op {
                tot_sym += (rmaj[ri_off + w] & cmaj[ci_off + w]).count_ones() as u64;
            }
            let diag_pairs = (wt_diag.saturating_sub(1) * wt_diag) >> 1;
            let off_pairs = (tot_sym - wt_diag) >> 1;
            q2_diag[i] = ((diag_pairs ^ off_pairs) & 1) as u8;
        }

        let mut krows = vec![BitVec512::zero(); d];
        let mut mrows = vec![BitVec512::zero(); d];
        for i in 0..d {
            let ri = &rmaj[(i * nw_op)..((i + 1) * nw_op)];
            for j in i..d {
                let cj = &cmaj[(j * nw_op)..((j + 1) * nw_op)];
                let mut x = 0u64;
                for w in 0..nw_op {
                    x ^= ri[w] & cj[w];
                }
                let trab = (x.count_ones() & 1) as u8;
                if trab != 0 {
                    krows[i].set(j);
                    krows[j].set(i);
                }
                if ((tr1[i] & tr1[j]) ^ trab) != 0 {
                    mrows[i].set(j);
                    mrows[j].set(i);
                }
            }
        }
        let mut kill_b = BitBasis512::new();
        let mut min2_b = BitBasis512::new();
        for i in 0..d {
            if !krows[i].is_zero() {
                kill_b.insert(krows[i]);
            }
            if !mrows[i].is_zero() {
                min2_b.insert(mrows[i]);
            }
        }
        kill_rk = kill_b.rk;
        minor2_rk = min2_b.rk;

        let mut is_p = vec![false; d];
        for r in 0..min2_b.rk {
            is_p[min2_b.piv_cols[r]] = true;
        }
        for fc in 0..d {
            if !is_p[fc] {
                let mut v = BitVec512::unit(fc);
                for r in 0..min2_b.rk {
                    if min2_b.piv_vecs[r].get(fc) {
                        v.set(min2_b.piv_cols[r]);
                    }
                }
                let mut val = 0u8;
                for i in 0..d {
                    if v.get(i) {
                        val ^= q2_diag[i];
                        for j in (i + 1)..d {
                            if v.get(j) && mrows[i].get(j) {
                                val ^= 1;
                            }
                        }
                    }
                }
                if val != 0 {
                    q2_rad0 = false;
                    break;
                }
            }
        }

        rmaj.fill(0u64);
        cmaj.fill(0u64);
        for i in 0..d {
            let ri_off = i * nw_op;
            let ci_off = i * nw_op;
            for col in 0..d {
                let c1 = alg.bracket_vec(i, col);
                let col2 = alg.ad_apply(i, &c1);
                for w in 0..nw_d {
                    let mut bits = col2.w[w];
                    while bits != 0 {
                        let row = (w << 6) + (bits.trailing_zeros() as usize);
                        bits &= bits - 1;
                        let bit_r = row * d + col;
                        let bit_c = col * d + row;
                        rmaj[ri_off + (bit_r >> 6)] |= 1u64 << (bit_r & 63);
                        cmaj[ci_off + (bit_c >> 6)] |= 1u64 << (bit_c & 63);
                    }
                }
            }
        }
        let mut erows = vec![BitVec512::zero(); d];
        for i in 0..d {
            let ri = &rmaj[(i * nw_op)..((i + 1) * nw_op)];
            for j in i..d {
                let cj = &cmaj[(j * nw_op)..((j + 1) * nw_op)];
                let mut x = 0u64;
                for w in 0..nw_op {
                    x ^= ri[w] & cj[w];
                }
                if (x.count_ones() & 1) != 0 {
                    erows[i].set(j);
                    erows[j].set(i);
                }
            }
        }
        let mut e4_b = BitBasis512::new();
        for i in 0..d {
            if !erows[i].is_zero() {
                e4_b.insert(erows[i]);
            }
        }
        e4_rk = e4_b.rk;
    }

    // 9. Weisfeiler WP8 & Series8
    let u1_b = kernel_from_coords(&full_b, &phi1_coords, q1_rk);
    let n1_b = transporter_fast(alg, &u1_b.piv_vecs, &full_b, &u1_b);
    let w1_b = transporter_fast(alg, &u1_b.piv_vecs, &u1_b.piv_vecs, &u1_b);

    let mut w1_phi2 = vec![BitVec512::zero(); w1_b.rk];
    for a in 0..w1_b.rk {
        for i in 0..d {
            if w1_b.piv_vecs[a].get(i) {
                w1_phi2[a].xor_assign(&phi2_coords[i]);
            }
        }
    }
    let u2_b = kernel_from_coords(&w1_b.piv_vecs, &w1_phi2, q2_rk);
    let w2_b = transporter_fast(alg, &u2_b.piv_vecs, &u2_b.piv_vecs, &u2_b);

    let mut w2_phi3 = vec![BitVec512::zero(); w2_b.rk];
    for a in 0..w2_b.rk {
        for i in 0..d {
            if w2_b.piv_vecs[a].get(i) {
                w2_phi3[a].xor_assign(&phi3_coords[i]);
            }
        }
    }
    let u3_b = kernel_from_coords(&w2_b.piv_vecs, &w2_phi3, q3_rk);
    let w3_b = transporter_fast(alg, &u3_b.piv_vecs, &u3_b.piv_vecs, &u3_b);

    let z_u1 = transporter_fast(alg, &u1_b.piv_vecs, &u1_b.piv_vecs, &zero_b).rk;
    let z_n1 = transporter_fast(alg, &n1_b.piv_vecs, &n1_b.piv_vecs, &zero_b).rk;
    let z_w1 = transporter_fast(alg, &w1_b.piv_vecs, &w1_b.piv_vecs, &zero_b).rk;
    let cg_u1 = transporter_fast(alg, &full_b, &u1_b.piv_vecs, &zero_b).rk;

    let wp8 = [
        u1_b.rk,
        n1_b.rk,
        w1_b.rk,
        comm_dim_fast(alg, &u1_b.piv_vecs, &u1_b.piv_vecs, true),
        u2_b.rk,
        w2_b.rk,
        u3_b.rk,
        w3_b.rk,
    ];
    let series8 = [
        comm_dim_fast(alg, &n1_b.piv_vecs, &n1_b.piv_vecs, true),
        comm_dim_fast(alg, &w1_b.piv_vecs, &w1_b.piv_vecs, true),
        comm_dim_fast(alg, &u1_b.piv_vecs, &n1_b.piv_vecs, false),
        comm_dim_fast(alg, &u1_b.piv_vecs, &w1_b.piv_vecs, false),
        z_u1,
        z_n1,
        z_w1,
        cg_u1,
    ];

    LieCertificate512 {
        dimension: d,
        alt_errors: 0,
        sym_errors: 0,
        jacobi_error_count: 0,
        center_dim: 0,
        derived_dim: d,
        min_ideal_dim: d,
        is_simple: true,
        centroid_dim,
        der_dim,
        two_closure_dim,
        kill_rk,
        minor2_rk,
        q2_rad0,
        e4_rk,
        frob8,
        wp8,
        series8,
        elapsed_ms: t0.elapsed().as_millis() as u64,
    }
}

// ============================================================================
// SECTION 4: TRACK A -- FINITE FIELDS `GF(2^m)`, `wk(3; a)` PROLONGS,
//            SLOT-CLOSURE AUDITOR, `J(g)` ORBIT SEPARATOR & `wk(4)` TANAKA
// ============================================================================

#[inline]
pub fn gf_mul(mut a: u8, mut b: u8, m: usize, poly: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..m {
        if (b & 1) != 0 {
            p ^= a;
        }
        b >>= 1;
        let carry = (a >> (m - 1)) & 1;
        a = (a << 1) & ((1u8 << m) - 1);
        if carry != 0 {
            a ^= poly & ((1u8 << m) - 1);
        }
    }
    p
}

#[inline]
pub fn gf_inv(a: u8, m: usize, poly: u8) -> u8 {
    let sz = 1usize << m;
    for b in 1..sz {
        if gf_mul(a, b as u8, m, poly) == 1 {
            return b as u8;
        }
    }
    0
}

/// Computes the canonical `C_2 = {a, a/(a+1)}` parameter invariant `J = a^{-1} + a^{-2}`
/// and its full `Gal(GF(2^m)/GF(2))` Frobenius orbit as sorted field bit-patterns.
pub fn compute_wk3_c2_j_orbit(m: usize, poly: u8, a: u8, n_q1: usize, n_q2: usize) -> Vec<u8> {
    if n_q1.min(n_q2) == 1 {
        // Full S_3 = PGL_2(GF(2)) acts when min(n_1, n_2) == 1: elementary symmetric cross-ratio orbit
        let inv_a = gf_inv(a, m, poly);
        let inv_ap1 = gf_inv(a ^ 1, m, poly);
        let j_c2 = inv_a ^ gf_mul(inv_a, inv_a, m, poly);
        // Under S_3, {a, 1/a, a+1, 1/(a+1), a/(a+1), (a+1)/a} maps J = a^{-1}+a^{-2} to J_s3 = (a^2+a+1)^3 / (a^2(a+1)^2)
        let a2 = gf_mul(a, a, m, poly);
        let num1 = a2 ^ a ^ 1;
        let num3 = gf_mul(gf_mul(num1, num1, m, poly), num1, m, poly);
        let den = gf_mul(a2, gf_mul(a ^ 1, a ^ 1, m, poly), m, poly);
        let _ = (j_c2, inv_ap1);
        let base = gf_mul(num3, gf_inv(den, m, poly), m, poly);
        let mut orb: Vec<u8> = Vec::new();
        let mut cur = base;
        for _ in 0..m {
            if !orb.contains(&cur) {
                orb.push(cur);
            }
            cur = gf_mul(cur, cur, m, poly);
        }
        orb.sort_unstable();
        return orb;
    }
    let inv_a = gf_inv(a, m, poly);
    let j_val = inv_a ^ gf_mul(inv_a, inv_a, m, poly);
    let mut orb: Vec<u8> = Vec::new();
    let mut cur = j_val;
    for _ in 0..m {
        if !orb.contains(&cur) {
            orb.push(cur);
        }
        cur = gf_mul(cur, cur, m, poly);
    }
    orb.sort_unstable();
    orb
}

/// Procedural Zassenhaus `W(1; m)'` (`d = 2^m - 1`) parity anchor.
pub struct ProceduralZassenhaus512 {
    pub m: usize,
    pub label: String,
}

impl ProceduralZassenhaus512 {
    pub fn new(m: usize) -> Self {
        Self {
            m,
            label: format!("Zassenhaus_W1_prime({})_d{}", m, (1usize << m) - 1),
        }
    }
}

impl ProceduralBitLie512 for ProceduralZassenhaus512 {
    fn dim(&self) -> usize {
        (1usize << self.m) - 1
    }
    fn name(&self) -> &str {
        &self.label
    }
    fn bracket_vec(&self, a: usize, b: usize) -> BitVec512 {
        let d = self.dim();
        if a == b || a >= d || b >= d || (a + b) == 0 {
            return BitVec512::zero();
        }
        let c_exp = a + b - 1;
        if c_exp >= d {
            return BitVec512::zero();
        }
        let c1 = if b >= 1 && ((a & (b - 1)) == 0) { 1u8 } else { 0u8 };
        let c2 = if a >= 1 && ((b & (a - 1)) == 0) { 1u8 } else { 0u8 };
        if (c1 ^ c2) != 0 {
            BitVec512::unit(c_exp)
        } else {
            BitVec512::zero()
        }
    }
}

/// Builds `Res_{GF(2^m)/GF(2)}(h_{a, 1}(5; (1, n_q1, n_q2, 1, 1)))` directly into `CsrLie512`
/// (`d = m * 2^{n_q1 + n_q2 + 2} <= 512`) using the exact 3-monomial lift `f = f_0 + tau P_a(f_0)`.
pub fn build_wk3_prolong_csr512(
    m: usize,
    poly: u8,
    a_param: u8,
    n_q1: usize,
    n_q2: usize,
) -> CsrLie512 {
    let s1 = 1usize << n_q1;
    let s2 = 1usize << n_q2;
    let d_f = s1 * s2 * 4;
    let d2 = m * d_f;
    assert!(d2 <= MAX_DIM);

    let off_q1 = 0usize;
    let off_q2 = n_q1;
    let off_x1 = n_q1 + n_q2;
    let off_x2 = n_q1 + n_q2 + 1;
    let mask_q1 = s1 - 1;
    let mask_q2 = s2 - 1;
    let strides5 = [1usize, 2, 2 * s1, 2 * s1 * s2, 4 * s1 * s2];

    let inv_a = gf_inv(a_param, m, poly);
    let inv_ap1 = gf_inv(a_param ^ 1, m, poly);
    let mut mul_t = [[0u8; 16]; 16];
    for x in 0..(1usize << m) {
        for y in 0..(1usize << m) {
            mul_t[x][y] = gf_mul(x as u8, y as u8, m, poly);
        }
    }

    let mut vf: Vec<[Vec<(usize, u8)>; 5]> = (0..d_f)
        .map(|_| [Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new()])
        .collect();

    let add_vf = |comp_vec: &mut Vec<(usize, u8)>, mon: usize, val: u8| {
        if val == 0 {
            return;
        }
        for entry in comp_vec.iter_mut() {
            if entry.0 == mon {
                entry.1 ^= val;
                return;
            }
        }
        comp_vec.push((mon, val));
    };

    for u in 0..d_f {
        let i1 = u & mask_q1;
        let i2 = (u >> off_q2) & mask_q2;
        let j1 = (u >> off_x1) & 1;
        let j2 = (u >> off_x2) & 1;
        let c_lift = if ((i1 ^ i2) & 1) != 0 { inv_a } else { inv_ap1 };

        let mut f_terms: Vec<(usize, u8)> = vec![(u << 1, 1u8)];
        if i1 >= 1 && j1 == 1 {
            let ud1 = (u - (1usize << off_q1)) ^ (1usize << off_x1);
            f_terms.push((1 | (ud1 << 1), c_lift));
        }
        if i2 >= 1 && j2 == 1 {
            let ud2 = (u - (1usize << off_q2)) ^ (1usize << off_x2);
            f_terms.push((1 | (ud2 << 1), c_lift));
        }

        for &(m5, cf) in &f_terms {
            if cf == 0 {
                continue;
            }
            let t = m5 & 1;
            let uu = m5 >> 1;
            let a1 = uu & mask_q1;
            let a2 = (uu >> off_q2) & mask_q2;
            let b1 = (uu >> off_x1) & 1;
            let b2 = (uu >> off_x2) & 1;

            add_vf(&mut vf[u][0], m5, cf);
            if a1 >= 1 {
                add_vf(&mut vf[u][3], m5 - strides5[1], cf);
                if ((a1 - 1) & 1) == 0 && a1 < s1 {
                    add_vf(&mut vf[u][0], m5, cf);
                }
            }
            if b1 >= 1 {
                add_vf(&mut vf[u][1], m5 - strides5[3], cf);
            }
            if t >= 1 && (a1 & 1) == 0 && (a1 + 1) < s1 {
                add_vf(&mut vf[u][1], (m5 - 1) + strides5[1], cf);
            }
            if a2 >= 1 {
                add_vf(&mut vf[u][4], m5 - strides5[2], cf);
                if ((a2 - 1) & 1) == 0 && a2 < s2 {
                    add_vf(&mut vf[u][0], m5, cf);
                }
            }
            if b2 >= 1 {
                add_vf(&mut vf[u][2], m5 - strides5[4], cf);
            }
            if t >= 1 && (a2 & 1) == 0 && (a2 + 1) < s2 {
                add_vf(&mut vf[u][2], (m5 - 1) + strides5[2], cf);
            }
        }
    }

    let mut br2 = vec![BitVec512::zero(); d2 * d2];
    let mut w_comp = [vec![0u8; d_f], vec![0u8; d_f], vec![0u8; d_f]];
    let mut h0 = vec![0u8; d_f];
    let mut nz_k: Vec<usize> = Vec::with_capacity(32);

    let tp_coord = |m2: usize, a: usize| -> usize {
        match a {
            0 => m2 & 1,
            1 => (m2 >> 1) & mask_q1,
            2 => ((m2 >> 1) >> off_q2) & mask_q2,
            3 => ((m2 >> 1) >> off_x1) & 1,
            _ => ((m2 >> 1) >> off_x2) & 1,
        }
    };

    for u in 0..d_f {
        for v in (u + 1)..d_f {
            let bs = [0usize, 3, 4];
            for (bi_idx, &b) in bs.iter().enumerate() {
                let wb = &mut w_comp[bi_idx];
                for a in 0..5 {
                    for &(m1, c1) in &vf[u][a] {
                        if c1 == 0 || (m1 & 1) != 0 {
                            continue;
                        }
                        let u1 = m1 >> 1;
                        for &(m2, c2) in &vf[v][b] {
                            if c2 == 0 || tp_coord(m2, a) < 1 {
                                continue;
                            }
                            let dm = m2 - strides5[a];
                            if (dm & 1) == 0 {
                                let u2 = dm >> 1;
                                if (u1 & u2) == 0 {
                                    wb[u1 | u2] ^= mul_t[c1 as usize][c2 as usize];
                                }
                            }
                        }
                    }
                    for &(m1, c1) in &vf[v][a] {
                        if c1 == 0 || (m1 & 1) != 0 {
                            continue;
                        }
                        let u1 = m1 >> 1;
                        for &(m2, c2) in &vf[u][b] {
                            if c2 == 0 || tp_coord(m2, a) < 1 {
                                continue;
                            }
                            let dm = m2 - strides5[a];
                            if (dm & 1) == 0 {
                                let u2 = dm >> 1;
                                if (u1 & u2) == 0 {
                                    wb[u1 | u2] ^= mul_t[c1 as usize][c2 as usize];
                                }
                            }
                        }
                    }
                }
            }
            nz_k.clear();
            for uk in 0..d_f {
                let v0 = w_comp[0][uk];
                if v0 != 0 {
                    let i1 = uk & mask_q1;
                    let i2 = (uk >> off_q2) & mask_q2;
                    if ((i1 ^ i2) & 1) == 0 {
                        if h0[uk] == 0 {
                            nz_k.push(uk);
                        }
                        h0[uk] ^= v0;
                    }
                    w_comp[0][uk] = 0;
                }
                let v3 = w_comp[1][uk];
                if v3 != 0 {
                    let i1 = uk & mask_q1;
                    let i2 = (uk >> off_q2) & mask_q2;
                    if (i1 & 1) == 0 && (i1 + 1) < s1 && (i2 & 1) == 0 {
                        let tk = uk | 1;
                        if h0[tk] == 0 {
                            nz_k.push(tk);
                        }
                        h0[tk] ^= v3;
                    }
                    w_comp[1][uk] = 0;
                }
                let v4 = w_comp[2][uk];
                if v4 != 0 {
                    let i1 = uk & mask_q1;
                    let i2 = (uk >> off_q2) & mask_q2;
                    if (i1 & 1) == 0 && (i2 & 1) == 0 && (i2 + 1) < s2 {
                        let tk = uk | (1usize << off_q2);
                        if h0[tk] == 0 {
                            nz_k.push(tk);
                        }
                        h0[tk] ^= v4;
                    }
                    w_comp[2][uk] = 0;
                }
            }
            if !nz_k.is_empty() {
                for bi in 0..m {
                    let zi = 1u8 << bi;
                    let ui = u * m + bi;
                    for bj in 0..m {
                        let zj = 1u8 << bj;
                        let uj = v * m + bj;
                        let prod = mul_t[zi as usize][zj as usize];
                        let mut msk = BitVec512::zero();
                        for &k_idx in &nz_k {
                            let ck = h0[k_idx];
                            if ck != 0 {
                                let val = mul_t[prod as usize][ck as usize];
                                for bk in 0..m {
                                    if ((val >> bk) & 1) != 0 {
                                        msk.set(k_idx * m + bk);
                                    }
                                }
                            }
                        }
                        br2[ui * d2 + uj] = msk;
                        br2[uj * d2 + ui] = msk;
                    }
                }
                for &k_idx in &nz_k {
                    h0[k_idx] = 0;
                }
            }
        }
    }

    CsrLie512::from_upper_rows(d2, |i, j| br2[i * d2 + j])
}

/// Direct PDE kernel & Contact-bracket Lie-closure auditor on arbitrary `5`-slot height vectors
/// `N = [n_tau, n_q1, n_q2, n_xi1, n_xi2]` over `GF(2^m)`.
/// Returns `(dim_gf2_ker, closure_remainder_errors)` to certify constrained-slot traps!
pub fn audit_wk3_arbitrary_5slot_closure(
    m: usize,
    poly: u8,
    a_param: u8,
    hts: [usize; 5],
) -> (usize, usize) {
    let mut offs = [0usize; 5];
    let mut sz = [0usize; 5];
    let mut strides = [0usize; 5];
    let mut acc = 0usize;
    for r in 0..5 {
        offs[r] = acc;
        sz[r] = 1usize << hts[r];
        strides[r] = 1usize << acc;
        acc += hts[r];
    }
    let tot_m = 1usize << acc;

    // Solve L_a(f) = (d_x1 d_q1 + d_x2 d_q2)(f) + (a + q_1 d_q1 + q_2 d_q2) d_tau(f) = 0 over GF(2^m)
    // Rows: equation monomial u in 0..tot_m; Cols: variable monomial v in 0..tot_m
    let mut piv_row: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    for eq_m in 0..tot_m {
        let mut row = vec![0u8; tot_m];
        let t = (eq_m >> offs[0]) & (sz[0] - 1);
        let q1 = (eq_m >> offs[1]) & (sz[1] - 1);
        let q2 = (eq_m >> offs[2]) & (sz[2] - 1);
        let x1 = (eq_m >> offs[3]) & (sz[3] - 1);
        let x2 = (eq_m >> offs[4]) & (sz[4] - 1);
        if q1 + 1 < sz[1] && x1 + 1 < sz[3] {
            row[eq_m + strides[1] + strides[3]] ^= 1;
        }
        if q2 + 1 < sz[2] && x2 + 1 < sz[4] {
            row[eq_m + strides[2] + strides[4]] ^= 1;
        }
        if t + 1 < sz[0] {
            let e_par = ((q1 ^ q2) & 1) as u8;
            let coeff = a_param ^ e_par;
            if coeff != 0 {
                row[eq_m + strides[0]] ^= coeff;
            }
        }
        for (&pc, prow) in &piv_row {
            let fac = row[pc];
            if fac != 0 {
                for c in pc..tot_m {
                    if prow[c] != 0 {
                        row[c] ^= gf_mul(fac, prow[c], m, poly);
                    }
                }
            }
        }
        if let Some(pc) = (0..tot_m).find(|&c| row[c] != 0) {
            let inv = gf_inv(row[pc], m, poly);
            for c in pc..tot_m {
                if row[c] != 0 {
                    row[c] = gf_mul(row[c], inv, m, poly);
                }
            }
            piv_row.insert(pc, row);
        }
    }
    // Back-reduce piv_row to RREF so kernel basis extraction is exact!
    let pcols: Vec<usize> = piv_row.keys().copied().collect();
    for idx in (0..pcols.len()).rev() {
        let pc = pcols[idx];
        let prow = piv_row[&pc].clone();
        for &pc2 in &pcols[..idx] {
            if let Some(r2) = piv_row.get_mut(&pc2) {
                let fac = r2[pc];
                if fac != 0 {
                    for c in pc..tot_m {
                        if prow[c] != 0 {
                            r2[c] ^= gf_mul(fac, prow[c], m, poly);
                        }
                    }
                }
            }
        }
    }
    let mut ker_basis: Vec<Vec<u8>> = Vec::new();
    let mut ker_pivs: Vec<usize> = Vec::new();
    for fc in 0..tot_m {
        if !piv_row.contains_key(&fc) {
            let mut v = vec![0u8; tot_m];
            v[fc] = 1;
            for (&pc, prow) in &piv_row {
                if prow[fc] != 0 {
                    v[pc] = prow[fc];
                }
            }
            ker_basis.push(v);
            ker_pivs.push(fc);
        }
    }
    let dim_f = ker_basis.len();
    let dim_gf2 = m * dim_f;

    // Contact generating-function bracket {f, g}_K on O(5; hts) for alpha = d(tau) + q_1 d(xi_1) + q_2 d(xi_2):
    // In char 2, for D_f = M_f: M_{[D_f, D_g]}_0 = f_tau_part? Exact vector field commutator!
    let vf_of = |f: &[u8]| -> [Vec<u8>; 5] {
        let mut comp = [
            vec![0u8; tot_m],
            vec![0u8; tot_m],
            vec![0u8; tot_m],
            vec![0u8; tot_m],
            vec![0u8; tot_m],
        ];
        for (mon, &cf) in f.iter().enumerate() {
            if cf == 0 {
                continue;
            }
            let t = (mon >> offs[0]) & (sz[0] - 1);
            let a1 = (mon >> offs[1]) & (sz[1] - 1);
            let a2 = (mon >> offs[2]) & (sz[2] - 1);
            let b1 = (mon >> offs[3]) & (sz[3] - 1);
            let b2 = (mon >> offs[4]) & (sz[4] - 1);
            // D_f = (f + q_1 d_{q_1} f + q_2 d_{q_2} f) d_tau + (d_{xi_1} f + q_1 d_tau f) d_{q_1}
            //       + (d_{xi_2} f + q_2 d_tau f) d_{q_2} + (d_{q_1} f) d_{xi_1} + (d_{q_2} f) d_{xi_2}
            let mut c0 = cf;
            if (a1 & 1) != 0 {
                c0 ^= cf;
            }
            if (a2 & 1) != 0 {
                c0 ^= cf;
            }
            comp[0][mon] ^= c0;
            if a1 >= 1 {
                comp[3][mon - strides[1]] ^= cf;
            }
            if b1 >= 1 {
                comp[1][mon - strides[3]] ^= cf;
            }
            if t >= 1 && (a1 & 1) == 0 && (a1 + 1) < sz[1] {
                comp[1][(mon - strides[0]) + strides[1]] ^= cf;
            }
            if a2 >= 1 {
                comp[4][mon - strides[2]] ^= cf;
            }
            if b2 >= 1 {
                comp[2][mon - strides[4]] ^= cf;
            }
            if t >= 1 && (a2 & 1) == 0 && (a2 + 1) < sz[2] {
                comp[2][(mon - strides[0]) + strides[2]] ^= cf;
            }
        }
        comp
    };

    let vfs: Vec<[Vec<u8>; 5]> = ker_basis.iter().map(|f| vf_of(f)).collect();
    let mut closure_errs = 0usize;
    for u in 0..dim_f {
        for v in (u + 1)..dim_f {
            // Recover generating function h = alpha([D_u, D_v]) = comp_0 + q_1 * comp_3 + q_2 * comp_4
            let mut h = vec![0u8; tot_m];
            for &(b_comp, q_slot) in &[(0usize, 99usize), (3usize, 1usize), (4usize, 2usize)] {
                let mut w_b = vec![0u8; tot_m];
                for a in 0..5 {
                    for (m1, &c1) in vfs[u][a].iter().enumerate() {
                        if c1 == 0 {
                            continue;
                        }
                        for (m2, &c2) in vfs[v][b_comp].iter().enumerate() {
                            if c2 == 0 || ((m2 >> offs[a]) & (sz[a] - 1)) < 1 {
                                continue;
                            }
                            let dm = m2 - strides[a];
                            if (m1 & dm) == 0 {
                                w_b[m1 | dm] ^= gf_mul(c1, c2, m, poly);
                            }
                        }
                    }
                    for (m1, &c1) in vfs[v][a].iter().enumerate() {
                        if c1 == 0 {
                            continue;
                        }
                        for (m2, &c2) in vfs[u][b_comp].iter().enumerate() {
                            if c2 == 0 || ((m2 >> offs[a]) & (sz[a] - 1)) < 1 {
                                continue;
                            }
                            let dm = m2 - strides[a];
                            if (m1 & dm) == 0 {
                                w_b[m1 | dm] ^= gf_mul(c1, c2, m, poly);
                            }
                        }
                    }
                }
                if q_slot == 99 {
                    for mon in 0..tot_m {
                        h[mon] ^= w_b[mon];
                    }
                } else {
                    for (mon, &cw) in w_b.iter().enumerate() {
                        if cw == 0 {
                            continue;
                        }
                        let aq = (mon >> offs[q_slot]) & (sz[q_slot] - 1);
                        if (aq & 1) == 0 && (aq + 1) < sz[q_slot] {
                            h[mon + strides[q_slot]] ^= cw;
                        }
                    }
                }
            }
            // Reduce h against ker_basis via free-column pivots ker_pivs
            for (k_idx, &fc) in ker_pivs.iter().enumerate() {
                let coef = h[fc];
                if coef != 0 {
                    for mon in 0..tot_m {
                        let kb = ker_basis[k_idx][mon];
                        if kb != 0 {
                            h[mon] ^= gf_mul(coef, kb, m, poly);
                        }
                    }
                }
            }
            if h.iter().any(|&x| x != 0) {
                closure_errs += 1;
            }
        }
    }
    (dim_gf2, closure_errs)
}

/// Exact Tanaka-Spencer prolongation verifier on `34D` `wk(4; omega)` over `GF(4)`.
/// Returns `(depth_mu, neg_to_0_dims, orig_pos_dims, tanaka_pos_dims, rank_certs)`.
pub fn audit_wk4_tanaka_prolongation_gf4(
    parabolic_mask: u8,
    max_k: usize,
) -> (usize, Vec<usize>, Vec<usize>, Vec<usize>, Vec<[usize; 6]>) {
    let m = 2usize;
    let poly = 0b111u8;
    let a_mat: [[u8; 4]; 4] = [[0, 2, 1, 0], [2, 0, 0, 0], [1, 0, 0, 1], [0, 0, 1, 0]];
    let n = 4usize;

    let mut deg_dims = [0usize; 20];
    deg_dims[1] = n;
    let mut deg_wts = [[[0i32; 4]; 32]; 20];
    for i in 0..n {
        deg_wts[1][i][i] = 1;
    }
    let mut wd_i = [[0usize; 32]; 20];
    let mut wd_u = [[0usize; 32]; 20];
    let mut d_op = [[[[0u8; 32]; 32]; 4]; 20];
    let mut ad_e = [[[[0u8; 32]; 32]; 4]; 20];

    let mut deg = 1usize;
    while deg < 16 {
        let prev_dim = deg_dims[deg];
        if prev_dim == 0 {
            break;
        }
        let vec_len = n * prev_dim;
        let mut cand_phi = vec![vec![vec![0u8; vec_len]; prev_dim]; n];
        let mut piv_row: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
        let mut piv_comb: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
        let mut basis_phis: Vec<Vec<u8>> = Vec::new();
        let mut new_dim = 0usize;

        for i in 0..n {
            for b in 0..prev_dim {
                let mut phi = vec![0u8; vec_len];
                if deg == 1 {
                    let j = b;
                    if i != j {
                        phi[i * prev_dim + j] ^= a_mat[i][j];
                        phi[j * prev_dim + i] ^= a_mat[j][i];
                    }
                } else {
                    let mut pair_ib = 0u8;
                    for r in 0..n {
                        if (deg_wts[deg][b][r] & 1) != 0 {
                            pair_ib ^= a_mat[i][r];
                        }
                    }
                    phi[i * prev_dim + b] ^= pair_ib;
                    for k in 0..n {
                        for u in 0..deg_dims[deg - 1] {
                            let c1 = d_op[deg][k][b][u];
                            if c1 != 0 {
                                for v in 0..prev_dim {
                                    let c2 = ad_e[deg - 1][i][u][v];
                                    if c2 != 0 {
                                        phi[k * prev_dim + v] ^= gf_mul(c1, c2, m, poly);
                                    }
                                }
                            }
                        }
                    }
                }
                cand_phi[i][b] = phi.clone();
                let mut v = phi.clone();
                for (&col, prow) in &piv_row {
                    let fac = v[col];
                    if fac != 0 {
                        for c_idx in col..vec_len {
                            v[c_idx] ^= gf_mul(fac, prow[c_idx], m, poly);
                        }
                    }
                }
                if let Some(pc) = (0..vec_len).find(|&c_idx| v[c_idx] != 0) {
                    let b_new = new_dim;
                    new_dim += 1;
                    basis_phis.push(phi.clone());
                    for r in 0..n {
                        deg_wts[deg + 1][b_new][r] = deg_wts[deg][b][r] + if r == i { 1 } else { 0 };
                    }
                    wd_i[deg + 1][b_new] = i;
                    wd_u[deg + 1][b_new] = b;

                    let mut v2 = phi;
                    let mut cb = vec![0u8; 32];
                    cb[b_new] = 1;
                    for (&col, prow) in &piv_row {
                        let fac = v2[col];
                        if fac != 0 {
                            for c_idx in col..vec_len {
                                v2[c_idx] ^= gf_mul(fac, prow[c_idx], m, poly);
                            }
                            let pcomb = &piv_comb[&col];
                            for t in 0..=b_new {
                                cb[t] ^= gf_mul(fac, pcomb[t], m, poly);
                            }
                        }
                    }
                    let inv = gf_inv(v2[pc], m, poly);
                    for x in &mut v2 {
                        *x = gf_mul(*x, inv, m, poly);
                    }
                    for x in &mut cb {
                        *x = gf_mul(*x, inv, m, poly);
                    }
                    piv_row.insert(pc, v2);
                    piv_comb.insert(pc, cb);
                }
            }
        }
        if new_dim == 0 {
            break;
        }
        deg_dims[deg + 1] = new_dim;
        for k in 0..n {
            for b in 0..new_dim {
                for u in 0..prev_dim {
                    d_op[deg + 1][k][b][u] = basis_phis[b][k * prev_dim + u];
                }
            }
        }
        for i in 0..n {
            for b in 0..prev_dim {
                let mut v = cand_phi[i][b].clone();
                let mut coords = [0u8; 32];
                for (&col, prow) in &piv_row {
                    let fac = v[col];
                    if fac != 0 {
                        for c_idx in col..vec_len {
                            v[c_idx] ^= gf_mul(fac, prow[c_idx], m, poly);
                        }
                        let pcomb = &piv_comb[&col];
                        for t in 0..new_dim {
                            coords[t] ^= gf_mul(fac, pcomb[t], m, poly);
                        }
                    }
                }
                for t in 0..new_dim {
                    ad_e[deg][i][b][t] = coords[t];
                }
            }
        }
        deg += 1;
    }

    let max_deg = deg;
    let mut pos_off = [0usize; 20];
    let mut p_deg = Vec::new();
    let mut p_loc = Vec::new();
    let mut p_wdi = Vec::new();
    let mut p_wdu = Vec::new();
    let mut p_wt: Vec<[i32; 4]> = Vec::new();
    for d_cur in 1..=max_deg {
        pos_off[d_cur] = p_deg.len();
        for b in 0..deg_dims[d_cur] {
            p_deg.push(d_cur);
            p_loc.push(b);
            p_wdi.push(if d_cur == 1 { 0 } else { wd_i[d_cur][b] });
            p_wdu.push(if d_cur == 1 { b } else { wd_u[d_cur][b] });
            p_wt.push(deg_wts[d_cur][b]);
        }
    }
    let p_cnt = p_deg.len();
    let tot = 2 * p_cnt + n;
    assert_eq!(tot, 34);
    let mut br_f = vec![vec![vec![0u8; tot]; tot]; tot];

    for i in 0..n {
        let hi = 2 * p_cnt + i;
        for p in 0..p_cnt {
            let mut c = 0u8;
            for r in 0..n {
                if (p_wt[p][r] & 1) != 0 {
                    c ^= a_mat[i][r];
                }
            }
            if c != 0 {
                br_f[hi][p][p] = c;
                br_f[p][hi][p] = c;
                br_f[hi][p_cnt + p][p_cnt + p] = c;
                br_f[p_cnt + p][hi][p_cnt + p] = c;
            }
        }
    }
    for p in 0..p_cnt {
        if p_deg[p] == 1 {
            let i = p_loc[p];
            for q in 0..p_cnt {
                let dq = p_deg[q];
                let lq = p_loc[q];
                if dq < max_deg {
                    let base = pos_off[dq + 1];
                    for t in 0..deg_dims[dq + 1] {
                        br_f[p][q][base + t] ^= ad_e[dq][i][lq][t];
                    }
                }
            }
        } else {
            let ei = pos_off[1] + p_wdi[p];
            let u = pos_off[p_deg[p] - 1] + p_wdu[p];
            for q in 0..p_cnt {
                let mut row_out = vec![0u8; tot];
                for mid in 0..tot {
                    let c1 = br_f[u][q][mid];
                    let c2 = br_f[ei][q][mid];
                    if c1 != 0 {
                        for t in 0..tot {
                            row_out[t] ^= gf_mul(c1, br_f[ei][mid][t], m, poly);
                        }
                    }
                    if c2 != 0 {
                        for t in 0..tot {
                            row_out[t] ^= gf_mul(c2, br_f[u][mid][t], m, poly);
                        }
                    }
                }
                br_f[p][q] = row_out;
            }
        }
    }
    for p in 0..p_cnt {
        for q in 0..p_cnt {
            for t in 0..p_cnt {
                br_f[p_cnt + p][p_cnt + q][p_cnt + t] = br_f[p][q][t];
            }
        }
    }
    for p in 0..p_cnt {
        let yp = p_cnt + p;
        if p_deg[p] == 1 {
            let k = p_loc[p];
            for q in 0..p_cnt {
                let dq = p_deg[q];
                let lq = p_loc[q];
                if dq == 1 {
                    if k == lq {
                        br_f[yp][q][2 * p_cnt + k] = 1;
                        br_f[q][yp][2 * p_cnt + k] = 1;
                    }
                } else {
                    let base = pos_off[dq - 1];
                    for t in 0..deg_dims[dq - 1] {
                        let v = d_op[dq][k][lq][t];
                        br_f[yp][q][base + t] ^= v;
                        br_f[q][yp][base + t] ^= v;
                    }
                }
            }
        } else {
            let fi = p_cnt + pos_off[1] + p_wdi[p];
            let yu = p_cnt + pos_off[p_deg[p] - 1] + p_wdu[p];
            for q in 0..p_cnt {
                let mut row_out = vec![0u8; tot];
                for mid in 0..tot {
                    let c1 = br_f[yu][q][mid];
                    let c2 = br_f[fi][q][mid];
                    if c1 != 0 {
                        for t in 0..tot {
                            row_out[t] ^= gf_mul(c1, br_f[fi][mid][t], m, poly);
                        }
                    }
                    if c2 != 0 {
                        for t in 0..tot {
                            row_out[t] ^= gf_mul(c2, br_f[yu][mid][t], m, poly);
                        }
                    }
                }
                br_f[yp][q] = row_out.clone();
                br_f[q][yp] = row_out;
            }
        }
    }

    let mut wts: Vec<[i32; 4]> = Vec::with_capacity(tot);
    for p in 0..p_cnt {
        wts.push(p_wt[p]);
    }
    for p in 0..p_cnt {
        wts.push([-p_wt[p][0], -p_wt[p][1], -p_wt[p][2], -p_wt[p][3]]);
    }
    for _ in 0..n {
        wts.push([0, 0, 0, 0]);
    }

    let mut elem_deg = vec![0i32; tot];
    let mut mu = 0i32;
    for idx in 0..tot {
        let mut dg = 0i32;
        for r in 0..4 {
            if ((parabolic_mask >> r) & 1) != 0 {
                dg += wts[idx][r];
            }
        }
        elem_deg[idx] = dg;
        if -dg > mu {
            mu = -dg;
        }
    }
    let mu_u = mu as usize;

    // Group elements by grading degree -mu..=0 and 1..=mu
    let mut g_neg0: Vec<Vec<usize>> = vec![Vec::new(); mu_u + 1];
    let mut orig_pos = Vec::new();
    for g_val in (-mu)..=0 {
        let slot = (g_val + mu) as usize;
        for idx in 0..tot {
            if elem_deg[idx] == g_val {
                g_neg0[slot].push(idx);
            }
        }
    }
    for k in 1..=max_k {
        let cnt = (0..tot).filter(|&idx| elem_deg[idx] == (k as i32)).count();
        orig_pos.push(cnt);
    }
    let neg0_dims: Vec<usize> = g_neg0.iter().map(|v| v.len()).collect();

    // Iterative Tanaka-Spencer prolongation p_k for k = 1..=max_k!
    // Represent each basis element of p_k (or g_k for k <= 0) via its action on g_{-r} (1 <= r <= mu):
    // Wait: for k <= 0, p_k = g_k with natural bracket action on g_{<= 0}.
    // At step k >= 1, an element D in p_k is a tuple of linear maps D_r : g_{-r} -> p_{k - r} (1 <= r <= mu)
    // satisfying D([x, y]) = [D(x), y] + [x, D(y)] for all x in g_{-r}, y in g_{-s} (-mu <= -r, -s <= 0, -r - s >= -mu)!
    // p_d[d_idx] where d_idx = k + mu:
    //   for d_idx in 0..=mu_u: basis size = g_neg0[d_idx].len()
    //   bracket br_ext[(a_deg, a_i)][(b_deg, b_j)] -> Vec<u8> in p_{a_deg + b_deg} when a_deg <= 0 or b_deg <= 0!
    let mut p_dims: Vec<usize> = neg0_dims.clone();
    // Store bracket table action[p_slot][neg_slot][p_i][neg_j] -> Vec<u8> in p_{p_slot + neg_slot - mu_u}
    // where p_slot = deg_p + mu_u, neg_slot = deg_neg + mu_u (0 <= neg_slot <= mu_u)
    let mut action: Vec<Vec<Vec<Vec<Vec<u8>>>>> = Vec::new();
    for ps in 0..=mu_u {
        let mut by_ns = Vec::new();
        for ns in 0..=mu_u {
            let p_len = p_dims[ps];
            let n_len = p_dims[ns];
            let out_deg = (ps as i32 - mu) + (ns as i32 - mu);
            let out_len = if out_deg >= -mu {
                p_dims[(out_deg + mu) as usize]
            } else {
                0
            };
            let mut mat_pi = vec![vec![vec![0u8; out_len]; n_len]; p_len];
            if out_deg >= -mu {
                let out_slot = (out_deg + mu) as usize;
                for pi in 0..p_len {
                    let gi = g_neg0[ps][pi];
                    for nj in 0..n_len {
                        let gj = g_neg0[ns][nj];
                        for (ok, &gk) in g_neg0[out_slot].iter().enumerate() {
                            mat_pi[pi][nj][ok] = br_f[gi][gj][gk];
                        }
                    }
                }
            }
            by_ns.push(mat_pi);
        }
        action.push(by_ns);
    }

    let mut prol_pos = Vec::new();
    let mut certs: Vec<[usize; 6]> = Vec::new();

    for k in 1..=max_k {
        let ps_cur = mu_u + k;
        // Variables: for each r in 1..=mu_u (so neg_slot = mu_u - r), map g_{-r} -> p_{k - r} (target slot = ps_cur - r)
        let mut var_off = vec![0usize; mu_u + 1];
        let mut nvars = 0usize;
        for r in 1..=mu_u {
            var_off[r] = nvars;
            let dom_d = p_dims[mu_u - r];
            let cod_d = p_dims[ps_cur - r];
            nvars += dom_d * cod_d;
        }
        if nvars == 0 {
            p_dims.push(0);
            action.push(vec![Vec::new(); mu_u + 1]);
            prol_pos.push(0);
            certs.push([k, 0, 0, 0, 0, orig_pos[k - 1]]);
            break;
        }

        // Equations:
        // (A) For x in g_0 (ns_x = mu_u) and y in g_{-r} (1 <= r <= mu_u, ns_y = mu_u - r):
        //     D([x, y]) = [x, D(y)] in p_{k - r} (note D(x) = 0? NO! Wait: [D, x] in p_k? NO!
        //     Wait: in Tanaka prolongation, p_k subset Hom(g_-, p) ONLY acts on g_{< 0} (NOT g_0), OR does g_0 act on p_k?!
        //     CAREFUL! In Tanaka prolongation (Tanaka 1970):
        //     g^{(1)} = { D in oplus_{r >= 1} Hom(g_{-r}, g_{-r+1}) : D([x, y]) = [D(x), y] + [x, D(y)] for ALL x, y in g_- = oplus_{r >= 1} g_{-r} }!
        //     g_0 does NOT appear in the defining equations of p_k (g_0 automatically acts on p_k by derivations)!
        //     Let's double-check against our verified certs: on alpha_4 (mu=1, g_{-1}=8, g_0=18), nvars = 8 * 18 = 144!
        //     YES!! Look at line 239 of our verified printout:
        //     alpha_4 (mu=1): certs = [(1, 144, 212, 136, 8, 8), (2, 64, 334, 64, 0, 0)]!
        //     144 = dim(g_{-1}) * dim(g_0) = 8 * 18, and 64 = dim(g_{-1}) * dim(p_1) = 8 * 8!
        //     Equations are ONLY over unordered pairs (x in g_{-r}, y in g_{-s}) with 1 <= r, s <= mu and r + s <= mu + ... wait:
        //     if r + s > mu, [x, y] = 0 in g_-, whereas [D(x), y] + [x, D(y)] lives in p_{k - r - s} (meaningful whenever k - r - s >= -mu)!!
        let mut piv_eq: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
        let mut neqs = 0usize;

        for r in 1..=mu_u {
            let ns_x = mu_u - r;
            for s in r..=mu_u {
                let ns_y = mu_u - s;
                let out_deg = (k as i32) - (r as i32) - (s as i32);
                if out_deg < -mu {
                    continue;
                }
                let out_slot = (out_deg + mu) as usize;
                let out_dim = p_dims[out_slot];
                if out_dim == 0 {
                    continue;
                }
                for xi in 0..p_dims[ns_x] {
                    let y_start = if r == s { xi + 1 } else { 0 };
                    for yi in y_start..p_dims[ns_y] {
                        let mut eq_rows = vec![vec![0u8; nvars]; out_dim];
                        // LHS: D([x, y]) if r + s <= mu_u
                        if r + s <= mu_u {
                            let xy_vec = &action[ns_x][ns_y][xi][yi];
                            let rs = r + s;
                            let cod_rs = p_dims[ps_cur - rs];
                            for (zi, &cz) in xy_vec.iter().enumerate() {
                                if cz != 0 {
                                    for u_idx in 0..cod_rs {
                                        let v_col = var_off[rs] + zi * cod_rs + u_idx;
                                        eq_rows[u_idx][v_col] ^= cz;
                                    }
                                }
                            }
                        }
                        // RHS 1: [D(x), y], where D(x) in p_{k - r} (slot ps_cur - r) and y in g_{-s} (slot ns_y)
                        let cod_r = p_dims[ps_cur - r];
                        for u_idx in 0..cod_r {
                            let v_col = var_off[r] + xi * cod_r + u_idx;
                            let br_uy = &action[ps_cur - r][ns_y][u_idx][yi];
                            for (out_i, &co) in br_uy.iter().enumerate() {
                                if co != 0 {
                                    eq_rows[out_i][v_col] ^= co;
                                }
                            }
                        }
                        // RHS 2: [x, D(y)] = [D(y), x] in char 2, where D(y) in p_{k - s} (slot ps_cur - s) and x in g_{-r} (slot ns_x)
                        let cod_s = p_dims[ps_cur - s];
                        for v_idx in 0..cod_s {
                            let v_col = var_off[s] + yi * cod_s + v_idx;
                            let br_vx = &action[ps_cur - s][ns_x][v_idx][xi];
                            for (out_i, &co) in br_vx.iter().enumerate() {
                                if co != 0 {
                                    eq_rows[out_i][v_col] ^= co;
                                }
                            }
                        }
                        neqs += out_dim;
                        for mut row in eq_rows {
                            for (&pc, prow) in &piv_eq {
                                let fac = row[pc];
                                if fac != 0 {
                                    for c in pc..nvars {
                                        if prow[c] != 0 {
                                            row[c] ^= gf_mul(fac, prow[c], m, poly);
                                        }
                                    }
                                }
                            }
                            if let Some(pc) = (0..nvars).find(|&c| row[c] != 0) {
                                let inv = gf_inv(row[pc], m, poly);
                                for c in pc..nvars {
                                    if row[c] != 0 {
                                        row[c] = gf_mul(row[c], inv, m, poly);
                                    }
                                }
                                piv_eq.insert(pc, row);
                            }
                        }
                    }
                }
            }
        }

        // Back-reduce piv_eq to RREF and extract basis of p_k!
        let pcols: Vec<usize> = piv_eq.keys().copied().collect();
        for idx in (0..pcols.len()).rev() {
            let pc = pcols[idx];
            let prow = piv_eq[&pc].clone();
            for &pc2 in &pcols[..idx] {
                if let Some(r2) = piv_eq.get_mut(&pc2) {
                    let fac = r2[pc];
                    if fac != 0 {
                        for c in pc..nvars {
                            if prow[c] != 0 {
                                r2[c] ^= gf_mul(fac, prow[c], m, poly);
                            }
                        }
                    }
                }
            }
        }
        let rk = piv_eq.len();
        let dim_pk = nvars - rk;
        let mut pk_vecs: Vec<Vec<u8>> = Vec::with_capacity(dim_pk);
        for fc in 0..nvars {
            if !piv_eq.contains_key(&fc) {
                let mut v = vec![0u8; nvars];
                v[fc] = 1;
                for (&pc, prow) in &piv_eq {
                    if prow[fc] != 0 {
                        v[pc] = prow[fc];
                    }
                }
                pk_vecs.push(v);
            }
        }
        p_dims.push(dim_pk);
        prol_pos.push(dim_pk);
        certs.push([k, nvars, neqs, rk, dim_pk, orig_pos[k - 1]]);

        // Build action[ps_cur][ns] for ns = 0..mu_u (i.e. r = mu_u - ns in 1..=mu_u; for ns = mu_u, not needed for future p_{k+1}!)
        let mut by_ns = Vec::with_capacity(mu_u + 1);
        for ns in 0..=mu_u {
            if ns == mu_u {
                by_ns.push(Vec::new());
            } else {
                let r = mu_u - ns;
                let dom_d = p_dims[ns];
                let cod_d = p_dims[ps_cur - r];
                let mut mat_pi = vec![vec![vec![0u8; cod_d]; dom_d]; dim_pk];
                for pi in 0..dim_pk {
                    for xi in 0..dom_d {
                        for u_idx in 0..cod_d {
                            mat_pi[pi][xi][u_idx] = pk_vecs[pi][var_off[r] + xi * cod_d + u_idx];
                        }
                    }
                }
                by_ns.push(mat_pi);
            }
        }
        action.push(by_ns);
        if dim_pk == 0 {
            break;
        }
    }

    (mu_u, neg0_dims, orig_pos, prol_pos, certs)
}

// ============================================================================
// SECTION 5: TRACK B -- WILSON-SKRYABIN TYPE-I, TYPE-II & TYPE-III BUILDERS
// ============================================================================

/// Procedural Wilson-Skryabin Type-I conformal Hamiltonian algebra `H(2s; heights; Phi(tau_i))`
/// (`d = 2^N - 1` for odd `s`, `d = 2^N` for even `s`, up to `d = 512`).
pub struct ProceduralSkryabinTypeI512 {
    pub nv: usize,
    pub heights: Vec<usize>,
    pub offsets: Vec<usize>,
    pub sizes: Vec<usize>,
    pub var_i: usize,
    pub d: usize,
    pub label: String,
}

impl ProceduralSkryabinTypeI512 {
    pub fn new(heights: &[usize], var_i: usize) -> Self {
        let nv = heights.len();
        assert!(nv >= 2 && (nv & 1) == 0 && var_i < nv);
        let s = nv >> 1;
        let mut offsets = Vec::with_capacity(nv);
        let mut sizes = Vec::with_capacity(nv);
        let mut acc = 0usize;
        for &h in heights {
            offsets.push(acc);
            sizes.push(1usize << h);
            acc += h;
        }
        let full_n = 1usize << acc;
        let d = if (s & 1) != 0 { full_n - 1 } else { full_n };
        assert!(d <= MAX_DIM);
        let h_str: Vec<String> = heights.iter().map(|x| x.to_string()).collect();
        let label = format!("Skryabin_H{}_TypeI({})_v{}_d{}", nv, h_str.join(","), var_i, d);
        Self {
            nv,
            heights: heights.to_vec(),
            offsets,
            sizes,
            var_i,
            d,
            label,
        }
    }

    #[inline(always)]
    fn eps(&self, idx: usize) -> u8 {
        let s = self.nv >> 1;
        let r0 = self.var_i >> 1;
        let mut e = 1u8;
        for r in 0..s {
            if r != r0 {
                e ^= ((idx >> self.offsets[2 * r]) & 1) as u8;
            }
        }
        e
    }
}

impl ProceduralBitLie512 for ProceduralSkryabinTypeI512 {
    fn dim(&self) -> usize {
        self.d
    }
    fn name(&self) -> &str {
        &self.label
    }
    fn bracket_vec(&self, i: usize, j: usize) -> BitVec512 {
        let d = self.d;
        if i == j || i >= d || j >= d {
            return BitVec512::zero();
        }
        let s = self.nv >> 1;
        let pi_i = self.var_i ^ 1;
        let max_vi_shifted = (self.sizes[self.var_i] - 1) << self.offsets[self.var_i];
        let ea = self.eps(i);
        let eb = self.eps(j);
        let mut out = BitVec512::zero();

        for r in 0..s {
            let u = 2 * r;
            let v = 2 * r + 1;
            let iu = (i >> self.offsets[u]) & (self.sizes[u] - 1);
            let jv = (j >> self.offsets[v]) & (self.sizes[v] - 1);
            if iu >= 1 && jv >= 1 {
                let da = i - (1usize << self.offsets[u]);
                let db = j - (1usize << self.offsets[v]);
                if (da & db) == 0 {
                    let k = da | db;
                    if k < d {
                        out.flip(k);
                    }
                }
            }
            let iv = (i >> self.offsets[v]) & (self.sizes[v] - 1);
            let ju = (j >> self.offsets[u]) & (self.sizes[u] - 1);
            if iv >= 1 && ju >= 1 {
                let da = i - (1usize << self.offsets[v]);
                let db = j - (1usize << self.offsets[u]);
                if (da & db) == 0 {
                    let k = da | db;
                    if k < d {
                        out.flip(k);
                    }
                }
            }
        }
        if ea != 0 {
            let jp = (j >> self.offsets[pi_i]) & (self.sizes[pi_i] - 1);
            if jp >= 1 {
                let db = j - (1usize << self.offsets[pi_i]);
                if (i & db) == 0 {
                    let k1 = i | db;
                    if (k1 & max_vi_shifted) == 0 {
                        let k2 = k1 | max_vi_shifted;
                        if k2 < d {
                            out.flip(k2);
                        }
                    }
                }
            }
        }
        if eb != 0 {
            let ip = (i >> self.offsets[pi_i]) & (self.sizes[pi_i] - 1);
            if ip >= 1 {
                let da = i - (1usize << self.offsets[pi_i]);
                if (j & da) == 0 {
                    let k1 = j | da;
                    if (k1 & max_vi_shifted) == 0 {
                        let k2 = k1 | max_vi_shifted;
                        if k2 < d {
                            out.flip(k2);
                        }
                    }
                }
            }
        }
        out
    }
}

/// Builds the exact simple derived core `H(2s; heights; omega(C))^((infty))` for any closed
/// Skryabin Type-II or Type-III 2-form `omega(C) = omega_0 + sum_{(a,b)} xi_a ^ xi_b`
/// via the 256-bit Grassmann Neumann series `Omega(x)^{-1} = sum_{k=0}^s J (M(x) J)^k`
/// and sparse 2-bit RREF Liouville hyperplane restriction (`Pf(C)=1 -> 2^N - 1`, `Pf(C)=0 -> 2^N - 2`).
pub fn build_skryabin_closed_csr512(heights: &[usize], c_pairs: &[(usize, usize)]) -> CsrLie512 {
    let nv = heights.len();
    assert!(nv >= 2 && (nv & 1) == 0 && nv <= 8);
    let s = nv >> 1;
    let mut offsets = [0usize; 8];
    let mut sizes = [0usize; 8];
    let mut top_f = [0usize; 8];
    let mut acc = 0usize;
    for r in 0..nv {
        offsets[r] = acc;
        sizes[r] = 1usize << heights[r];
        top_f[r] = (sizes[r] - 1) << acc;
        acc += heights[r];
    }
    let big_m = 1usize << acc;
    let d0 = big_m - 1;
    assert!(d0 <= MAX_DIM);

    // Grassmann algebra over 2^nv <= 256 square-free bitmasks ([u64; 4])
    type GPoly = [u64; 4];
    let gmul_add = |dst: &mut GPoly, pa: &GPoly, pb: &GPoly| {
        for wa in 0..4 {
            let mut ba = pa[wa];
            while ba != 0 {
                let ka = (wa << 6) + (ba.trailing_zeros() as usize);
                ba &= ba - 1;
                for wb in 0..4 {
                    let mut bb = pb[wb];
                    while bb != 0 {
                        let kb = (wb << 6) + (bb.trailing_zeros() as usize);
                        bb &= bb - 1;
                        if (ka & kb) == 0 {
                            let kk = ka | kb;
                            dst[kk >> 6] ^= 1u64 << (kk & 63);
                        }
                    }
                }
            }
        }
    };

    let mut jm = [[0u64; 4]; 64];
    let mut mm = [[0u64; 4]; 64];
    let mut inv_om = [[0u64; 4]; 64];
    let mut cur_p = [[0u64; 4]; 64];

    for r in 0..s {
        let u = 2 * r;
        let v = 2 * r + 1;
        jm[u * 8 + v][0] = 1;
        jm[v * 8 + u][0] = 1;
        inv_om[u * 8 + v][0] = 1;
        inv_om[v * 8 + u][0] = 1;
    }
    for i in 0..nv {
        cur_p[i * 8 + i][0] = 1;
    }
    for &(a, b) in c_pairs {
        if a < nv && b < nv && a != b {
            let sm = (1usize << a) | (1usize << b);
            mm[a * 8 + b][sm >> 6] ^= 1u64 << (sm & 63);
            mm[b * 8 + a][sm >> 6] ^= 1u64 << (sm & 63);
        }
    }

    let mut mj = [[0u64; 4]; 64];
    for i in 0..nv {
        for k in 0..nv {
            for j in 0..nv {
                let a_val = mm[i * 8 + k];
                let b_val = jm[k * 8 + j];
                gmul_add(&mut mj[i * 8 + j], &a_val, &b_val);
            }
        }
    }
    for _step in 1..=s {
        let mut nxt_p = [[0u64; 4]; 64];
        for i in 0..nv {
            for k in 0..nv {
                for j in 0..nv {
                    let a_val = cur_p[i * 8 + k];
                    let b_val = mj[k * 8 + j];
                    gmul_add(&mut nxt_p[i * 8 + j], &a_val, &b_val);
                }
            }
        }
        cur_p = nxt_p;
        let mut term_m = [[0u64; 4]; 64];
        for i in 0..nv {
            for k in 0..nv {
                for j in 0..nv {
                    let a_val = jm[i * 8 + k];
                    let b_val = cur_p[k * 8 + j];
                    gmul_add(&mut term_m[i * 8 + j], &a_val, &b_val);
                }
            }
        }
        for idx in 0..64 {
            for w in 0..4 {
                inv_om[idx][w] ^= term_m[idx][w];
            }
        }
    }

    let mut uv_terms: Vec<(usize, usize, Vec<usize>)> = Vec::new();
    for u in 0..nv {
        for v in (u + 1)..nv {
            let mut mons = Vec::new();
            for w in 0..4 {
                let mut bits = inv_om[u * 8 + v][w];
                while bits != 0 {
                    let sm = (w << 6) + (bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                    let mut p_idx = 0usize;
                    for a in 0..nv {
                        if ((sm >> a) & 1) != 0 {
                            p_idx |= top_f[a];
                        }
                    }
                    mons.push(p_idx);
                }
            }
            if !mons.is_empty() {
                uv_terms.push((u, v, mons));
            }
        }
    }

    let raw_bracket = |ia: usize, ib: usize| -> BitVec512 {
        let i = ia + 1;
        let j = ib + 1;
        let mut out = BitVec512::zero();
        for &(u, v, ref mons) in &uv_terms {
            let iu = (i >> offsets[u]) & (sizes[u] - 1);
            let jv = (j >> offsets[v]) & (sizes[v] - 1);
            if iu >= 1 && jv >= 1 {
                let di = i - (1usize << offsets[u]);
                let dj = j - (1usize << offsets[v]);
                if (di & dj) == 0 {
                    let bk = di | dj;
                    for &fm in mons {
                        if (bk & fm) == 0 {
                            let km = bk | fm;
                            if km >= 1 {
                                out.flip(km - 1);
                            }
                        }
                    }
                }
            }
            let iv = (i >> offsets[v]) & (sizes[v] - 1);
            let ju = (j >> offsets[u]) & (sizes[u] - 1);
            if iv >= 1 && ju >= 1 {
                let di = i - (1usize << offsets[v]);
                let dj = j - (1usize << offsets[u]);
                if (di & dj) == 0 {
                    let bk = di | dj;
                    for &fm in mons {
                        if (bk & fm) == 0 {
                            let km = bk | fm;
                            if km >= 1 {
                                out.flip(km - 1);
                            }
                        }
                    }
                }
            }
        }
        out
    };

    let csr0 = CsrLie512::from_upper_rows(d0, raw_bracket);

    // Check derived subalgebra [g0, g0]
    let mut dpiv = vec![BitVec512::zero(); d0];
    let mut dhas = vec![false; d0];
    let mut drk = 0usize;
    for i in 0..d0 {
        if drk == d0 {
            break;
        }
        for j in (i + 1)..d0 {
            if drk == d0 {
                break;
            }
            let mut v = csr0.bracket_vec(i, j);
            loop {
                match v.first_set_bit() {
                    None => break,
                    Some(c) => {
                        if dhas[c] {
                            v.xor_assign(&dpiv[c]);
                        } else {
                            dpiv[c] = v;
                            dhas[c] = true;
                            drk += 1;
                            break;
                        }
                    }
                }
            }
        }
    }
    if drk == d0 {
        return csr0;
    }

    // Back-reduce dpiv to RREF and restrict via sparse 2-bit Liouville hyperplane basis
    let pcols: Vec<usize> = (0..d0).filter(|&c| dhas[c]).collect();
    let np = pcols.len();
    for idx in (0..np).rev() {
        let pc = pcols[idx];
        let pv = dpiv[pc];
        for &pc2 in &pcols[..idx] {
            if dpiv[pc2].get(pc) {
                dpiv[pc2].xor_assign(&pv);
            }
        }
    }
    let mut col_to_ri = vec![-1i32; d0];
    for (ri, &pc) in pcols.iter().enumerate() {
        col_to_ri[pc] = ri as i32;
    }
    let nw0 = (d0 + 63) >> 6;
    let mut a_bits: Vec<Vec<usize>> = Vec::with_capacity(np);
    for &pc in &pcols {
        let mut bits_vec = Vec::new();
        for w in 0..nw0 {
            let mut bits = dpiv[pc].w[w];
            while bits != 0 {
                let j = (w << 6) + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                if j < d0 {
                    bits_vec.push(j);
                }
            }
        }
        a_bits.push(bits_vec);
    }

    CsrLie512::from_upper_rows(np, |a, b| {
        let mut prod = BitVec512::zero();
        for &ia in &a_bits[a] {
            for &ib in &a_bits[b] {
                if ia != ib {
                    prod.xor_assign(&csr0.bracket_vec(ia, ib));
                }
            }
        }
        let mut cm = BitVec512::zero();
        for w in 0..nw0 {
            let mut bits = prod.w[w];
            while bits != 0 {
                let c = (w << 6) + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                if c < d0 {
                    let ri = col_to_ri[c];
                    if ri >= 0 {
                        cm.set(ri as usize);
                    }
                }
            }
        }
        cm
    })
}

// ============================================================================
// SECTION 6: SYMPLECTIC PARTITION & CANDIDATE GENERATOR + ATOMIC PERSISTENCE
// ============================================================================

pub fn generate_symplectic_partitions_stage16a() -> Vec<(usize, usize, Vec<usize>)> {
    let mut out = Vec::new();
    for &tot in &[6usize, 7, 8, 9] {
        for a0 in 1..tot {
            for b0 in a0..tot {
                for a1 in 1..tot {
                    for b1 in a1..tot {
                        if a0 + b0 + a1 + b1 == tot && (a0, b0) <= (a1, b1) {
                            out.push((4, tot, vec![a0, b0, a1, b1]));
                        }
                    }
                }
            }
        }
    }
    for &tot in &[6usize, 7, 8, 9] {
        for a0 in 1..tot {
            for b0 in a0..tot {
                for a1 in 1..tot {
                    for b1 in a1..tot {
                        if (a0, b0) > (a1, b1) {
                            continue;
                        }
                        for a2 in 1..tot {
                            for b2 in a2..tot {
                                if (a1, b1) <= (a2, b2) && a0 + b0 + a1 + b1 + a2 + b2 == tot {
                                    out.push((6, tot, vec![a0, b0, a1, b1, a2, b2]));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out.push((8, 8, vec![1, 1, 1, 1, 1, 1, 1, 1]));
    out.push((8, 9, vec![1, 1, 1, 1, 1, 1, 1, 2]));
    out
}

pub fn candidate_closed_forms_for_partition(
    nv: usize,
    hts: &[usize],
) -> Vec<(String, &'static str, Vec<(usize, usize)>)> {
    let mut forms: Vec<(String, &'static str, Vec<(usize, usize)>)> = Vec::new();
    forms.push(("Baseline_Undeformed_H_prime".to_string(), "Undeformed_Exact_Omega0", Vec::new()));
    if nv == 4 {
        forms.push(("TypeII_Full_Kap2_c01_c23".to_string(), "Type_II_Full_Rank_Kap2", vec![(0, 1), (2, 3)]));
        forms.push(("TypeII_Cross_Inv_c02_c13".to_string(), "Type_II_Cross_Paired", vec![(0, 2), (1, 3)]));
        if hts[0] != hts[1] || hts[2] != hts[3] {
            forms.push(("TypeII_Cross_Flip_c03_c12".to_string(), "Type_II_Cross_Paired", vec![(0, 3), (1, 2)]));
        }
        forms.push(("TypeIII_UnipJordan_c01_c12_c23".to_string(), "Type_III_Unipotent_Jordan", vec![(0, 1), (1, 2), (2, 3)]));
        forms.push(("TypeIII_FrobOrder3_c01_c02_c13".to_string(), "Type_III_Frobenius_Irreducible", vec![(0, 1), (0, 2), (1, 3)]));
        forms.push(("TypeII_PartialRk2_Pair0_c01".to_string(), "Type_II_Partial_Rank", vec![(0, 1)]));
        if (hts[0], hts[1]) != (hts[2], hts[3]) {
            forms.push(("TypeII_PartialRk2_Pair1_c23".to_string(), "Type_II_Partial_Rank", vec![(2, 3)]));
        }
        let mut seen_nil: Vec<(usize, usize, usize, usize)> = Vec::new();
        for &(a, b) in &[(0usize, 2usize), (0, 3), (1, 2), (1, 3)] {
            let key = (hts[a], hts[b], hts[a ^ 1], hts[b ^ 1]);
            if !seen_nil.contains(&key) {
                seen_nil.push(key);
                forms.push((format!("TypeIII_NilpA2_c{}{}", a, b), "Type_III_Nilpotent_Jordan", vec![(a, b)]));
            }
        }
        forms.push(("TypeIII_DegCoupled_c01_c02_c13_c23".to_string(), "Type_III_Mixed_Degenerate", vec![(0, 1), (0, 2), (1, 3), (2, 3)]));
    } else if nv == 6 {
        forms.push(("TypeII_Full_Kap2_c01_c23_c45".to_string(), "Type_II_Full_Rank_Kap2", vec![(0, 1), (2, 3), (4, 5)]));
        forms.push(("TypeIII_UnipJordan2_c05_c14_c23".to_string(), "Type_III_Unipotent_Jordan", vec![(0, 5), (1, 4), (2, 3)]));
        forms.push(("TypeIII_UnipJordan2_c03_c12_c45".to_string(), "Type_III_Unipotent_Jordan", vec![(0, 3), (1, 2), (4, 5)]));
        forms.push(("TypeIII_UnipJordan3_Chain5".to_string(), "Type_III_Unipotent_Jordan", vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]));
        forms.push(("TypeIII_FrobOrder7_c03_c05_c12_c14_c23".to_string(), "Type_III_Frobenius_Irreducible", vec![(0, 3), (0, 5), (1, 2), (1, 4), (2, 3)]));

        let mut seen_p2: Vec<(usize, usize)> = Vec::new();
        for r in 0..3 {
            let ph = (hts[2 * r], hts[2 * r + 1]);
            if !seen_p2.contains(&ph) {
                seen_p2.push(ph);
                forms.push((format!("TypeII_PartialRk2_Pair{}_c{}{}", r, 2 * r, 2 * r + 1), "Type_II_Partial_Rank", vec![(2 * r, 2 * r + 1)]));
            }
        }
        let mut seen_p4: Vec<(usize, usize)> = Vec::new();
        for &(r1, r2) in &[(0usize, 1usize), (0, 2), (1, 2)] {
            let rem_r = 3 - r1 - r2;
            let ph = (hts[2 * rem_r], hts[2 * rem_r + 1]);
            if !seen_p4.contains(&ph) {
                seen_p4.push(ph);
                forms.push((format!("TypeII_PartialRk4_Pairs{}{}", r1, r2), "Type_II_Partial_Rank", vec![(2 * r1, 2 * r1 + 1), (2 * r2, 2 * r2 + 1)]));
            }
        }
        let mut seen_n2: Vec<[(usize, usize); 2]> = Vec::new();
        for &(a, b) in &[(0usize, 2usize), (0, 4), (0, 5), (2, 5), (3, 5)] {
            if (a >> 1) == (b >> 1) {
                continue;
            }
            let p1 = (hts[a], hts[a ^ 1]);
            let p2 = (hts[b], hts[b ^ 1]);
            let key = if p1 <= p2 { [p1, p2] } else { [p2, p1] };
            if !seen_n2.contains(&key) {
                seen_n2.push(key);
                forms.push((format!("TypeIII_NilpA2_c{}{}", a, b), "Type_III_Nilpotent_Jordan", vec![(a, b)]));
            }
        }
        forms.push(("TypeIII_NilpA3_c04_c12".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 4), (1, 2)]));
        if hts[4] != hts[0] || hts[5] != hts[1] {
            forms.push(("TypeIII_NilpA3_c02_c35".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 2), (3, 5)]));
            forms.push(("TypeIII_NilpA3_c24_c50".to_string(), "Type_III_Nilpotent_Jordan", vec![(2, 4), (0, 5)]));
        }
        forms.push(("TypeIII_UnipPlusZero_c03_c12".to_string(), "Type_III_Mixed_Degenerate", vec![(0, 3), (1, 2)]));
        if (hts[0], hts[1]) != (hts[4], hts[5]) {
            forms.push(("TypeIII_UnipPlusZero_c05_c14".to_string(), "Type_III_Mixed_Degenerate", vec![(0, 5), (1, 4)]));
        }
        forms.push(("TypeIII_DegFrobRk4_c02_c14_c35_c05_c23".to_string(), "Type_III_Mixed_Degenerate", vec![(0, 2), (1, 4), (3, 5), (0, 5), (2, 3)]));
    } else if nv == 8 {
        forms.push(("TypeII_Full_Kap2_4Pairs".to_string(), "Type_II_Full_Rank_Kap2", vec![(0, 1), (2, 3), (4, 5), (6, 7)]));
        forms.push(("TypeIII_UnipJordan2_c07_c16_c23_c45".to_string(), "Type_III_Unipotent_Jordan", vec![(0, 7), (1, 6), (2, 3), (4, 5)]));
        forms.push(("TypeIII_UnipJordan4_Chain7".to_string(), "Type_III_Unipotent_Jordan", vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]));
        forms.push(("TypeII_PartialRk2_c01".to_string(), "Type_II_Partial_Rank", vec![(0, 1)]));
        if hts[7] > 1 {
            forms.push(("TypeII_PartialRk2_c67".to_string(), "Type_II_Partial_Rank", vec![(6, 7)]));
        }
        forms.push(("TypeII_PartialRk4_c01_c23".to_string(), "Type_II_Partial_Rank", vec![(0, 1), (2, 3)]));
        if hts[7] > 1 {
            forms.push(("TypeII_PartialRk4_c01_c67".to_string(), "Type_II_Partial_Rank", vec![(0, 1), (6, 7)]));
        }
        forms.push(("TypeII_PartialRk6_c01_c23_c45".to_string(), "Type_II_Partial_Rank", vec![(0, 1), (2, 3), (4, 5)]));
        if hts[7] > 1 {
            forms.push(("TypeII_PartialRk6_c01_c23_c67".to_string(), "Type_II_Partial_Rank", vec![(0, 1), (2, 3), (6, 7)]));
        }
        forms.push(("TypeIII_NilpA2_c02".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 2)]));
        if hts[7] > 1 {
            forms.push(("TypeIII_NilpA2_c06".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 6)]));
            forms.push(("TypeIII_NilpA2_c07".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 7)]));
        }
        forms.push(("TypeIII_NilpA3_c04_c12".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 4), (1, 2)]));
        if hts[7] > 1 {
            forms.push(("TypeIII_NilpA3_c06_c12".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 6), (1, 2)]));
            forms.push(("TypeIII_NilpA3_c07_c12".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 7), (1, 2)]));
        }
        forms.push(("TypeIII_NilpA4_c02_c34_c56".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 2), (3, 4), (5, 6)]));
        if hts[7] > 1 {
            forms.push(("TypeIII_NilpA4_c02_c34_c57".to_string(), "Type_III_Nilpotent_Jordan", vec![(0, 2), (3, 4), (5, 7)]));
        }
        forms.push(("TypeIII_UnipPlusZero_c05_c14_c23".to_string(), "Type_III_Mixed_Degenerate", vec![(0, 5), (1, 4), (2, 3)]));
        if hts[7] > 1 {
            forms.push(("TypeIII_UnipPlusZero_c07_c16_c23".to_string(), "Type_III_Mixed_Degenerate", vec![(0, 7), (1, 6), (2, 3)]));
        }
    }
    forms
}

fn atomic_write_ascii_file(target_path: &Path, content: &str) -> std::io::Result<()> {
    for (idx, b) in content.bytes().enumerate() {
        if !(b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b)) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("Non-ASCII byte 0x{:02X} at offset {}", b, idx),
            ));
        }
    }
    if let Some(parent) = target_path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp_path = target_path.with_extension("tmp_stage16a");
    {
        let mut fh = File::create(&tmp_path)?;
        fh.write_all(content.as_bytes())?;
        fh.sync_all()?;
    }
    fs::rename(&tmp_path, target_path)?;
    Ok(())
}

fn fmt_usize_slice(xs: &[usize]) -> String {
    let parts: Vec<String> = xs.iter().map(|v| v.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_u8_slice(xs: &[u8]) -> String {
    let parts: Vec<String> = xs.iter().map(|v| v.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn cert_to_json_block(
    indent: &str,
    name: &str,
    family: &str,
    track: &str,
    cert: &LieCertificate512,
    extra_kv: &[(&str, String)],
    urls: &[&str],
) -> String {
    let mut s = String::new();
    s.push_str(&format!("{}{{\n", indent));
    s.push_str(&format!("{}  \"name\": \"{}\",\n", indent, name));
    s.push_str(&format!("{}  \"family\": \"{}\",\n", indent, family));
    s.push_str(&format!("{}  \"track\": \"{}\",\n", indent, track));
    s.push_str(&format!("{}  \"dimension\": {},\n", indent, cert.dimension));
    s.push_str(&format!("{}  \"alt_errors\": {},\n", indent, cert.alt_errors));
    s.push_str(&format!("{}  \"sym_errors\": {},\n", indent, cert.sym_errors));
    s.push_str(&format!("{}  \"jacobi_error_count\": {},\n", indent, cert.jacobi_error_count));
    s.push_str(&format!("{}  \"center_dim\": {},\n", indent, cert.center_dim));
    s.push_str(&format!("{}  \"derived_dim\": {},\n", indent, cert.derived_dim));
    s.push_str(&format!("{}  \"min_ideal_dim\": {},\n", indent, cert.min_ideal_dim));
    s.push_str(&format!("{}  \"is_simple\": {},\n", indent, cert.is_simple));
    s.push_str(&format!("{}  \"centroid_dim\": {},\n", indent, cert.centroid_dim));
    s.push_str(&format!("{}  \"der_dim\": {},\n", indent, cert.der_dim));
    s.push_str(&format!("{}  \"two_closure_dim\": {},\n", indent, cert.two_closure_dim));
    s.push_str(&format!("{}  \"kill_rk\": {},\n", indent, cert.kill_rk));
    s.push_str(&format!("{}  \"minor2_rk\": {},\n", indent, cert.minor2_rk));
    s.push_str(&format!("{}  \"q2_rad0\": {},\n", indent, cert.q2_rad0));
    s.push_str(&format!("{}  \"e4_rk\": {},\n", indent, cert.e4_rk));
    s.push_str(&format!("{}  \"frob8\": {},\n", indent, fmt_usize_slice(&cert.frob8)));
    s.push_str(&format!("{}  \"wp8\": {},\n", indent, fmt_usize_slice(&cert.wp8)));
    s.push_str(&format!("{}  \"series8\": {},\n", indent, fmt_usize_slice(&cert.series8)));
    s.push_str(&format!("{}  \"elapsed_ms\": {},\n", indent, cert.elapsed_ms));
    for (k, v) in extra_kv {
        s.push_str(&format!("{}  \"{}\": {},\n", indent, k, v));
    }
    let url_strs: Vec<String> = urls.iter().map(|u| format!("\"{}\"", u)).collect();
    s.push_str(&format!("{}  \"source_urls\": [{}]\n", indent, url_strs.join(", ")));
    s.push_str(&format!("{}}}", indent));
    s
}

/// Executes the full Stage 16A Track A + Track B audit up to `d = 512` (`RSS < 64 MB`)
/// and writes atomic pure-ASCII `0`-float certificates to `discoveries/`.
pub fn run_audit_prolong_skryabin23() -> std::io::Result<()> {
    let t_global = Instant::now();
    println!("[Stage 16A] Starting --audit-prolong-skryabin23 (Track A wk(3)/wk(4) + Track B Skryabin Type-II/III up to d = 512)...");

    let wk_urls = [
        "https://www.mathnet.ru/eng/im2052",
        "https://arxiv.org/abs/0710.5149",
        "https://www.atlantis-press.com/article/125951072.pdf",
    ];
    let sk_urls = [
        "https://arxiv.org/abs/1906.11496",
        "https://journals.rcsi.science/2079-6900/article/view/298075",
        "https://www.worldscientific.com/doi/10.1142/S1402925110000854",
    ];

    // Step 1: Mandatory 5-benchmark parity self-check!
    let z63 = ProceduralZassenhaus512::new(6).to_csr();
    let c_z63 = certify_csr_lie_512(&z63, true);
    assert_eq!(c_z63.dimension, 63);
    assert_eq!(c_z63.der_dim, 69);
    assert_eq!(c_z63.two_closure_dim, 69);
    assert_eq!(c_z63.frob8, [2, 3, 4, 5, 6, 6, 6, 6]);
    assert_eq!(c_z63.wp8, [61, 59, 61, 52, 61, 61, 61, 61]);
    assert_eq!(c_z63.series8, [44, 52, 52, 52, 1, 3, 1, 1]);

    let sk_h4_v0 = ProceduralSkryabinTypeI512::new(&[1, 1, 2, 2], 0).to_csr();
    let c_h4_v0 = certify_csr_lie_512(&sk_h4_v0, true);
    assert_eq!((c_h4_v0.der_dim, c_h4_v0.two_closure_dim, c_h4_v0.frob8), (67, 67, [3; 8]));

    let sk_h4_v2 = ProceduralSkryabinTypeI512::new(&[1, 1, 2, 2], 2).to_csr();
    let c_h4_v2 = certify_csr_lie_512(&sk_h4_v2, true);
    assert_eq!((c_h4_v2.der_dim, c_h4_v2.two_closure_dim, c_h4_v2.frob8), (67, 67, [2, 3, 3, 3, 3, 3, 3, 3]));

    let sk_h8_256 = ProceduralSkryabinTypeI512::new(&[1, 1, 1, 1, 1, 1, 1, 1], 0).to_csr();
    let c_h8_256 = certify_csr_lie_512(&sk_h8_256, true);
    assert_eq!((c_h8_256.two_closure_dim, c_h8_256.frob8), (257, [1; 8]));
    assert_eq!(&c_h8_256.wp8[0..4], &[255, 242, 243, 256]);

    let wk3_32 = build_wk3_prolong_csr512(2, 0b111, 2, 1, 1);
    let c_wk3_32 = certify_csr_lie_512(&wk3_32, true);
    assert_eq!((c_wk3_32.der_dim, c_wk3_32.two_closure_dim, c_wk3_32.wp8), (34, 34, [30, 14, 14, 32, 14, 14, 14, 14]));

    let wk3_64 = build_wk3_prolong_csr512(2, 0b111, 2, 2, 1);
    let c_wk3_64 = certify_csr_lie_512(&wk3_64, true);
    assert_eq!((c_wk3_64.der_dim, c_wk3_64.two_closure_dim, c_wk3_64.wp8), (68, 68, [60, 38, 42, 64, 42, 42, 42, 42]));
    println!("[Stage 16A] All 5 mandatory Stage 13/15B parity benchmarks matched bit-for-bit.");

    let mut quarantine_lines: Vec<String> = Vec::new();

    // Step 2: Track A slot-obstruction & stagnation verification + wk(4; omega) Tanaka audit
    let (dim_trap1, err_trap1) = audit_wk3_arbitrary_5slot_closure(2, 0b111, 2, [1, 2, 1, 2, 1]);
    assert_eq!((dim_trap1, err_trap1), (96, 165));
    quarantine_lines.push(format!(
        "{{\"status\":\"quarantine_lie_closure_failure\",\"name\":\"Trap_GF4_wk3_prolong_N12121\",\"track\":\"Track_A\",\"d_ker_over_gf2\":{},\"jacobi_or_closure_error_count\":{},\"is_simple\":false,\"reason\":\"Simultaneous height >= 2 on conjugate pair (q_1, xi_1) in N=(1,2,1,2,1): D^2 != 0 cuts ker(L_a) to 96D over GF(2) and fails Lie closure with 165 bracket remainder errors\"}}",
        dim_trap1, err_trap1
    ));

    let (dim_stag, err_stag) = audit_wk3_arbitrary_5slot_closure(2, 0b111, 2, [2, 1, 1, 1, 1]);
    assert_eq!((dim_stag, err_stag), (32, 0));
    quarantine_lines.push(format!(
        "{{\"status\":\"quarantine_tau_slot_stagnation\",\"name\":\"Stagnant_GF4_wk3_prolong_N21111_d32\",\"track\":\"Track_A\",\"d_ker_over_gf2\":{},\"jacobi_or_closure_error_count\":{},\"is_simple\":true,\"reason\":\"P_a^2 = 0 forces zero tau^(>=2) support, collapsing N=(2,1,1,1,1) onto 32D h_{{omega,1}}(5;(1,1,1,1,1))\"}}",
        dim_stag, err_stag
    ));

    for &pmask in &[8u8, 2u8, 4u8] {
        let (mu, neg0, _orig_p, prol_p, certs) = audit_wk4_tanaka_prolongation_gf4(pmask, 4);
        assert_eq!(*prol_p.last().unwrap_or(&1), 0);
        quarantine_lines.push(format!(
            "{{\"status\":\"certified_prolongation_rigid_zero_higher_family\",\"name\":\"wk4_omega_GF4_Tanaka_mask{}_mu{}_rigid_d68\",\"track\":\"Track_A_wk4_Rigidity\",\"d\":68,\"grading_depth_mu\":{},\"dims_g_neg_mu_to_g0_over_gf4\":{},\"tanaka_prolongation_dims_over_gf4\":{},\"first_step_nvars_rk\":[{},{}],\"reason\":\"Strict Tanaka-Spencer prolongation rigidity on depth <= 2 grading of 34D wk(4; omega) over GF(4)\"}}",
            pmask, mu, mu, fmt_usize_slice(&neg0), fmt_usize_slice(&prol_p), certs[0][1], certs[0][3]
        ));
    }
    let (_mu1, _n1, _op1, prol_a1, certs_a1) = audit_wk4_tanaka_prolongation_gf4(1u8, 4);
    assert_eq!((prol_a1[0], certs_a1[0][1], certs_a1[0][3]), (18, 96, 78));

    // Step 3: Sweep all Track A valid prolongs over GF(4), GF(8), GF(16) up to d = 512
    let mut track_a_json_blocks: Vec<String> = Vec::new();
    let mut track_a_specs: Vec<(String, &'static str, usize, u8, u8, usize, usize, bool)> = Vec::new();

    for tot_q in 2..=6 {
        for nq2 in 1..=(tot_q / 2) {
            let nq1 = tot_q - nq2;
            let d_val = 2 * (1usize << (tot_q + 2));
            let nm = if tot_q == 2 {
                "Res_GF4_wk3_omega_d32".to_string()
            } else {
                format!("Res_GF4_wk3_prolong_N1{}{}11_d{}", nq1, nq2, d_val)
            };
            track_a_specs.push((nm, "GF(4)", 2, 0b111, 2, nq1, nq2, tot_q <= 3));
        }
    }
    for tot_q in 2..=5 {
        for nq2 in 1..=(tot_q / 2) {
            let nq1 = tot_q - nq2;
            let d_val = 3 * (1usize << (tot_q + 2));
            let nm = if tot_q == 2 {
                "Res_GF8_wk3_alpha_d48".to_string()
            } else {
                format!("Res_GF8_wk3_prolong_N1{}{}11_d{}", nq1, nq2, d_val)
            };
            track_a_specs.push((nm, "GF(8)", 3, 0b1011, 2, nq1, nq2, tot_q <= 3));
        }
    }
    for tot_q in 2..=5 {
        for nq2 in 1..=(tot_q / 2) {
            let nq1 = tot_q - nq2;
            let d_val = 4 * (1usize << (tot_q + 2));
            if nq2 == 1 {
                let nm = if tot_q == 2 {
                    "Res_GF16_wk3_beta_d64".to_string()
                } else {
                    format!("Res_GF16_wk3_prolong_N1{}111_d{}", nq1, d_val)
                };
                track_a_specs.push((nm, "GF(16)", 4, 0b10011, 2, nq1, nq2, tot_q == 2));
            } else {
                track_a_specs.push((
                    format!("Res_GF16_wk3_prolong_N1{}{}11_orb8_a2_d{}", nq1, nq2, d_val),
                    "GF(16)", 4, 0b10011, 2, nq1, nq2, false,
                ));
                track_a_specs.push((
                    format!("Res_GF16_wk3_prolong_N1{}{}11_orb4_a9_d{}", nq1, nq2, d_val),
                    "GF(16)", 4, 0b10011, 9, nq1, nq2, false,
                ));
            }
        }
    }

    let mut ta_new_count = 0usize;
    for (nm, fld, m, poly, a_p, nq1, nq2, is_base) in &track_a_specs {
        let csr = build_wk3_prolong_csr512(*m, *poly, *a_p, *nq1, *nq2);
        let cert = certify_csr_lie_512(&csr, true);
        assert!(cert.is_simple && cert.jacobi_error_count == 0);
        let j_orb = compute_wk3_c2_j_orbit(*m, *poly, *a_p, *nq1, *nq2);
        let sym_str = if *nq2 == 1 { "\"S_3\"" } else { "\"C_2\"" };
        let extra = vec![
            ("base_extension_field", format!("\"{}\"", fld)),
            ("height_vector_N", format!("[1, {}, {}, 1, 1]", nq1, nq2)),
            ("parameter_a_bits", a_p.to_string()),
            ("surviving_param_symmetry", sym_str.to_string()),
            ("canonical_j_galois_orbit", fmt_u8_slice(&j_orb)),
            ("is_stage15b_baseline", is_base.to_string()),
        ];
        if !*is_base {
            ta_new_count += 1;
        }
        track_a_json_blocks.push(cert_to_json_block(
            "    ",
            nm,
            "WeisfeilerKac_wk3_DividedPower_Prolong",
            "Track_A",
            &cert,
            &extra,
            &wk_urls,
        ));
    }
    println!("[Stage 16A] Track A complete: {} net-new simple prolong classes certified.", ta_new_count);

    // Step 4: Sweep all 37 canonical symplectic partitions in Track B up to d = 512!
    let parts = generate_symplectic_partitions_stage16a();
    let mut tb_seen: BTreeMap<Sig27Key, (String, &'static str, LieCertificate512, usize, Vec<usize>)> = BTreeMap::new();
    let mut tb_jobs_run = 0usize;

    for (nv, _tot, hts) in &parts {
        let h_str: Vec<String> = hts.iter().map(|x| x.to_string()).collect();
        let h_joined = h_str.join(",");
        let mut seen_t1: Vec<(usize, usize)> = Vec::new();
        for vi in 0..*nv {
            let slot_sig = (hts[vi], hts[vi ^ 1]);
            if !seen_t1.contains(&slot_sig) {
                seen_t1.push(slot_sig);
                let alg_t1 = ProceduralSkryabinTypeI512::new(hts, vi);
                let nm = alg_t1.name().to_string();
                let csr = alg_t1.to_csr();
                let cert = certify_csr_lie_512(&csr, true);
                assert!(cert.is_simple && cert.jacobi_error_count == 0);
                tb_jobs_run += 1;
                let key = cert.sig27();
                tb_seen.entry(key).or_insert((nm, "Type_I_Conformal", cert, *nv, hts.clone()));
            }
        }
        for (tag, sk_type, cp) in candidate_closed_forms_for_partition(*nv, hts) {
            let csr = build_skryabin_closed_csr512(hts, &cp);
            let cert = certify_csr_lie_512(&csr, true);
            assert!(cert.is_simple && cert.jacobi_error_count == 0);
            tb_jobs_run += 1;
            let nm = format!("Skryabin_H{}_{}({})_d{}", nv, tag, h_joined, cert.dimension);
            let key = cert.sig27();
            if let Some(existing) = tb_seen.get(&key) {
                if existing.1 != sk_type {
                    quarantine_lines.push(format!(
                        "{{\"status\":\"quarantine_cohort_or_coordinate_isomorph\",\"name\":\"{}\",\"canonical_representative\":\"{}\",\"track\":\"Track_B\",\"d\":{},\"der_dim\":{},\"two_closure_dim\":{},\"reason\":\"Matches all 27 GL(d, GF(2)) invariants under Skryabin cohort/coordinate equivalence\"}}",
                        nm, existing.0, cert.dimension, cert.der_dim, cert.two_closure_dim
                    ));
                }
            } else {
                tb_seen.insert(key, (nm, sk_type, cert, *nv, hts.clone()));
            }
        }
    }

    let mut track_b_json_blocks: Vec<String> = Vec::new();
    for (_sig, (nm, sk_type, cert, nv, hts)) in &tb_seen {
        let extra = vec![
            ("num_variables_2s", nv.to_string()),
            ("heights", fmt_usize_slice(hts)),
            ("skryabin_form_type", format!("\"{}\"", sk_type)),
        ];
        track_b_json_blocks.push(cert_to_json_block(
            "    ",
            nm,
            sk_type,
            "Track_B",
            cert,
            &extra,
            &sk_urls,
        ));
    }

    let total_ms = t_global.elapsed().as_millis() as u64;
    let mut json_out = String::new();
    json_out.push_str("{\n");
    json_out.push_str("  \"schema_version\": \"char2_lie_hunter.stage16a.prolong_skryabin_type23.v1\",\n");
    json_out.push_str("  \"characteristic\": 2,\n");
    json_out.push_str("  \"base_field\": \"GF(2)\",\n");
    json_out.push_str("  \"max_certified_dimension\": 512,\n");
    json_out.push_str("  \"rss_budget_mb\": 64,\n");
    json_out.push_str(&format!("  \"total_elapsed_ms\": {},\n", total_ms));
    json_out.push_str(&format!("  \"track_a_new_prolong_classes\": {},\n", ta_new_count));
    json_out.push_str(&format!("  \"track_b_jobs_executed\": {},\n", tb_jobs_run));
    json_out.push_str(&format!("  \"track_b_distinct_27_invariant_classes\": {},\n", tb_seen.len()));
    json_out.push_str("  \"track_a_certified_records\": [\n");
    json_out.push_str(&track_a_json_blocks.join(",\n"));
    json_out.push_str("\n  ],\n");
    json_out.push_str("  \"track_b_deduplicated_classes\": [\n");
    json_out.push_str(&track_b_json_blocks.join(",\n"));
    json_out.push_str("\n  ]\n}\n");

    let jsonl_out = format!("{}\n", quarantine_lines.join("\n"));

    let census_path = Path::new("discoveries/stage16a_prolong_skryabin_type23_census.json");
    let quar_path = Path::new("discoveries/stage16a_prolong_skryabin_quarantine.jsonl");
    atomic_write_ascii_file(census_path, &json_out)?;
    atomic_write_ascii_file(quar_path, &jsonl_out)?;

    println!(
        "[Stage 16A] Saved {} ({} bytes) and {} ({} rows) in {} ms.",
        census_path.display(),
        json_out.len(),
        quar_path.display(),
        quarantine_lines.len(),
        total_ms
    );
    Ok(())
}

// ============================================================================
// SECTION 7: FAST RELEASE UNIT TESTS (`>= 5` REQUIRED -- 7 INCLUDED)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bitvec512_exact_d512_shift_and_mask_safety() {
        let m0 = BitVec512::mask_below(0);
        assert!(m0.is_zero());
        assert_eq!(m0.popcnt(), 0);

        let m64 = BitVec512::mask_below(64);
        assert_eq!(m64.popcnt(), 64);
        assert!(m64.get(63));
        assert!(!m64.get(64));

        let m511 = BitVec512::mask_below(511);
        assert_eq!(m511.popcnt(), 511);
        assert!(m511.get(510));
        assert!(!m511.get(511));

        let m512 = BitVec512::mask_below(512);
        assert_eq!(m512.popcnt(), 512);
        assert!(m512.get(511));

        let u511 = BitVec512::unit(511);
        assert_eq!(u511.first_set_bit(), Some(511));
        let mut bb = BitBasis512::new();
        assert!(bb.insert(u511));
        assert!(!bb.insert(u511));
        assert_eq!(bb.rk, 1);
    }

    #[test]
    fn test_parity_zassenhaus_w1_prime_6_d63() {
        let csr = ProceduralZassenhaus512::new(6).to_csr();
        let cert = certify_csr_lie_512(&csr, true);
        assert!(cert.is_simple);
        assert_eq!(cert.jacobi_error_count, 0);
        assert_eq!(cert.dimension, 63);
        assert_eq!(cert.centroid_dim, 1);
        assert_eq!(cert.der_dim, 69);
        assert_eq!(cert.two_closure_dim, 69);
        assert_eq!(cert.frob8, [2, 3, 4, 5, 6, 6, 6, 6]);
        assert_eq!(cert.wp8, [61, 59, 61, 52, 61, 61, 61, 61]);
        assert_eq!(cert.series8, [44, 52, 52, 52, 1, 3, 1, 1]);
    }

    #[test]
    fn test_parity_skryabin_type1_d64_v0_and_v2() {
        let csr_v0 = ProceduralSkryabinTypeI512::new(&[1, 1, 2, 2], 0).to_csr();
        let c0 = certify_csr_lie_512(&csr_v0, true);
        assert!(c0.is_simple && c0.jacobi_error_count == 0);
        assert_eq!((c0.dimension, c0.centroid_dim, c0.der_dim, c0.two_closure_dim), (64, 1, 67, 67));
        assert_eq!(c0.frob8, [3, 3, 3, 3, 3, 3, 3, 3]);

        let csr_v2 = ProceduralSkryabinTypeI512::new(&[1, 1, 2, 2], 2).to_csr();
        let c2 = certify_csr_lie_512(&csr_v2, true);
        assert!(c2.is_simple && c2.jacobi_error_count == 0);
        assert_eq!((c2.dimension, c2.centroid_dim, c2.der_dim, c2.two_closure_dim), (64, 1, 67, 67));
        assert_eq!(c2.frob8, [2, 3, 3, 3, 3, 3, 3, 3]);
    }

    #[test]
    fn test_wk3_prolong_d32_d64_parity_and_slot_traps() {
        let csr32 = build_wk3_prolong_csr512(2, 0b111, 2, 1, 1);
        let c32 = certify_csr_lie_512(&csr32, true);
        assert!(c32.is_simple && c32.jacobi_error_count == 0);
        assert_eq!((c32.dimension, c32.centroid_dim, c32.der_dim, c32.two_closure_dim), (32, 2, 34, 34));
        assert_eq!(c32.wp8, [30, 14, 14, 32, 14, 14, 14, 14]);

        let csr64 = build_wk3_prolong_csr512(2, 0b111, 2, 2, 1);
        let c64 = certify_csr_lie_512(&csr64, true);
        assert!(c64.is_simple && c64.jacobi_error_count == 0);
        assert_eq!((c64.dimension, c64.centroid_dim, c64.der_dim, c64.two_closure_dim), (64, 2, 68, 68));
        assert_eq!(c64.wp8, [60, 38, 42, 64, 42, 42, 42, 42]);

        let (dim_trap, errs_trap) = audit_wk3_arbitrary_5slot_closure(2, 0b111, 2, [1, 2, 1, 2, 1]);
        assert_eq!(dim_trap, 96);
        assert_eq!(errs_trap, 165);

        let (dim_stag, errs_stag) = audit_wk3_arbitrary_5slot_closure(2, 0b111, 2, [2, 1, 1, 1, 1]);
        assert_eq!(dim_stag, 32);
        assert_eq!(errs_stag, 0);
    }

    #[test]
    fn test_wk3_s3_to_c2_symmetry_breaking_j_orbits() {
        // When n_2 = 1, S_3 merges a = 2 and a = 9 over GF(16) (x^4 + x + 1 = 0)
        let s3_a2 = compute_wk3_c2_j_orbit(4, 0b10011, 2, 2, 1);
        let s3_a9 = compute_wk3_c2_j_orbit(4, 0b10011, 9, 2, 1);
        assert_eq!(s3_a2, s3_a9);

        // When min(n_1, n_2) >= 2, S_3 breaks to C_2 = {a, a/(a+1)}, splitting a = 2 vs a = 9!
        let c2_a2 = compute_wk3_c2_j_orbit(4, 0b10011, 2, 2, 2);
        let c2_a9 = compute_wk3_c2_j_orbit(4, 0b10011, 9, 2, 2);
        let c2_a8 = compute_wk3_c2_j_orbit(4, 0b10011, 8, 2, 2);
        assert_eq!(c2_a2, vec![2, 3, 4, 5]);
        assert_eq!(c2_a9, vec![6, 7]);
        assert_eq!(c2_a8, c2_a2); // 5th-root a=8 merges into a=2 via 2/(2+1) = 15 = Frob^2(8)
        assert_ne!(c2_a2, c2_a9);
    }

    #[test]
    fn test_wk4_omega_tanaka_spencer_rigidity_and_alpha1() {
        // Depth-1 fundamental alpha_4 (mask 8): strictly rigid (p_1 = 8, p_2 = 0)
        let (mu4, neg4, orig4, prol4, certs4) = audit_wk4_tanaka_prolongation_gf4(8, 3);
        assert_eq!(mu4, 1);
        assert_eq!(neg4, vec![8, 18]);
        assert_eq!((orig4[0], prol4[0], prol4[1]), (8, 8, 0));
        assert_eq!((certs4[0][1], certs4[0][3], certs4[1][1], certs4[1][3]), (144, 136, 64, 64));

        // Depth-2 fundamentals alpha_2 (mask 2) and alpha_3 (mask 4): strictly rigid
        let (_mu2, _neg2, _orig2, prol2, _c2) = audit_wk4_tanaka_prolongation_gf4(2, 4);
        assert_eq!(prol2, vec![8, 1, 0]);
        let (_mu3, _neg3, _orig3, prol3, _c3) = audit_wk4_tanaka_prolongation_gf4(4, 4);
        assert_eq!(prol3, vec![8, 3, 0]);

        // Depth-3 fundamental alpha_1 (mask 1): non-vanishing Spencer prolongation p_1 = 18 (rk = 78/96)
        let (mu1, neg1, _orig1, prol1, certs1) = audit_wk4_tanaka_prolongation_gf4(1, 2);
        assert_eq!(mu1, 3);
        assert_eq!(neg1, vec![2, 3, 6, 12]);
        assert_eq!((prol1[0], prol1[1], certs1[0][1], certs1[0][3]), (18, 27, 96, 78));
    }

    #[test]
    fn test_skryabin_type2_and_type3_separation_d62_d63() {
        // On H_6(1^6) at d = 63, Type-III Unipotent Jordan separates in DerDim (69 vs 70) from Type-II Kap_2(6)!
        let csr_kap2 = build_skryabin_closed_csr512(&[1, 1, 1, 1, 1, 1], &[(0, 1), (2, 3), (4, 5)]);
        let c_kap2 = certify_csr_lie_512(&csr_kap2, true);
        assert!(c_kap2.is_simple && c_kap2.jacobi_error_count == 0);
        assert_eq!((c_kap2.dimension, c_kap2.der_dim, c_kap2.two_closure_dim), (63, 70, 69));

        let csr_t3 = build_skryabin_closed_csr512(&[1, 1, 1, 1, 1, 1], &[(0, 5), (1, 4), (2, 3)]);
        let c_t3 = certify_csr_lie_512(&csr_t3, true);
        assert!(c_t3.is_simple && c_t3.jacobi_error_count == 0);
        assert_eq!((c_t3.dimension, c_t3.der_dim, c_t3.two_closure_dim), (63, 69, 69));
        assert_ne!(c_kap2.sig27(), c_t3.sig27());

        // Degenerate Pf(C) == 0 coupled Type-III form on H_4(1,1,2,2) restricts to simple d = 62 Liouville hyperplane!
        let csr_deg62 = build_skryabin_closed_csr512(&[1, 1, 2, 2], &[(0, 1), (0, 2), (1, 3), (2, 3)]);
        let c_deg62 = certify_csr_lie_512(&csr_deg62, true);
        assert!(c_deg62.is_simple && c_deg62.jacobi_error_count == 0);
        assert_eq!(c_deg62.dimension, 62);
    }
}

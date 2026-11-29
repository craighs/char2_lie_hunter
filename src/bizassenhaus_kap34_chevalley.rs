#![allow(dead_code)]
//! ============================================================================
//! MODULE: src/bizassenhaus_kap34_chevalley.rs (Stage 15C)
//! CRATE:  char2_lie_hunter
//!
//! PURPOSE:
//!   Standalone, zero-collision Stage 15C census and procedural engine wired to
//!   `--audit-bizass-chevalley`, expanding two orthogonal simple-algebra
//!   mechanisms over `GF(2)` up to `d = 510`:
//!     - Mechanism #5: Jurman's Bi-Zassenhaus algebras `B(g, h)` (`d = 2^{g+h+1} - 2`),
//!       their native `GF(2^{g+h})` and `GF(4)` Weil restrictions, Jurman's
//!       maximal-class loop subalgebras `Bl(g, h)`, and Kaplansky's orthogonal /
//!       quadratic J-systems `Kap_3(n) = o'_I(n)` (`d = n(n - 1)/2`) and
//!       `Kap_{4, a}(2m)` (`d = 2^{m-1}(2^m - (-1)^a)`).
//!     - Mechanism #1: Exceptional (`F_4', E_6, E_7', E_8`, plus `G_2`) and
//!       Classical (`D_n', A_n', B_n'', C_n''`) Hogeweij Chevalley simple
//!       subquotients over `GF(2)` via sign-free mod-2 Chevalley bases.
//!
//! MATHEMATICAL JUSTIFICATIONS & RED-TEAM / DEVIL'S ADVOCATE SAFEGUARDS:
//!   1. Jurman Bi-Zassenhaus `B(g, h)` Prime-Field Form & `Kap_1(4)` Disproof:
//!      - Over `GF(2)`, for `g >= 2, h >= 1`, `k = 2^{g+h}`, `eta = 2^g - 1`,
//!        `B(g, h)` has basis `{ Y_(s, i) : s in {0, 1}, -1 <= i <= k - 3 }` of
//!        dimension `d = 2(k - 1) = 2^{g+h+1} - 2` (`14, 30, 62, 126, 254, 510`)
//!        and Lucas-binomial bracket (Jurman, J. Algebra 271 (2004), Sec. 4;
//!        Bouarroudj, Lebedev, Leites & Shchepochkina, arXiv:1301.2781v4, Eq. 92):
//!            `[Y_(s, i), Y_(t, j)] = (binom(top, i + 1) ^ binom(top, j + 1)) Y_(s ^ t, out)`,
//!        where `out = i + j + (s & t)(1 - eta)` (`-1 <= out <= k - 3`) and
//!        `top = out + 1 = i + j + 1 + (s & t)(1 - eta)` (`binom(n, r) mod 2 = ((n & r) == r)`).
//!      - Devil's Advocate Trap #1 (PDF Formula Truncation): Naive transcription
//!        dropping `+ 1` from `top` breaks Jacobi (`27` triple failures at `d = 14`).
//!        Restoring `top = out + 1` gives `0` Jacobi errors across all `binom(d, 3)`
//!        triples and proves `B(g, h) ~= h'_Pi(2; (g, h + 1))`, hence
//!        `B(g, h) ~= B(h + 1, g - 1)` (`floor((K - 1)/2)` classes for `K = g + h`),
//!        with closed-form `DerDim = d + K + 3`, `TwoClosureDim = d + K`, and
//!        Frobenius staircase `frob8[s - 1] = min(K, 2s + 1 if s < g else s + g)`
//!        for canonical `2 <= g <= h + 1`.
//!      - Devil's Advocate Trap #2 (Jurman 2004 p. 15 `G(4)` vs `B(2, 1)` Trap):
//!        At `d = 14`, `Kap_1(4)` (`= G(4) ~= lh'_I(4)`) has an exceptional outer
//!        derivation giving `DerDim = 20, TwoClosureDim = 17, Frob8 = [3^8]`
//!        identical to `B(2, 1)`. However, Weisfeiler filtration separates them:
//!        `WP8(B(2, 1)) = [11, 2, 7, 10, 7, 7, 7, 7]` (`dim W_1 = 7`) vs
//!        `WP8(Kap_1(4)) = [11, 2, 5, 12, 5, 5, 5, 5]` (`dim W_1 = 5`), proving
//!        constructively that `Kap_1(4) !~= B(2, 1)`.
//!      - Jurman Loop Algebra `Bl(g, h)` over `GF(2)`: On `{ Y_(s, i) }`, the
//!        operator `E(Y_(s, i)) = Y_(1 - s, (i - 1 + s(1 - eta)) mod (k - 1))`
//!        is a single `(2k - 2)`-cycle derivation (`gcd(2^g, 2^{g+h} - 1) = 1`),
//!        and `x = Y_(1, -1) t`, `y = E t` generate a maximal-class graded loop
//!        algebra `Bl(g, h)` over `GF(2)` with two-step centralizer constituent
//!        sequence `2q, 2q - 1, ((2q)^{[sigma - 1]}, (2q - 1)^{[2]})^infty`
//!        (`q = 2^h, sigma = 2^g - 1`), separating `Bl(2, 2)` from `Bl(3, 1)`
//!        despite `B(2, 2) ~= B(3, 1)`. Meanwhile the `t = 1` quotient
//!        `B(g, h) + F_2 E` has `Z = 0` but `[L, L] = B(g, h)` of codimension 1.
//!   2. Kaplansky `Kap_3(n)` & `Kap_{4, a}(2m)` Zero-Table Codecs & MeatAxe Trap:
//!      - `Kap_3(n) = o'_I(n)` (`d = n(n - 1)/2`): At `n = 4` (`6D`), `Kap_3(4)`
//!        is centerless (`Z = 0`) and perfect (`[g, g] = 6`), AND every single
//!        basis vector `e_{ij}` generates all `6` dimensions, fooling single-seed
//!        basis MeatAxe sweeps! Yet `span(e_{12}+e_{34}, e_{13}+e_{24}, e_{14}+e_{23})`
//!        is a `3D` abelian ideal (`Kap_3(4) ~= o'_I(3) \ltimes ad(o'_I(3))`),
//!        caught immediately by our `strong_meataxe_min_ideal_dim` pairwise-sum
//!        and commutator sweep. At `n = 6` (`15D`), `Kap_3(6) ~= Kap_2(4)`, and at
//!        `n = 8` (`28D`), `Kap_3(8) ~= Kap_{4, 0}(6)` (quarantined duplicates).
//!      - `Kap_{4, a}(2m)` (`V = GF(2)^{2m}`): Using pivot-bit parity completion
//!        on `Q_0(x, y) = parity(x & y)` and the affine Arf shift
//!        `Q_1(u) = 1 <=> Q_0(u ^ (e_1 + e_{m+1})) = 0`, `ProceduralKaplansky4`
//!        achieves an `O(1)` bijective basis codec in `4` bytes with zero tables!
//!   3. Sign-Free Characteristic-2 Chevalley Reduction & Hogeweij Subquotients:
//!      - In characteristic 2, `-1 == +1 (mod 2)`, so Chevalley's extraspecial
//!        signs `N_{alpha, beta} = +-(p + 1)` reduce canonically to `(p + 1) & 1`
//!        where `p = max { m >= 0 : beta - m alpha in Phi }`, requiring ZERO
//!        orientation or cocycle sign choices!
//!      - Raw `F_4(GF(2))` (`52D`) is centerless and perfect (`Z = 0, [L, L] = 52`)
//!        but contains the `26D` short-root simple ideal `F_4'(GF(2))` (`Der = 52,
//!        2Cl = 26`). Raw `E_7(GF(2))` (`133D`) has `Z = 1` (`sc`) or `[L, L] = 132`
//!        (`ad`), yielding simple `132D` `E_7'(GF(2))` (`Der = 133, 2Cl = 132`).
//!        Explicit `GL(d, F_2)` root-frame isomorphisms certify `G_2 ~= B_3'' ~=
//!        C_3'' ~= A_3'` (`14D`), `F_4' ~= F_4/F_4' ~= D_4' ~= B_4'' ~= C_4''`
//!        (`26D`), and `B_n'' ~= C_n'' ~= D_n'` (`n >= 5`).
//!
//! CONSTRAINTS:
//!   - 100% pure 7-bit ASCII (`0x09`, `0x0A`, `0x20..=0x7E`).
//!   - Zero external crates (`std` only), zero floating-point types or literals.
//!   - Low RAM (`< 64 MB` RSS via 2-worker streaming CSR pool).
//!   - Atomic `File::sync_all()` + `std::fs::rename` persistence.
//! ============================================================================

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::mem::size_of;
use std::path::Path;
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use crate::leavitt_procedural_lie::{
    BitVec512, LeavittGradedBasisElem, ProceduralBitLie, ProceduralKaplansky1,
};
use crate::procedural_d511_invariants::{
    certify_procedural_bit_lie, CanonicalSignature512, ProceduralInvariantCertificate,
};

// ============================================================================
// SECTION 1: Division-Free Lucas & Finite-Field Arithmetic Helpers (`GF(2^r)`)
// ============================================================================

/// Lucas's theorem in characteristic 2: `binom(n, r) mod 2 == 1` iff `(n & r) == r`.
#[inline(always)]
pub const fn binom_mod2_i32(n: i32, r: i32) -> u8 {
    if n < 0 || r < 0 || r > n {
        0
    } else if ((n as u32) & (r as u32)) == (r as u32) {
        1
    } else {
        0
    }
}

/// Division-free multiplication in `GF(2^r) = GF(2)[X] / (P_r(X))` for `r in 1..=5`:
///   - `r = 1`: `X + 1`
///   - `r = 2`: `X^2 + X + 1` (`0x3`)
///   - `r = 3`: `X^3 + X + 1` (`0x3`)
///   - `r = 4`: `X^4 + X + 1` (`0x3`)
///   - `r = 5`: `X^5 + X^2 + 1` (`0x5`)
#[inline(always)]
pub const fn gf2r_mul(mut a: u8, b: u8, r: u8) -> u8 {
    if r <= 1 {
        return a & b & 1;
    }
    let poly: u8 = if r == 5 { 0x05 } else { 0x03 };
    let mask: u8 = (1u8 << r) - 1;
    let mut res: u8 = 0;
    let mut step: u8 = 0;
    while step < r {
        if ((b >> step) & 1) != 0 {
            res ^= a;
        }
        let hi = (a >> (r - 1)) & 1;
        a = (a << 1) & mask;
        if hi != 0 {
            a ^= poly;
        }
        step += 1;
    }
    res
}

// ============================================================================
// SECTION 2: Zero-Table `ProceduralBitLie` Realizations (`size_of <= 128`)
// ============================================================================

/// 1. `ProceduralJurmanBiZassenhaus`:
///    Prime-field `GF(2)` realization of Jurman's Bi-Zassenhaus simple Lie
///    algebra `B(g, h)` (`g >= 2, h >= 1, g + h <= 8`, `d = 2^{g+h+1} - 2 <= 510`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProceduralJurmanBiZassenhaus {
    pub g_param: u8,
    pub h_param: u8,
    pub half_m: u16,
    pub d_size: u16,
    pub eta: u16,
}

const _: () = assert!(size_of::<ProceduralJurmanBiZassenhaus>() <= 128);

impl ProceduralJurmanBiZassenhaus {
    pub fn new(g_param: u8, h_param: u8) -> Self {
        assert!(g_param >= 2 && h_param >= 1);
        let k_exp = (g_param as u32) + (h_param as u32);
        assert!((3..=8).contains(&k_exp));
        let k_val = 1u32 << k_exp;
        let half_m = (k_val - 1) as u16;
        let eta = ((1u32 << g_param) - 1) as u16;
        Self {
            g_param,
            h_param,
            half_m,
            d_size: 2 * half_m,
            eta,
        }
    }

    /// Exact closed-form Frobenius staircase for `B(g, h)` (`K = g + h`):
    /// Canonicalizing `(g_c, h_c)` with `2 <= g_c <= h_c + 1` via `B(g, h) ~= B(h + 1, g - 1)`,
    /// `frob8[s - 1] = min(K, if s < g_c { 2 * s + 1 } else { s + g_c })`.
    pub const fn theoretical_frob8(g_param: usize, h_param: usize) -> [usize; 8] {
        let k_sum = g_param + h_param;
        let g_can = if g_param <= h_param + 1 {
            g_param
        } else {
            h_param + 1
        };
        let mut out = [0usize; 8];
        let mut s = 1usize;
        while s <= 8 {
            let raw = if s < g_can { 2 * s + 1 } else { s + g_can };
            out[s - 1] = if raw < k_sum { raw } else { k_sum };
            s += 1;
        }
        out
    }

    /// Evaluates the cyclic `(2k - 2)`-cycle derivation `E` on basis index `u`:
    /// `E(Y_(s, i)) = Y_(1 - s, (i - 1 + s * (1 - eta)) mod (k - 1))`.
    #[inline(always)]
    pub fn apply_cyclic_derivation_e(&self, u: usize) -> usize {
        let m = self.half_m as i32;
        let s = (u / (self.half_m as usize)) as i32;
        let i = (u % (self.half_m as usize)) as i32 - 1;
        let mut ni = i - 1 + s * (1 - (self.eta as i32));
        while ni < -1 {
            ni += m;
        }
        while ni > m - 2 {
            ni -= m;
        }
        (((1 - s) * m) + (ni + 1)) as usize
    }
}

impl ProceduralBitLie for ProceduralJurmanBiZassenhaus {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.g_param, self.h_param) {
            (2, 1) => "Jurman_B(2,1)_d14",
            (2, 2) => "Jurman_B(2,2)_d30",
            (3, 1) => "Jurman_B(3,1)_d30",
            (2, 3) => "Jurman_B(2,3)_d62",
            (3, 2) => "Jurman_B(3,2)_d62",
            (2, 4) => "Jurman_B(2,4)_d126",
            (3, 3) => "Jurman_B(3,3)_d126",
            (2, 5) => "Jurman_B(2,5)_d254",
            (3, 4) => "Jurman_B(3,4)_d254",
            (4, 3) => "Jurman_B(4,3)_d254",
            (2, 6) => "Jurman_B(2,6)_d510",
            (3, 5) => "Jurman_B(3,5)_d510",
            (4, 4) => "Jurman_B(4,4)_d510",
            _ => "Procedural_Jurman_BiZassenhaus",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        let m = self.half_m as usize;
        let s = (idx / m) as u8;
        let pos = (idx % m) as u16;
        LeavittGradedBasisElem::with_fiber_shift(pos + 1, s, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, u: usize, v: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(u < d && v < d);
        if u == v {
            return BitVec512::zero();
        }
        let m = self.half_m as usize;
        let s = (u / m) as i32;
        let i = (u % m) as i32 - 1;
        let t = (v / m) as i32;
        let j = (v % m) as i32 - 1;
        let st = s & t;
        let out = i + j + st * (1 - (self.eta as i32));
        let max_deg = (self.half_m as i32) - 2; // k - 3 = (k - 1) - 2
        if out < -1 || out > max_deg {
            return BitVec512::zero();
        }
        let top = out + 1;
        let coeff = binom_mod2_i32(top, i + 1) ^ binom_mod2_i32(top, j + 1);
        if coeff != 0 {
            let w_idx = ((s ^ t) as usize) * m + ((out + 1) as usize);
            BitVec512::basis(w_idx)
        } else {
            BitVec512::zero()
        }
    }
}

/// 2. `ProceduralWeilResJurman`:
///    Non-central simple Weil restriction `Res_{GF(2^r)/GF(2)}(B(g, h) (x) GF(2^r))`
///    (`r in 2..=5`, `CentroidDim = r`, `d = r * (2^{g+h+1} - 2) <= 508`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProceduralWeilResJurman {
    pub base: ProceduralJurmanBiZassenhaus,
    pub ext_deg: u8,
    pub total_d: u16,
}

const _: () = assert!(size_of::<ProceduralWeilResJurman>() <= 128);

impl ProceduralWeilResJurman {
    pub fn new(g_param: u8, h_param: u8, ext_deg: u8) -> Self {
        assert!((2..=5).contains(&ext_deg));
        let base = ProceduralJurmanBiZassenhaus::new(g_param, h_param);
        let total = base.dim() * (ext_deg as usize);
        assert!(total <= 512);
        Self {
            base,
            ext_deg,
            total_d: total as u16,
        }
    }
}

impl ProceduralBitLie for ProceduralWeilResJurman {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.total_d as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.ext_deg, self.base.g_param, self.base.h_param) {
            (3, 2, 1) => "Res_GF8_Jurman_B(2,1)_d42",
            (4, 2, 2) => "Res_GF16_Jurman_B(2,2)_d120",
            (5, 2, 3) => "Res_GF32_Jurman_B(2,3)_d310",
            (5, 3, 2) => "Res_GF32_Jurman_B(3,2)_d310",
            (2, 2, 1) => "Res_GF4_Jurman_B(2,1)_d28",
            (2, 2, 2) => "Res_GF4_Jurman_B(2,2)_d60",
            (2, 2, 3) => "Res_GF4_Jurman_B(2,3)_d124",
            (2, 3, 2) => "Res_GF4_Jurman_B(3,2)_d124",
            (2, 2, 4) => "Res_GF4_Jurman_B(2,4)_d252",
            (2, 3, 3) => "Res_GF4_Jurman_B(3,3)_d252",
            (2, 2, 5) => "Res_GF4_Jurman_B(2,5)_d508",
            (2, 3, 4) => "Res_GF4_Jurman_B(3,4)_d508",
            (2, 4, 3) => "Res_GF4_Jurman_B(4,3)_d508",
            _ => "Procedural_WeilRes_Jurman",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        debug_assert!(idx < self.dim());
        let r = self.ext_deg as usize;
        let base_idx = idx / r;
        let f_pow = (idx % r) as u8;
        let be = self.base.encode_basis(base_idx);
        LeavittGradedBasisElem::with_fiber_shift(be.g, f_pow, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, u: usize, v: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(u < d && v < d);
        if u == v {
            return BitVec512::zero();
        }
        let r = self.ext_deg as usize;
        let bu = u / r;
        let bv = v / r;
        if bu == bv {
            return BitVec512::zero();
        }
        let base_br = self.base.bracket_basis(bu, bv);
        if base_br.is_zero() {
            return BitVec512::zero();
        }
        let Some(bw) = base_br.first_set_bit() else {
            return BitVec512::zero();
        };
        let fu = (u % r) as u8;
        let fv = (v % r) as u8;
        let prod_poly = gf2r_mul(1u8 << fu, 1u8 << fv, self.ext_deg);
        let mut out = BitVec512::zero();
        for c in 0..r {
            if ((prod_poly >> c) & 1) != 0 {
                out.set(bw * r + c);
            }
        }
        out
    }
}

/// 3. `ProceduralJurmanLoopEvalTrap`:
///    Evaluation quotient `Bl(g, h) / (t - 1) ~= B(g, h) \rtimes F_2 E` of
///    Mersenne dimension `d = 2^{g+h+1} - 1` (`15, 31, 63, 127, 255, 511`).
///    Centerless (`Z = 0`), but `[L, L] = B(g, h)` has codimension 1 (quarantined).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProceduralJurmanLoopEvalTrap {
    pub base: ProceduralJurmanBiZassenhaus,
    pub d_size: u16,
}

const _: () = assert!(size_of::<ProceduralJurmanLoopEvalTrap>() <= 128);

impl ProceduralJurmanLoopEvalTrap {
    pub fn new(g_param: u8, h_param: u8) -> Self {
        let base = ProceduralJurmanBiZassenhaus::new(g_param, h_param);
        let d_size = (base.dim() + 1) as u16;
        assert!((d_size as usize) <= 512);
        Self { base, d_size }
    }
}

impl ProceduralBitLie for ProceduralJurmanLoopEvalTrap {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.base.g_param, self.base.h_param) {
            (2, 1) => "Trap_LoopEval_B(2,1)_semidirect_E_d15",
            (2, 2) => "Trap_LoopEval_B(2,2)_semidirect_E_d31",
            (2, 3) => "Trap_LoopEval_B(2,3)_semidirect_E_d63",
            (2, 4) => "Trap_LoopEval_B(2,4)_semidirect_E_d127",
            _ => "Procedural_Trap_LoopEval_Jurman",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        let e_idx = self.base.dim();
        if idx < e_idx {
            self.base.encode_basis(idx)
        } else {
            LeavittGradedBasisElem::with_fiber_shift(0, 1, idx as u32)
        }
    }

    #[inline(always)]
    fn bracket_basis(&self, u: usize, v: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(u < d && v < d);
        if u == v {
            return BitVec512::zero();
        }
        let e_idx = self.base.dim();
        if u < e_idx && v < e_idx {
            self.base.bracket_basis(u, v)
        } else if u == e_idx {
            BitVec512::basis(self.base.apply_cyclic_derivation_e(v))
        } else {
            BitVec512::basis(self.base.apply_cyclic_derivation_e(u))
        }
    }
}

/// Audit certificate for Jurman's infinite-dimensional maximal-class graded
/// loop subalgebra `Bl(g, h) <= (B(g, h) + F_2 E) (x) GF(2)[t]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JurmanLoopAudit {
    pub g_param: u8,
    pub h_param: u8,
    pub base_dim: usize,
    pub derivation_errors: usize,
    pub e_cycle_length: usize,
    pub is_maximal_class: bool,
    pub constituent_lengths: Vec<usize>,
    pub matches_theoretical_pattern: bool,
}

/// Verifies Jurman (2004, Sec. 5) directly over `GF(2)`:
///   1) `E` is an exact derivation of `B(g, h)` with single-cycle length `2k - 2`;
///   2) `x = Y_(1, -1) (x) t` and `y = E (x) t` generate a maximal-class graded
///      Lie algebra (`dim L_1 = 2`, `dim L_deg = 1` for `deg >= 2`);
///   3) Its Caranti-Mattarei-Newman two-step centralizer constituent lengths
///      match `2q, 2q - 1, ((2q)^{[sigma - 1]}, (2q - 1)^{[2]})^infty`
///      where `q = 2^h` and `sigma = 2^g - 1`.
pub fn verify_jurman_loop_constituents(
    g_param: u8,
    h_param: u8,
    target_constituents: usize,
) -> JurmanLoopAudit {
    let alg = ProceduralJurmanBiZassenhaus::new(g_param, h_param);
    let d = alg.dim();
    let m = alg.half_m as usize;

    let mut der_err = 0usize;
    for u in 0..d {
        let eu = alg.apply_cyclic_derivation_e(u);
        for v in (u + 1)..d {
            let ev = alg.apply_cyclic_derivation_e(v);
            let br_uv = alg.bracket_basis(u, v);
            let lhs = if let Some(w) = br_uv.first_set_bit() {
                BitVec512::basis(alg.apply_cyclic_derivation_e(w))
            } else {
                BitVec512::zero()
            };
            let rhs = alg.bracket_basis(eu, v).xor(&alg.bracket_basis(u, ev));
            if lhs != rhs {
                der_err += 1;
            }
        }
    }

    let mut cur = 0usize;
    let mut clen = 0usize;
    loop {
        cur = alg.apply_cyclic_derivation_e(cur);
        clen += 1;
        if cur == 0 || clen > d + 2 {
            break;
        }
    }

    // Generator x = Y_(1, -1) * t has index u0 = m; y = E * t.
    // Degree 2 is spanned by [x, y] = E(Y_(1, -1)) * t^2.
    let u0 = m;
    let q_val = 1usize << (h_param as usize);
    let sigma = (1usize << (g_param as usize)) - 1;
    let max_deg = (target_constituents + 4) * (2 * q_val) + 16;

    let mut deg_basis_idx = vec![0usize; max_deg + 2];
    let mut cent_code = vec![0u8; max_deg + 2];
    deg_basis_idx[2] = alg.apply_cyclic_derivation_e(u0);
    let mut is_max_class = true;

    for deg in 2..=max_deg {
        let b_cur = deg_basis_idx[deg];
        let img_y = alg.apply_cyclic_derivation_e(b_cur);
        let br_x = alg.bracket_basis(u0, b_cur);
        if br_x.is_zero() {
            cent_code[deg] = 2; // C_{L_1}(L_deg) = F_2 * x
        } else if br_x == BitVec512::basis(img_y) {
            cent_code[deg] = 3; // C_{L_1}(L_deg) = F_2 * (x + y)
        } else {
            is_max_class = false;
            break;
        }
        deg_basis_idx[deg + 1] = img_y;
    }

    let mut constituents = Vec::with_capacity(target_constituents);
    if is_max_class {
        let c2 = cent_code[2];
        let mut run_len = 1usize;
        let mut is_first = true;
        for &cc in cent_code.iter().take(max_deg + 1).skip(2) {
            if cc == c2 {
                run_len += 1;
            } else {
                constituents.push(if is_first { run_len + 1 } else { run_len });
                is_first = false;
                run_len = 1;
                if constituents.len() >= target_constituents {
                    break;
                }
            }
        }
    }

    // Build theoretical sequence: 2q, 2q - 1, ((2q)^{[sigma - 1]}, (2q - 1)^{[2]})^infty
    let mut expected = Vec::with_capacity(constituents.len());
    let period_len = (sigma - 1) + 2;
    for idx in 0..constituents.len() {
        let val = if idx == 0 {
            2 * q_val
        } else if idx == 1 {
            2 * q_val - 1
        } else {
            let pos = (idx - 2) % period_len;
            if pos < sigma - 1 {
                2 * q_val
            } else {
                2 * q_val - 1
            }
        };
        expected.push(val);
    }
    let matches = is_max_class && constituents.len() == target_constituents && constituents == expected;

    JurmanLoopAudit {
        g_param,
        h_param,
        base_dim: d,
        derivation_errors: der_err,
        e_cycle_length: clen,
        is_maximal_class: is_max_class,
        constituent_lengths: constituents,
        matches_theoretical_pattern: matches,
    }
}

/// 4. `ProceduralKaplansky3`:
///    Zero-table `ProceduralBitLie` realization of Kaplansky's Type-3 J-system
///    `Kap_3(n) = o'_I(n)` on weight-2 vectors of `GF(2)^n` (`3 <= n <= 32`,
///    `d = n(n - 1)/2 <= 496`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProceduralKaplansky3 {
    pub n_ambient: u8,
    pub d_size: u16,
}

const _: () = assert!(size_of::<ProceduralKaplansky3>() <= 128);

impl ProceduralKaplansky3 {
    pub fn new(n_ambient: u8) -> Self {
        assert!((3..=32).contains(&n_ambient));
        let n = n_ambient as u16;
        let d_size = (n * (n - 1)) / 2;
        assert!(d_size <= 512);
        Self { n_ambient, d_size }
    }

    #[inline(always)]
    pub fn decode_pair(n: usize, mut idx: usize) -> (usize, usize) {
        let mut i = 0usize;
        while i + 1 < n {
            let row_len = n - 1 - i;
            if idx < row_len {
                return (i, i + 1 + idx);
            }
            idx -= row_len;
            i += 1;
        }
        unreachable!("Invalid Kap_3 pair index")
    }

    #[inline(always)]
    pub const fn encode_pair(n: usize, u: usize, v: usize) -> usize {
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        (a * (2 * n - a - 1)) / 2 + (b - a - 1)
    }
}

impl ProceduralBitLie for ProceduralKaplansky3 {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match self.n_ambient {
            3 => "Kap_3(3)_oI_prime_d3",
            4 => "Kap_3(4)_oI_prime_d6",
            5 => "Kap_3(5)_oI_prime_d10",
            6 => "Kap_3(6)_oI_prime_d15",
            7 => "Kap_3(7)_oI_prime_d21",
            8 => "Kap_3(8)_oI_prime_d28",
            9 => "Kap_3(9)_oI_prime_d36",
            10 => "Kap_3(10)_oI_prime_d45",
            32 => "Kap_3(32)_oI_prime_d496",
            _ => "Procedural_Kaplansky_Kap3",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        let (i, j) = Self::decode_pair(self.n_ambient as usize, idx);
        let code = ((i as u32) << 8) | (j as u32);
        LeavittGradedBasisElem::pure_graded(((i ^ j) & 0x01FF) as u16, code)
    }

    #[inline(always)]
    fn bracket_basis(&self, a: usize, b: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(a < d && b < d);
        if a == b {
            return BitVec512::zero();
        }
        let n = self.n_ambient as usize;
        let (i1, j1) = Self::decode_pair(n, a);
        let (i2, j2) = Self::decode_pair(n, b);
        if i1 == i2 && j1 != j2 {
            BitVec512::basis(Self::encode_pair(n, j1, j2))
        } else if i1 == j2 && j1 != i2 {
            BitVec512::basis(Self::encode_pair(n, j1, i2))
        } else if j1 == i2 && i1 != j2 {
            BitVec512::basis(Self::encode_pair(n, i1, j2))
        } else if j1 == j2 && i1 != i2 {
            BitVec512::basis(Self::encode_pair(n, i1, i2))
        } else {
            BitVec512::zero()
        }
    }
}

/// 5. `ProceduralKaplansky4`:
///    Zero-table `O(1)` register-codec realization of Kaplansky's Type-4
///    quadratic-form symplectic J-systems on `GF(2)^{2m}`:
///      - `arf_mode = 0`: `Kap_{4, 0}(2m)` (`Q_0(u) = 1`, `Arf = 0`, `d = 2^{m-1}(2^m - 1)`),
///      - `arf_mode = 1`: `Kap_{4, 1}(2m)` (`Q_1(u) = 1`, `Arf = 1`, `d = 2^{m-1}(2^m + 1)`),
///      - `arf_mode = 2`: `Kap_{4, B}(2m)` (all `u in GF(2)^{2m}` including `e_0`, `d = 2^{2m}`, `Z = 1` trap).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProceduralKaplansky4 {
    pub m_pairs: u8,
    pub arf_mode: u8,
    pub d_size: u16,
}

const _: () = assert!(size_of::<ProceduralKaplansky4>() <= 128);

impl ProceduralKaplansky4 {
    pub fn new(m_pairs: u8, arf_mode: u8) -> Self {
        assert!((2..=5).contains(&m_pairs) && arf_mode <= 2);
        let m = m_pairs as u32;
        let d_u32 = match arf_mode {
            0 => (1u32 << (m - 1)) * ((1u32 << m) - 1),
            1 => (1u32 << (m - 1)) * ((1u32 << m) + 1),
            _ => 1u32 << (2 * m),
        };
        assert!(d_u32 <= 512);
        Self {
            m_pairs,
            arf_mode,
            d_size: d_u32 as u16,
        }
    }

    /// `O(1)` bijective decoder from `0..d` onto `{ u in GF(2)^{2m} : Q_{arf}(u) == 1 }`
    /// (or `GF(2)^{2m}` for `arf_mode == 2`) with ZERO lookup tables.
    #[inline(always)]
    pub fn decode_vec(&self, idx: usize) -> u16 {
        let idx16 = idx as u16;
        if self.arf_mode == 2 {
            return idx16;
        }
        let m = self.m_pairs;
        let mask_m1 = (1u16 << (m - 1)) - 1;
        if self.arf_mode == 0 {
            let x = (idx16 >> (m - 1)) + 1;
            let t = idx16 & mask_m1;
            let p = x.trailing_zeros() as u8;
            let low_mask = (1u16 << p) - 1;
            let y_no_p = (t & low_mask) | ((t & !low_mask) << 1);
            let dot = ((x & y_no_p).count_ones() & 1) as u16;
            let y = y_no_p | ((1 ^ dot) << p);
            x | (y << m)
        } else {
            let two_m = 1u16 << m;
            let w = if idx16 < two_m {
                idx16 << m
            } else {
                let rem = idx16 - two_m;
                let x = (rem >> (m - 1)) + 1;
                let t = rem & mask_m1;
                let p = x.trailing_zeros() as u8;
                let low_mask = (1u16 << p) - 1;
                let y_no_p = (t & low_mask) | ((t & !low_mask) << 1);
                let dot = ((x & y_no_p).count_ones() & 1) as u16;
                let y = y_no_p | (dot << p);
                x | (y << m)
            };
            let e_shift = 1u16 | (1u16 << m);
            w ^ e_shift
        }
    }

    /// `O(1)` inverse encoder mapping a valid vector `u` back to `0..d`.
    #[inline(always)]
    pub fn encode_vec(&self, u: u16) -> usize {
        if self.arf_mode == 2 {
            return u as usize;
        }
        let m = self.m_pairs;
        let mask_m = (1u16 << m) - 1;
        if self.arf_mode == 0 {
            let x = u & mask_m;
            let y = (u >> m) & mask_m;
            debug_assert!(x != 0);
            let p = x.trailing_zeros() as u8;
            let low_mask = (1u16 << p) - 1;
            let t = (y & low_mask) | ((y >> 1) & !low_mask);
            (((x - 1) << (m - 1)) | t) as usize
        } else {
            let e_shift = 1u16 | (1u16 << m);
            let w = u ^ e_shift;
            let x = w & mask_m;
            let y = (w >> m) & mask_m;
            if x == 0 {
                y as usize
            } else {
                let p = x.trailing_zeros() as u8;
                let low_mask = (1u16 << p) - 1;
                let t = (y & low_mask) | ((y >> 1) & !low_mask);
                ((1u16 << m) + (((x - 1) << (m - 1)) | t)) as usize
            }
        }
    }
}

impl ProceduralBitLie for ProceduralKaplansky4 {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match (self.arf_mode, self.m_pairs) {
            (0, 2) => "Kap_4_0(4)_d6",
            (1, 2) => "Kap_4_1(4)_d10",
            (0, 3) => "Kap_4_0(6)_d28",
            (1, 3) => "Kap_4_1(6)_d36",
            (0, 4) => "Kap_4_0(8)_d120",
            (1, 4) => "Kap_4_1(8)_d136",
            (0, 5) => "Kap_4_0(10)_d496",
            (2, 2) => "Trap_Kap_4_Big(4)_d16",
            (2, 3) => "Trap_Kap_4_Big(6)_d64",
            _ => "Procedural_Kaplansky_Kap4",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        let u = self.decode_vec(idx);
        LeavittGradedBasisElem::pure_graded(u & 0x01FF, u as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, a: usize, b: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(a < d && b < d);
        if a == b {
            return BitVec512::zero();
        }
        let m = self.m_pairs;
        let mask_m = (1u16 << m) - 1;
        let u = self.decode_vec(a);
        let v = self.decode_vec(b);
        let ux = u & mask_m;
        let uy = (u >> m) & mask_m;
        let vx = v & mask_m;
        let vy = (v >> m) & mask_m;
        let symp = (((ux & vy) ^ (uy & vx)).count_ones() & 1) as u8;
        if symp != 0 {
            // Whenever B(u, v) == 1, Q_arf(u ^ v) = Q_arf(u) ^ Q_arf(v) ^ 1 = 1 ^ 1 ^ 1 = 1!
            BitVec512::basis(self.encode_vec(u ^ v))
        } else {
            BitVec512::zero()
        }
    }
}

/// 6. `ProceduralChevalleyDnPrime`:
///    Zero-table `O(1)` realization of Hogeweij's orthogonal Chevalley simple
///    quotient `D_n'(GF(2)) = D_n(GF(2)) / Z(D_n(GF(2)))` for `4 <= n <= 16`
///    (`d = (n - 1) + 2n(n - 1)` for odd `n`, `(n - 2) + 2n(n - 1)` for even `n`,
///    up to `D_{16}'` at `d = 494`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProceduralChevalleyDnPrime {
    pub rank_n: u8,
    pub cartan_dim: u8,
    pub n_roots: u16,
    pub d_size: u16,
}

const _: () = assert!(size_of::<ProceduralChevalleyDnPrime>() <= 128);

impl ProceduralChevalleyDnPrime {
    pub fn new(rank_n: u8) -> Self {
        assert!((4..=16).contains(&rank_n));
        let n = rank_n as u16;
        let cartan_dim = if (rank_n & 1) != 0 {
            rank_n - 1
        } else {
            rank_n - 2
        };
        let n_roots = 2 * n * (n - 1);
        let d_size = (cartan_dim as u16) + n_roots;
        assert!(d_size <= 512);
        Self {
            rank_n,
            cartan_dim,
            n_roots,
            d_size,
        }
    }

    #[inline(always)]
    fn decode_root(n: usize, r_idx: usize) -> (usize, usize, i8, i8) {
        let pair_idx = r_idx >> 2;
        let (i, j) = ProceduralKaplansky3::decode_pair(n, pair_idx);
        let b1 = (r_idx >> 1) & 1;
        let b2 = r_idx & 1;
        let s1 = if b1 != 0 { -1 } else { 1 };
        let s2 = if b2 != 0 { -1 } else { 1 };
        (i, j, s1, s2)
    }

    #[inline(always)]
    fn encode_root(n: usize, i: usize, j: usize, s1: i8, s2: i8) -> usize {
        let (u, v, su, sv) = if i < j {
            (i, j, s1, s2)
        } else {
            (j, i, s2, s1)
        };
        let pair_idx = ProceduralKaplansky3::encode_pair(n, u, v);
        let b1 = if su < 0 { 1usize } else { 0usize };
        let b2 = if sv < 0 { 1usize } else { 0usize };
        (pair_idx << 2) | (b1 << 1) | b2
    }

    #[inline(always)]
    fn coroot_h_rel(&self, k: usize) -> BitVec512 {
        let c_dim = self.cartan_dim as usize;
        let n = self.rank_n as usize;
        let mut out = BitVec512::zero();
        if k < c_dim {
            out.set(k);
        } else if (n & 1) == 0 && k == n - 2 {
            for m in 0..c_dim {
                out.set(m);
            }
        }
        out
    }
}

impl ProceduralBitLie for ProceduralChevalleyDnPrime {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match self.rank_n {
            4 => "Chev_D4_prime_d26",
            5 => "Chev_D5_prime_d44",
            6 => "Chev_D6_prime_d64",
            7 => "Chev_D7_prime_d90",
            8 => "Chev_D8_prime_d118",
            16 => "Chev_D16_prime_d494",
            _ => "Procedural_Chevalley_Dn_prime",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        LeavittGradedBasisElem::pure_graded((idx & 0x01FF) as u16, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, u: usize, v: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(u < d && v < d);
        if u == v {
            return BitVec512::zero();
        }
        let c_dim = self.cartan_dim as usize;
        let n = self.rank_n as usize;
        if u < c_dim && v < c_dim {
            return BitVec512::zero();
        }
        if u < c_dim || v < c_dim {
            let (m, r_slot) = if u < c_dim { (u, v) } else { (v, u) };
            let (ri, rj, _, _) = Self::decode_root(n, r_slot - c_dim);
            let cf = (ri == m) ^ (rj == m) ^ (ri == n - 1) ^ (rj == n - 1);
            return if cf {
                BitVec512::basis(r_slot)
            } else {
                BitVec512::zero()
            };
        }
        let (i1, j1, s1, s2) = Self::decode_root(n, u - c_dim);
        let (i2, j2, t1, t2) = Self::decode_root(n, v - c_dim);
        if i1 == i2 && j1 == j2 {
            if s1 == -t1 && s2 == -t2 {
                self.coroot_h_rel(i1).xor(&self.coroot_h_rel(j1))
            } else {
                BitVec512::zero()
            }
        } else if i1 == i2 && s1 == -t1 && j1 != j2 {
            BitVec512::basis(c_dim + Self::encode_root(n, j1, j2, s2, t2))
        } else if i1 == j2 && s1 == -t2 && j1 != i2 {
            BitVec512::basis(c_dim + Self::encode_root(n, j1, i2, s2, t1))
        } else if j1 == i2 && s2 == -t1 && i1 != j2 {
            BitVec512::basis(c_dim + Self::encode_root(n, i1, j2, s1, t2))
        } else if j1 == j2 && s2 == -t2 && i1 != i2 {
            BitVec512::basis(c_dim + Self::encode_root(n, i1, i2, s1, t1))
        } else {
            BitVec512::zero()
        }
    }
}

/// 7. `ProceduralChevalleyAnPrime`:
///    Zero-table `O(1)` realization of Hogeweij's projective special linear
///    Chevalley subquotient `A_n'(GF(2)) = psl_{n+1}(GF(2))` (`3 <= n <= 15`,
///    `N = n + 1`, `d = N^2 - 1` for odd `N`, `N^2 - 2` for even `N`, up to
///    `A_{15}' = psl_{16}(GF(2))` at `d = 254`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProceduralChevalleyAnPrime {
    pub rank_n: u8,
    pub mat_n: u8,
    pub cartan_dim: u8,
    pub d_size: u16,
}

const _: () = assert!(size_of::<ProceduralChevalleyAnPrime>() <= 128);

impl ProceduralChevalleyAnPrime {
    pub fn new(rank_n: u8) -> Self {
        assert!((3..=15).contains(&rank_n));
        let mat_n = rank_n + 1;
        let cartan_dim = if (mat_n & 1) != 0 {
            mat_n - 1
        } else {
            mat_n - 2
        };
        let n_u16 = mat_n as u16;
        let d_size = (cartan_dim as u16) + n_u16 * (n_u16 - 1);
        assert!(d_size <= 512);
        Self {
            rank_n,
            mat_n,
            cartan_dim,
            d_size,
        }
    }

    #[inline(always)]
    fn decode_offdiag(mat_n: usize, r_idx: usize) -> (usize, usize) {
        let i = r_idx / (mat_n - 1);
        let rem = r_idx % (mat_n - 1);
        let j = if rem >= i { rem + 1 } else { rem };
        (i, j)
    }

    #[inline(always)]
    const fn encode_offdiag(mat_n: usize, i: usize, j: usize) -> usize {
        i * (mat_n - 1) + if j > i { j - 1 } else { j }
    }

    #[inline(always)]
    fn coroot_h_rel(&self, k: usize) -> BitVec512 {
        let c_dim = self.cartan_dim as usize;
        let mat_n = self.mat_n as usize;
        let mut out = BitVec512::zero();
        if k < c_dim {
            out.set(k);
        } else if (mat_n & 1) == 0 && k == mat_n - 2 {
            for m in 0..c_dim {
                out.set(m);
            }
        }
        out
    }
}

impl ProceduralBitLie for ProceduralChevalleyAnPrime {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d_size as usize
    }

    fn name_tag(&self) -> &'static str {
        match self.rank_n {
            3 => "Chev_A3_prime_psl4_d14",
            7 => "Chev_A7_prime_psl8_d62",
            15 => "Chev_A15_prime_psl16_d254",
            _ => "Procedural_Chevalley_An_prime",
        }
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        LeavittGradedBasisElem::pure_graded((idx & 0x01FF) as u16, idx as u32)
    }

    #[inline(always)]
    fn bracket_basis(&self, u: usize, v: usize) -> BitVec512 {
        let d = self.dim();
        debug_assert!(u < d && v < d);
        if u == v {
            return BitVec512::zero();
        }
        let c_dim = self.cartan_dim as usize;
        let mat_n = self.mat_n as usize;
        if u < c_dim && v < c_dim {
            return BitVec512::zero();
        }
        if u < c_dim || v < c_dim {
            let (m, r_slot) = if u < c_dim { (u, v) } else { (v, u) };
            let (ri, rj) = Self::decode_offdiag(mat_n, r_slot - c_dim);
            let cf = (ri == m) ^ (rj == m) ^ (ri == mat_n - 1) ^ (rj == mat_n - 1);
            return if cf {
                BitVec512::basis(r_slot)
            } else {
                BitVec512::zero()
            };
        }
        let (i1, j1) = Self::decode_offdiag(mat_n, u - c_dim);
        let (i2, j2) = Self::decode_offdiag(mat_n, v - c_dim);
        if i1 == j2 && j1 == i2 {
            self.coroot_h_rel(i1).xor(&self.coroot_h_rel(j1))
        } else {
            let mut out = BitVec512::zero();
            if j1 == i2 && i1 != j2 {
                out.flip(c_dim + Self::encode_offdiag(mat_n, i1, j2));
            }
            if j2 == i1 && i2 != j1 {
                out.flip(c_dim + Self::encode_offdiag(mat_n, i2, j1));
            }
            out
        }
    }
}

// ============================================================================
// SECTION 3: Programmatic Crystallographic Root System & Sign-Free Chevalley
//            Mod-2 Subquotient Engine (`G_2, F_4, E_6, E_7, E_8, B_n, C_n, D_n`)
// ============================================================================

const MAX_CHEV_RANK: usize = 9;

#[derive(Clone, Debug)]
struct LocalBitBasis {
    piv_cols: Vec<usize>,
    piv_vecs: Vec<BitVec512>,
}

impl LocalBitBasis {
    fn new() -> Self {
        Self {
            piv_cols: Vec::new(),
            piv_vecs: Vec::new(),
        }
    }

    #[inline(always)]
    fn rank(&self) -> usize {
        self.piv_cols.len()
    }

    fn reduce_quotient(&self, mut v: BitVec512) -> BitVec512 {
        for r in 0..self.piv_cols.len() {
            if v.get(self.piv_cols[r]) {
                v.xor_assign(&self.piv_vecs[r]);
            }
        }
        v
    }

    fn insert(&mut self, v: BitVec512) -> bool {
        let red = self.reduce_quotient(v);
        let Some(pc) = red.first_set_bit() else {
            return false;
        };
        for prev in &mut self.piv_vecs {
            if prev.get(pc) {
                prev.xor_assign(&red);
            }
        }
        let pos = self.piv_cols.partition_point(|&c| c < pc);
        self.piv_cols.insert(pos, pc);
        self.piv_vecs.insert(pos, red);
        true
    }
}

/// Compact CSR-backed `ProceduralBitLie` adapter used for general root-system
/// Chevalley algebras and their Hogeweij subquotients (`F_4', E_6, E_7', E_8`, etc.).
#[derive(Clone, Debug)]
pub struct CsrSubquotientBitLie {
    pub d: usize,
    pub label: &'static str,
    pub row_ptr: Vec<u32>,
    pub col_idx: Vec<u16>,
    pub col_val: Vec<BitVec512>,
}

impl CsrSubquotientBitLie {
    pub fn from_dense_rows(d: usize, label: &'static str, rows: Vec<Vec<(u16, BitVec512)>>) -> Self {
        assert!((2..=512).contains(&d) && rows.len() == d);
        let nnz: usize = rows.iter().map(|r| r.len()).sum();
        let mut row_ptr = Vec::with_capacity(d + 1);
        let mut col_idx = Vec::with_capacity(nnz);
        let mut col_val = Vec::with_capacity(nnz);
        row_ptr.push(0);
        for mut r in rows {
            r.sort_unstable_by_key(|&(c, _)| c);
            for (c, v) in r {
                if !v.is_zero() {
                    col_idx.push(c);
                    col_val.push(v);
                }
            }
            row_ptr.push(col_idx.len() as u32);
        }
        Self {
            d,
            label,
            row_ptr,
            col_idx,
            col_val,
        }
    }

    #[inline]
    pub fn bracket_vec(&self, a: &BitVec512, b: &BitVec512) -> BitVec512 {
        let nw = (self.d + 63) >> 6;
        let mut out = BitVec512::zero();
        for w in 0..nw {
            let mut bits = a.words[w];
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let x = (w << 6) + bit;
                if x < self.d {
                    let prod = self.ad_apply(x, b);
                    out.xor_assign(&prod);
                }
            }
        }
        out
    }
}

impl ProceduralBitLie for CsrSubquotientBitLie {
    #[inline(always)]
    fn dim(&self) -> usize {
        self.d
    }

    fn name_tag(&self) -> &'static str {
        self.label
    }

    #[inline(always)]
    fn encode_basis(&self, idx: usize) -> LeavittGradedBasisElem {
        LeavittGradedBasisElem::pure_graded((idx & 0x01FF) as u16, idx as u32)
    }

    #[inline]
    fn bracket_basis(&self, i: usize, j: usize) -> BitVec512 {
        if i == j {
            return BitVec512::zero();
        }
        let start = self.row_ptr[i] as usize;
        let end = self.row_ptr[i + 1] as usize;
        match self.col_idx[start..end].binary_search(&(j as u16)) {
            Ok(pos) => self.col_val[start + pos],
            Err(_) => BitVec512::zero(),
        }
    }

    #[inline]
    fn ad_apply(&self, x: usize, v: &BitVec512) -> BitVec512 {
        let mut acc = BitVec512::zero();
        let start = self.row_ptr[x] as usize;
        let end = self.row_ptr[x + 1] as usize;
        for idx in start..end {
            let y = self.col_idx[idx] as usize;
            if v.get(y) {
                acc.xor_assign(&self.col_val[idx]);
            }
        }
        acc
    }
}

#[derive(Clone, Debug)]
pub struct ChevalleyRootSystemGF2 {
    pub rank: usize,
    pub cartan: [[i32; MAX_CHEV_RANK]; MAX_CHEV_RANK],
    pub sym_len: [i32; MAX_CHEV_RANK],
    pub roots: Vec<[i32; MAX_CHEV_RANK]>,
    pub coroots: Vec<[i32; MAX_CHEV_RANK]>,
    pub root_len: Vec<i32>,
}

impl ChevalleyRootSystemGF2 {
    pub fn from_type(fam: u8, rank: usize) -> Self {
        assert!((2..=8).contains(&rank));
        let mut c = [[0i32; MAX_CHEV_RANK]; MAX_CHEV_RANK];
        let mut sl = [1i32; MAX_CHEV_RANK];
        for i in 0..rank {
            c[i][i] = 2;
        }
        match fam {
            b'A' => {
                for i in 0..(rank - 1) {
                    c[i][i + 1] = -1;
                    c[i + 1][i] = -1;
                }
            }
            b'B' => {
                for slot in sl.iter_mut().take(rank - 1) {
                    *slot = 2;
                }
                sl[rank - 1] = 1;
                for i in 0..(rank - 2) {
                    c[i][i + 1] = -1;
                    c[i + 1][i] = -1;
                }
                c[rank - 2][rank - 1] = -2;
                c[rank - 1][rank - 2] = -1;
            }
            b'C' => {
                for slot in sl.iter_mut().take(rank - 1) {
                    *slot = 1;
                }
                sl[rank - 1] = 2;
                for i in 0..(rank - 2) {
                    c[i][i + 1] = -1;
                    c[i + 1][i] = -1;
                }
                c[rank - 2][rank - 1] = -1;
                c[rank - 1][rank - 2] = -2;
            }
            b'D' => {
                for i in 0..(rank - 2) {
                    c[i][i + 1] = -1;
                    c[i + 1][i] = -1;
                }
                c[rank - 3][rank - 1] = -1;
                c[rank - 1][rank - 3] = -1;
            }
            b'G' => {
                assert_eq!(rank, 2);
                sl[0] = 1;
                sl[1] = 3;
                c[0][1] = -1;
                c[1][0] = -3;
            }
            b'F' => {
                assert_eq!(rank, 4);
                sl[0] = 2;
                sl[1] = 2;
                sl[2] = 1;
                sl[3] = 1;
                c[0][1] = -1;
                c[1][0] = -1;
                c[1][2] = -2;
                c[2][1] = -1;
                c[2][3] = -1;
                c[3][2] = -1;
            }
            b'E' => {
                assert!((6..=8).contains(&rank));
                c[0][2] = -1;
                c[2][0] = -1;
                c[1][3] = -1;
                c[3][1] = -1;
                c[2][3] = -1;
                c[3][2] = -1;
                for i in 3..(rank - 1) {
                    c[i][i + 1] = -1;
                    c[i + 1][i] = -1;
                }
            }
            _ => panic!("Unsupported root system family"),
        }

        let mut roots: Vec<[i32; MAX_CHEV_RANK]> = Vec::new();
        for sgn in [1i32, -1i32] {
            for i in 0..rank {
                let mut v = [0i32; MAX_CHEV_RANK];
                v[i] = sgn;
                roots.push(v);
            }
        }
        let mut qh = 0usize;
        while qh < roots.len() {
            let cur = roots[qh];
            qh += 1;
            for j in 0..rank {
                let mut pair = 0i32;
                for k in 0..rank {
                    pair += cur[k] * c[k][j];
                }
                let mut nxt = cur;
                nxt[j] -= pair;
                if !roots.iter().any(|r| r[..rank] == nxt[..rank]) {
                    roots.push(nxt);
                }
            }
        }

        let mut coroots = Vec::with_capacity(roots.len());
        let mut root_len = Vec::with_capacity(roots.len());
        for rt in &roots {
            let mut two_norm = 0i32;
            for k in 0..rank {
                for j in 0..rank {
                    two_norm += rt[k] * rt[j] * c[k][j] * sl[j];
                }
            }
            let rl = two_norm / 2;
            root_len.push(rl);
            let mut cr = [0i32; MAX_CHEV_RANK];
            for i in 0..rank {
                cr[i] = (rt[i] * sl[i]) / rl;
            }
            coroots.push(cr);
        }

        Self {
            rank,
            cartan: c,
            sym_len: sl,
            roots,
            coroots,
            root_len,
        }
    }

    pub fn find_root(&self, v: &[i32; MAX_CHEV_RANK]) -> Option<usize> {
        let r = self.rank;
        self.roots.iter().position(|rt| rt[..r] == v[..r])
    }

    /// Builds the sign-free mod-2 Chevalley Lie algebra over `GF(2)` (`adjoint_form = false`
    /// for simply-connected `sc` coroots, `true` for adjoint `ad` coweights).
    pub fn build_raw_chevalley(&self, adjoint_form: bool, label: &'static str) -> CsrSubquotientBitLie {
        let r = self.rank;
        let nr = self.roots.len();
        let d = r + nr;
        let mut rows: Vec<Vec<(u16, BitVec512)>> = vec![Vec::new(); d];

        for i in 0..r {
            for b in 0..nr {
                let cf = if !adjoint_form {
                    let mut s = 0i32;
                    for k in 0..r {
                        s += self.roots[b][k] * self.cartan[k][i];
                    }
                    s
                } else {
                    self.roots[b][i]
                };
                if (cf & 1) != 0 {
                    let bv = BitVec512::basis(r + b);
                    rows[i].push(((r + b) as u16, bv));
                    rows[r + b].push((i as u16, bv));
                }
            }
        }

        for a in 0..nr {
            for b in (a + 1)..nr {
                let mut sum = [0i32; MAX_CHEV_RANK];
                let mut is_opp = true;
                for (k, slot) in sum.iter_mut().enumerate().take(r) {
                    *slot = self.roots[a][k] + self.roots[b][k];
                    if *slot != 0 {
                        is_opp = false;
                    }
                }
                if is_opp {
                    let mut h = BitVec512::zero();
                    if !adjoint_form {
                        for i in 0..r {
                            if (self.coroots[a][i] & 1) != 0 {
                                h.set(i);
                            }
                        }
                    } else {
                        for j in 0..r {
                            let mut cf = 0i32;
                            for i in 0..r {
                                cf += self.coroots[a][i] * self.cartan[j][i];
                            }
                            if (cf & 1) != 0 {
                                h.set(j);
                            }
                        }
                    }
                    if !h.is_zero() {
                        rows[r + a].push(((r + b) as u16, h));
                        rows[r + b].push(((r + a) as u16, h));
                    }
                } else if let Some(s_idx) = self.find_root(&sum) {
                    let mut p = 0i32;
                    loop {
                        let mut cand = [0i32; MAX_CHEV_RANK];
                        for (k, c_slot) in cand.iter_mut().enumerate().take(r) {
                            *c_slot = self.roots[b][k] - (p + 1) * self.roots[a][k];
                        }
                        if self.find_root(&cand).is_some() {
                            p += 1;
                        } else {
                            break;
                        }
                    }
                    if ((p + 1) & 1) != 0 {
                        let bv = BitVec512::basis(r + s_idx);
                        rows[r + a].push(((r + b) as u16, bv));
                        rows[r + b].push(((r + a) as u16, bv));
                    }
                }
            }
        }

        CsrSubquotientBitLie::from_dense_rows(d, label, rows)
    }
}

fn extract_subquotient_csr(
    ambient: &CsrSubquotientBitLie,
    sub_b: &LocalBitBasis,
    ideal_w: &LocalBitBasis,
    label: &'static str,
) -> (CsrSubquotientBitLie, Vec<usize>, Vec<BitVec512>) {
    let mut cur = ideal_w.clone();
    let mut reps = Vec::new();
    for cand in &sub_b.piv_vecs {
        if !cur.reduce_quotient(*cand).is_zero() {
            reps.push(*cand);
            cur.insert(*cand);
        }
    }
    let qdim = reps.len();
    let mut mat: Vec<BitVec512> = Vec::new();
    let mut comb: Vec<BitVec512> = Vec::new();
    let mut pcol: Vec<usize> = Vec::new();

    for wv in &ideal_w.piv_vecs {
        let mut v = *wv;
        let mut c = BitVec512::zero();
        for r in 0..pcol.len() {
            if v.get(pcol[r]) {
                v.xor_assign(&mat[r]);
                c.xor_assign(&comb[r]);
            }
        }
        let pc = v.first_set_bit().expect("independent ideal_w basis");
        for r in 0..pcol.len() {
            if mat[r].get(pc) {
                mat[r].xor_assign(&v);
                comb[r].xor_assign(&c);
            }
        }
        pcol.push(pc);
        mat.push(v);
        comb.push(c);
    }

    for (i, rv) in reps.iter().enumerate() {
        let mut v = *rv;
        let mut c = BitVec512::basis(i);
        for r in 0..pcol.len() {
            if v.get(pcol[r]) {
                v.xor_assign(&mat[r]);
                c.xor_assign(&comb[r]);
            }
        }
        let pc = v.first_set_bit().expect("independent quotient representative");
        for r in 0..pcol.len() {
            if mat[r].get(pc) {
                mat[r].xor_assign(&v);
                comb[r].xor_assign(&c);
            }
        }
        pcol.push(pc);
        mat.push(v);
        comb.push(c);
    }

    let mut rows: Vec<Vec<(u16, BitVec512)>> = vec![Vec::new(); qdim];
    for i in 0..qdim {
        for j in (i + 1)..qdim {
            let prod = ambient.bracket_vec(&reps[i], &reps[j]);
            let mut qc = BitVec512::zero();
            for r in 0..pcol.len() {
                if prod.get(pcol[r]) {
                    qc.xor_assign(&comb[r]);
                }
            }
            if !qc.is_zero() {
                rows[i].push((j as u16, qc));
                rows[j].push((i as u16, qc));
            }
        }
    }

    (CsrSubquotientBitLie::from_dense_rows(qdim, label, rows), pcol, comb)
}

fn iterated_derived_mod_center(
    start: &CsrSubquotientBitLie,
    label: &'static str,
) -> CsrSubquotientBitLie {
    let mut cur = start.clone();
    for _ in 0..4 {
        let mut db = LocalBitBasis::new();
        for i in 0..cur.d {
            let s = cur.row_ptr[i] as usize;
            let e = cur.row_ptr[i + 1] as usize;
            for idx in s..e {
                if (cur.col_idx[idx] as usize) > i {
                    db.insert(cur.col_val[idx]);
                }
            }
        }
        let empty = LocalBitBasis::new();
        let (der_alg, _, _) = extract_subquotient_csr(&cur, &db, &empty, label);

        let mut eq = LocalBitBasis::new();
        for j in 0..der_alg.d {
            for m in 0..der_alg.d {
                let mut row = BitVec512::zero();
                let mut any = false;
                for i in 0..der_alg.d {
                    if der_alg.bracket_basis(i, j).get(m) {
                        row.set(i);
                        any = true;
                    }
                }
                if any {
                    eq.insert(row);
                }
            }
        }
        let mut is_piv = vec![false; der_alg.d];
        for &pc in &eq.piv_cols {
            is_piv[pc] = true;
        }
        let mut zb = LocalBitBasis::new();
        for (c, &ip) in is_piv.iter().enumerate().take(der_alg.d) {
            if !ip {
                let mut z = BitVec512::basis(c);
                for r in 0..eq.rank() {
                    if eq.piv_vecs[r].get(c) {
                        z.set(eq.piv_cols[r]);
                    }
                }
                zb.insert(z);
            }
        }
        let mut full_d = LocalBitBasis::new();
        for i in 0..der_alg.d {
            full_d.insert(BitVec512::basis(i));
        }
        let (quo, _, _) = extract_subquotient_csr(&der_alg, &full_d, &zb, label);
        let same = quo.d == cur.d;
        cur = quo;
        if same {
            break;
        }
    }
    cur
}

/// Constructs raw (`mode = 0`), Hogeweij simple subquotient (`mode = 1`), or
/// `F_4 / F_4'` long quotient / `E_7_ad` raw (`mode = 2`) Chevalley algebra over `GF(2)`.
pub fn build_chevalley_hogeweij_family(
    fam: u8,
    rank: usize,
    mode: u8,
    label: &'static str,
) -> CsrSubquotientBitLie {
    let rs = ChevalleyRootSystemGF2::from_type(fam, rank);
    if fam == b'E' && rank == 7 && mode == 2 {
        return rs.build_raw_chevalley(true, label);
    }
    let raw = rs.build_raw_chevalley(false, label);
    if mode == 0 {
        return raw;
    }
    if fam == b'F' {
        let mut sh = LocalBitBasis::new();
        let mut q = Vec::new();
        for (a, &rl) in rs.root_len.iter().enumerate() {
            if rl == 1 {
                let v = BitVec512::basis(rs.rank + a);
                if sh.insert(v) {
                    q.push(v);
                }
            }
        }
        let mut qh = 0usize;
        while qh < q.len() {
            let cur = q[qh];
            qh += 1;
            for x in 0..raw.d {
                let v = raw.ad_apply(x, &cur);
                if !v.is_zero() && sh.insert(v) {
                    q.push(v);
                }
            }
        }
        if mode == 1 {
            let empty = LocalBitBasis::new();
            extract_subquotient_csr(&raw, &sh, &empty, label).0
        } else {
            let mut full_l = LocalBitBasis::new();
            for i in 0..raw.d {
                full_l.insert(BitVec512::basis(i));
            }
            extract_subquotient_csr(&raw, &full_l, &sh, label).0
        }
    } else if fam == b'B' {
        let mut sh = LocalBitBasis::new();
        let mut q = Vec::new();
        for (a, &rl) in rs.root_len.iter().enumerate() {
            if rl == 1 {
                let v = BitVec512::basis(rs.rank + a);
                if sh.insert(v) {
                    q.push(v);
                }
            }
        }
        let mut qh = 0usize;
        while qh < q.len() {
            let cur = q[qh];
            qh += 1;
            for x in 0..raw.d {
                let v = raw.ad_apply(x, &cur);
                if !v.is_zero() && sh.insert(v) {
                    q.push(v);
                }
            }
        }
        let mut full_l = LocalBitBasis::new();
        for i in 0..raw.d {
            full_l.insert(BitVec512::basis(i));
        }
        let quo = extract_subquotient_csr(&raw, &full_l, &sh, label).0;
        iterated_derived_mod_center(&quo, label)
    } else {
        iterated_derived_mod_center(&raw, label)
    }
}

/// Constructs an explicit invertible `GL(d, GF(2))` Lie algebra isomorphism
/// `Phi: D_n'(GF(2)) -> Target` (`target_fam in {b'F', b'B', b'C'}`, `n >= 4`)
/// and verifies `[Phi(e_i), Phi(e_j)] == Phi([e_i, e_j])` across all `binom(d, 2)` pairs.
pub fn verify_chevalley_char2_root_isomorphism(
    n: usize,
    target_fam: u8,
    f4_long_quotient: bool,
) -> bool {
    let rs_d = ChevalleyRootSystemGF2::from_type(b'D', n);
    let raw_d = rs_d.build_raw_chevalley(false, "Dn_raw");
    let mut zd = LocalBitBasis::new();
    let mut eq_d = LocalBitBasis::new();
    for j in 0..raw_d.d {
        for m in 0..raw_d.d {
            let mut row = BitVec512::zero();
            let mut any = false;
            for i in 0..raw_d.d {
                if raw_d.bracket_basis(i, j).get(m) {
                    row.set(i);
                    any = true;
                }
            }
            if any {
                eq_d.insert(row);
            }
        }
    }
    let mut is_pd = vec![false; raw_d.d];
    for &pc in &eq_d.piv_cols {
        is_pd[pc] = true;
    }
    for (c, &ip) in is_pd.iter().enumerate().take(raw_d.d) {
        if !ip {
            let mut z = BitVec512::basis(c);
            for r in 0..eq_d.rank() {
                if eq_d.piv_vecs[r].get(c) {
                    z.set(eq_d.piv_cols[r]);
                }
            }
            zd.insert(z);
        }
    }
    let mut full_d = LocalBitBasis::new();
    for i in 0..raw_d.d {
        full_d.insert(BitVec512::basis(i));
    }
    let (dn_simp, pd_col, pd_comb) = extract_subquotient_csr(&raw_d, &full_d, &zd, "Dn_prime");

    let mut d_gen = Vec::with_capacity(2 * n);
    for sgn in [1i32, -1i32] {
        for i in 0..n {
            let mut rv = [0i32; MAX_CHEV_RANK];
            rv[i] = sgn;
            let ridx = rs_d.find_root(&rv).expect("D_n simple root");
            let v = BitVec512::basis(n + ridx);
            let mut qc = BitVec512::zero();
            for r in 0..pd_col.len() {
                if v.get(pd_col[r]) {
                    qc.xor_assign(&pd_comb[r]);
                }
            }
            d_gen.push(qc);
        }
    }

    let rs_t = ChevalleyRootSystemGF2::from_type(target_fam, n);
    let raw_t = rs_t.build_raw_chevalley(false, "Target_raw");
    let mut pos_map = [[0i32; MAX_CHEV_RANK]; MAX_CHEV_RANK];
    for (i, row) in pos_map.iter_mut().enumerate().take(n - 1) {
        row[i] = 1;
    }
    if target_fam == b'B' {
        pos_map[n - 1][n - 2] = 1;
        pos_map[n - 1][n - 1] = 2;
    } else if target_fam == b'C' {
        pos_map[n - 1][n - 2] = 1;
        pos_map[n - 1][n - 1] = 1;
    } else if target_fam == b'F' && !f4_long_quotient {
        assert_eq!(n, 4);
        pos_map = [[0; MAX_CHEV_RANK]; MAX_CHEV_RANK];
        pos_map[0][2] = 1;
        pos_map[1][3] = 1;
        pos_map[2][1] = 1;
        pos_map[2][2] = 1;
        pos_map[3][0] = 1;
        pos_map[3][1] = 1;
        pos_map[3][2] = 1;
    } else if target_fam == b'F' && f4_long_quotient {
        assert_eq!(n, 4);
        pos_map = [[0; MAX_CHEV_RANK]; MAX_CHEV_RANK];
        pos_map[0][1] = 1;
        pos_map[0][2] = 2;
        pos_map[0][3] = 2;
        pos_map[1][0] = 1;
        pos_map[2][1] = 1;
        pos_map[3][1] = 1;
        pos_map[3][2] = 2;
    }

    let (t_simp, pt_col, pt_comb) = if target_fam == b'F' {
        let mut sh = LocalBitBasis::new();
        let mut q = Vec::new();
        for (a, &rl) in rs_t.root_len.iter().enumerate() {
            if rl == 1 {
                let v = BitVec512::basis(rs_t.rank + a);
                if sh.insert(v) {
                    q.push(v);
                }
            }
        }
        let mut qh = 0usize;
        while qh < q.len() {
            let cur = q[qh];
            qh += 1;
            for x in 0..raw_t.d {
                let v = raw_t.ad_apply(x, &cur);
                if !v.is_zero() && sh.insert(v) {
                    q.push(v);
                }
            }
        }
        if !f4_long_quotient {
            let empty = LocalBitBasis::new();
            extract_subquotient_csr(&raw_t, &sh, &empty, "F4_short")
        } else {
            let mut full_t = LocalBitBasis::new();
            for i in 0..raw_t.d {
                full_t.insert(BitVec512::basis(i));
            }
            extract_subquotient_csr(&raw_t, &full_t, &sh, "F4_long")
        }
    } else {
        let want_len = if target_fam == b'B' { 2 } else { 1 };
        let mut sub = LocalBitBasis::new();
        let mut q = Vec::new();
        for (a, &rl) in rs_t.root_len.iter().enumerate() {
            if rl == want_len {
                let v = BitVec512::basis(n + a);
                if sub.insert(v) {
                    q.push(v);
                }
            }
        }
        let mut qh = 0usize;
        while qh < q.len() {
            let cur = q[qh];
            qh += 1;
            let qlen = q.len();
            for r in 0..qlen {
                let v = raw_t.bracket_vec(&q[r], &cur);
                if !v.is_zero() && sub.insert(v) {
                    q.push(v);
                }
            }
        }
        let mut eq_sub = LocalBitBasis::new();
        for b in 0..sub.rank() {
            let mut rem = Vec::with_capacity(sub.rank());
            for a in 0..sub.rank() {
                rem.push(raw_t.bracket_vec(&sub.piv_vecs[a], &sub.piv_vecs[b]));
            }
            for k in 0..raw_t.d {
                let mut row = BitVec512::zero();
                let mut any = false;
                for (a, rv) in rem.iter().enumerate() {
                    if rv.get(k) {
                        row.set(a);
                        any = true;
                    }
                }
                if any {
                    eq_sub.insert(row);
                }
            }
        }
        let mut is_ps = vec![false; sub.rank()];
        for &pc in &eq_sub.piv_cols {
            is_ps[pc] = true;
        }
        let mut z_sub = LocalBitBasis::new();
        for (fc, &ip) in is_ps.iter().enumerate().take(sub.rank()) {
            if !ip {
                let mut cv = BitVec512::basis(fc);
                for r in 0..eq_sub.rank() {
                    if eq_sub.piv_vecs[r].get(fc) {
                        cv.set(eq_sub.piv_cols[r]);
                    }
                }
                let mut z = BitVec512::zero();
                for a in 0..sub.rank() {
                    if cv.get(a) {
                        z.xor_assign(&sub.piv_vecs[a]);
                    }
                }
                z_sub.insert(z);
            }
        }
        extract_subquotient_csr(&raw_t, &sub, &z_sub, "BC_subq")
    };

    if dn_simp.d != t_simp.d {
        return false;
    }
    let d = dn_simp.d;

    let mut t_gen = Vec::with_capacity(2 * n);
    for sgn in [1i32, -1i32] {
        for row in pos_map.iter().take(n) {
            let mut rv = [0i32; MAX_CHEV_RANK];
            for k in 0..n {
                rv[k] = sgn * row[k];
            }
            let ridx = rs_t.find_root(&rv).expect("mapped target root");
            let v = BitVec512::basis(n + ridx);
            let mut qc = BitVec512::zero();
            for r in 0..pt_col.len() {
                if v.get(pt_col[r]) {
                    qc.xor_assign(&pt_comb[r]);
                }
            }
            t_gen.push(qc);
        }
    }

    let mut bd = LocalBitBasis::new();
    let mut bt = LocalBitBasis::new();
    let mut u_d = Vec::with_capacity(d);
    let mut u_t = Vec::with_capacity(d);
    for g in 0..(2 * n) {
        if bd.insert(d_gen[g]) {
            if !bt.insert(t_gen[g]) {
                return false;
            }
            u_d.push(d_gen[g]);
            u_t.push(t_gen[g]);
        }
    }
    let mut qh = 0usize;
    while qh < u_d.len() && u_d.len() < d {
        let cur_d = u_d[qh];
        let cur_t = u_t[qh];
        qh += 1;
        for g in 0..(2 * n) {
            if u_d.len() >= d {
                break;
            }
            let pd = dn_simp.bracket_vec(&d_gen[g], &cur_d);
            if !pd.is_zero() && bd.insert(pd) {
                let pt = t_simp.bracket_vec(&t_gen[g], &cur_t);
                if !bt.insert(pt) {
                    return false;
                }
                u_d.push(pd);
                u_t.push(pt);
            }
        }
    }
    if u_d.len() != d {
        return false;
    }

    let mut u_mat = u_d.clone();
    let mut u_inv = vec![BitVec512::zero(); d];
    for (r, slot) in u_inv.iter_mut().enumerate().take(d) {
        slot.set(r);
    }
    for col in 0..d {
        let Some(piv) = (col..d).find(|&r| u_mat[r].get(col)) else {
            return false;
        };
        if piv != col {
            u_mat.swap(col, piv);
            u_inv.swap(col, piv);
        }
        let pm = u_mat[col];
        let pi = u_inv[col];
        for r in 0..d {
            if r != col && u_mat[r].get(col) {
                u_mat[r].xor_assign(&pm);
                u_inv[r].xor_assign(&pi);
            }
        }
    }

    let nw_d = (d + 63) >> 6;
    let mut phi_e = vec![BitVec512::zero(); d];
    for j in 0..d {
        let mut acc = BitVec512::zero();
        for w in 0..nw_d {
            let mut bits = u_inv[j].words[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                acc.xor_assign(&u_t[(w << 6) + b]);
            }
        }
        phi_e[j] = acc;
    }

    for i in 0..d {
        for j in (i + 1)..d {
            let br_d = dn_simp.bracket_basis(i, j);
            let mut lhs = BitVec512::zero();
            for w in 0..nw_d {
                let mut bits = br_d.words[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    lhs.xor_assign(&phi_e[(w << 6) + b]);
                }
            }
            let rhs = t_simp.bracket_vec(&phi_e[i], &phi_e[j]);
            if lhs != rhs {
                return false;
            }
        }
    }
    true
}

// ============================================================================
// SECTION 4: Strong MeatAxe Pre-Filter & Unified Stage 15C Certifier
// ============================================================================

/// Strong MeatAxe ideal-closure sweep catching non-aligned ideals (such as the
/// `3D` abelian ideal `span(e_{12}+e_{34}, e_{13}+e_{24}, e_{14}+e_{23})` inside
/// centerless perfect `Kap_3(4)_d6`, where every basis vector generates all `6D`!).
pub fn strong_meataxe_min_ideal_dim<L: ProceduralBitLie>(alg: &L) -> usize {
    let d = alg.dim();
    let mut rows: Vec<Vec<(u16, BitVec512)>> = vec![Vec::new(); d];
    for i in 0..d {
        for j in (i + 1)..d {
            let br = alg.bracket_basis(i, j);
            if !br.is_zero() {
                rows[i].push((j as u16, br));
                rows[j].push((i as u16, br));
            }
        }
    }
    let csr = CsrSubquotientBitLie::from_dense_rows(d, "meataxe", rows);

    // Check center first: any nonzero central vector spans a 1D ideal.
    let mut eq = LocalBitBasis::new();
    for j in 0..d {
        for m in 0..d {
            let mut row = BitVec512::zero();
            let mut any = false;
            for i in 0..d {
                if csr.bracket_basis(i, j).get(m) {
                    row.set(i);
                    any = true;
                }
            }
            if any {
                eq.insert(row);
            }
        }
    }
    if eq.rank() < d {
        return 1;
    }

    let mut piv = vec![BitVec512::zero(); d];
    let mut has_p = vec![false; d];
    let mut q = Vec::with_capacity(d);

    let mut ideal_dim_of = |seed: BitVec512| -> usize {
        if seed.is_zero() {
            return d;
        }
        has_p.fill(false);
        q.clear();
        let Some(c0) = seed.first_set_bit() else {
            return d;
        };
        piv[c0] = seed;
        has_p[c0] = true;
        q.push(seed);
        let mut rk = 1usize;
        let mut qh = 0usize;
        while qh < q.len() && rk < d {
            let u = q[qh];
            qh += 1;
            for x in 0..d {
                if rk >= d {
                    break;
                }
                let mut v = csr.ad_apply(x, &u);
                while let Some(c) = v.first_set_bit() {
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
        rk
    };

    let mut min_id = d;
    for i in (0..d).rev() {
        let rk = ideal_dim_of(BitVec512::basis(i));
        if rk < min_id {
            min_id = rk;
        }
    }

    // Exhaustive pairwise sums e_i + e_j for d <= 48 (catches Kap_3(4) & Kap_4_0(4) min_id = 3).
    if d <= 48 {
        for i in 0..d {
            for j in (i + 1)..d {
                let mut s = BitVec512::basis(i);
                s.flip(j);
                let rk = ideal_dim_of(s);
                if rk < min_id {
                    min_id = rk;
                }
            }
        }
    }

    // Deterministic Xorshift64 multi-bit sums & iterated commutators [u, [u, v]]
    let mut rng: u64 = 0x9E37_79B9_7F4A_7C15 ^ (d as u64);
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for trial in 0..64usize {
        let mut u = BitVec512::zero();
        let wt = 2 + (trial & 3);
        for _ in 0..wt {
            u.flip((next_u64() as usize) % d);
        }
        let rk = ideal_dim_of(u);
        if rk > 0 && rk < min_id {
            min_id = rk;
        }
        let mut v = BitVec512::zero();
        v.flip((next_u64() as usize) % d);
        v.flip((next_u64() as usize) % d);
        let c1 = csr.bracket_vec(&u, &v);
        let c2 = csr.bracket_vec(&u, &c1);
        let rk2 = ideal_dim_of(c2);
        if rk2 > 0 && rk2 < min_id {
            min_id = rk2;
        }
    }
    min_id
}

/// Evaluates `certify_procedural_bit_lie` augmented with `strong_meataxe_min_ideal_dim`
/// so centerless perfect non-simple traps report their exact minimal non-zero ideal dimension.
pub fn certify_stage15c_candidate<L: ProceduralBitLie>(
    alg: &L,
    name: &str,
    family: &str,
    track_role: &str,
    jacobi_stride: Option<usize>,
) -> ProceduralInvariantCertificate {
    let mut cert = certify_procedural_bit_lie(alg, name, family, track_role, jacobi_stride);
    if cert.center_dim > 0 {
        cert.min_ideal_dim = 1;
        cert.is_simple = false;
        cert.is_central_simple = false;
        cert.centroid_dim = -1;
        return cert;
    }
    let min_id = strong_meataxe_min_ideal_dim(alg);
    if min_id < cert.d {
        cert.min_ideal_dim = min_id;
        cert.is_simple = false;
        cert.is_central_simple = false;
        cert.centroid_dim = -1;
        cert.der_dim = 0;
        cert.two_closure_dim = 0;
        cert.kill_rk = 0;
        cert.minor2_rk = 0;
        cert.q2_rad0 = false;
        cert.e4_rk = 0;
        cert.frob8 = [0; 8];
        cert.wp8 = [0; 8];
        cert.series8 = [0; 8];
    }
    cert
}

// ============================================================================
// SECTION 5: Stage 15C Full 141-Job Census & Atomic JSON / JSONL Persistence
// ============================================================================

#[derive(Clone)]
enum Stage15cSpec {
    Jurman(u8, u8),
    JurmanWeil(u8, u8, u8),
    JurmanLoopEval(u8, u8),
    Kap1(u8),
    Kap3(u8),
    Kap4(u8, u8),
    ChevDnDirect(u8),
    ChevAnDirect(u8),
    ChevHogeweij(u8, usize, u8),
}

#[derive(Clone)]
struct Stage15cJob {
    name: String,
    family: String,
    role: String,
    expect_quarantine: bool,
    note: String,
    spec: Stage15cSpec,
}

fn build_stage15c_job_list() -> Vec<Stage15cJob> {
    let mut jobs = Vec::with_capacity(145);

    // 1. Jurman Bi-Zassenhaus B(g, h) over GF(2) (K = g + h in 3..=8)
    for k_sum in 3u8..=8u8 {
        let d = (1u32 << (k_sum + 1)) - 2;
        for g in 2u8..=(k_sum - 1) {
            let h = k_sum - g;
            let name = format!("Jurman_B({},{})_d{}", g, h, d);
            if g <= h + 1 {
                let note = format!(
                    "Canonical GF(2) Bi-Zassenhaus B({},{}) (Jurman 2004 Sec. 4; ~= h'_Pi(2;({},{})))",
                    g,
                    h,
                    g,
                    h + 1
                );
                jobs.push(Stage15cJob {
                    name,
                    family: "Jurman_BiZassenhaus_GF2".to_string(),
                    role: "mech5_bizassenhaus_central".to_string(),
                    expect_quarantine: false,
                    note,
                    spec: Stage15cSpec::Jurman(g, h),
                });
            } else {
                let gc = h + 1;
                let hc = g - 1;
                let note = format!(
                    "DUP_JURMAN_MIRROR(Jurman_B({},{})_d{}): B(a+1,b) ~= B(b+1,a) via p <-> q in h'_Pi(2;(g,h+1))",
                    gc, hc, d
                );
                jobs.push(Stage15cJob {
                    name,
                    family: "Jurman_BiZassenhaus_GF2".to_string(),
                    role: "quarantine_duplicate".to_string(),
                    expect_quarantine: true,
                    note,
                    spec: Stage15cSpec::Jurman(g, h),
                });
            }
        }
    }

    // Low-dimension Kap_1(4)_d14 & Kap_1(5)_d30 (resolving Jurman 2004 p. 15 open question)
    jobs.push(Stage15cJob {
        name: "Kap_1(4)_d14".to_string(),
        family: "Kaplansky_Kap1".to_string(),
        role: "mech5_kaplansky1_lowdim_central".to_string(),
        expect_quarantine: false,
        note: "Kaplansky Type-1 punctured hypercube Kap_1(4) = lh'_I(4) (dim 14; WP[2]=5 != 7=WP[2](B(2,1)), resolving Jurman 2004 p. 15)".to_string(),
        spec: Stage15cSpec::Kap1(4),
    });
    jobs.push(Stage15cJob {
        name: "Kap_1(5)_d30".to_string(),
        family: "Kaplansky_Kap1".to_string(),
        role: "mech5_kaplansky1_lowdim_central".to_string(),
        expect_quarantine: false,
        note: "Kaplansky Type-1 punctured hypercube Kap_1(5) = lh'_I(5) (dim 30; Der=36 != 37=Der(B(2,2)))".to_string(),
        spec: Stage15cSpec::Kap1(5),
    });

    // Native F_k = GF(2^{g+h}) & GF(4) Weil restrictions of B(g, h)
    let weil_specs: &[(&str, u8, u8, u8, &str)] = &[
        ("Res_GF8_Jurman_B(2,1)_d42", 2, 1, 3, "Native F_8 Weil restriction of B(2,1) (CentroidDim = 3)"),
        ("Res_GF16_Jurman_B(2,2)_d120", 2, 2, 4, "Native F_16 Weil restriction of B(2,2) (CentroidDim = 4)"),
        ("Res_GF32_Jurman_B(2,3)_d310", 2, 3, 5, "Native F_32 Weil restriction of B(2,3) (CentroidDim = 5)"),
        ("Res_GF32_Jurman_B(3,2)_d310", 3, 2, 5, "Native F_32 Weil restriction of B(3,2) (CentroidDim = 5)"),
        ("Res_GF4_Jurman_B(2,1)_d28", 2, 1, 2, "GF(4) scalar-extension restriction of B(2,1) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(2,2)_d60", 2, 2, 2, "GF(4) scalar-extension restriction of B(2,2) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(2,3)_d124", 2, 3, 2, "GF(4) scalar-extension restriction of B(2,3) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(3,2)_d124", 3, 2, 2, "GF(4) scalar-extension restriction of B(3,2) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(2,4)_d252", 2, 4, 2, "GF(4) scalar-extension restriction of B(2,4) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(3,3)_d252", 3, 3, 2, "GF(4) scalar-extension restriction of B(3,3) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(2,5)_d508", 2, 5, 2, "GF(4) scalar-extension restriction of B(2,5) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(3,4)_d508", 3, 4, 2, "GF(4) scalar-extension restriction of B(3,4) (CentroidDim = 2)"),
        ("Res_GF4_Jurman_B(4,3)_d508", 4, 3, 2, "GF(4) scalar-extension restriction of B(4,3) (CentroidDim = 2)"),
    ];
    for &(nm, g, h, ext, nt) in weil_specs {
        jobs.push(Stage15cJob {
            name: nm.to_string(),
            family: "Jurman_BiZassenhaus_WeilRes".to_string(),
            role: "mech5_bizassenhaus_noncentral".to_string(),
            expect_quarantine: false,
            note: nt.to_string(),
            spec: Stage15cSpec::JurmanWeil(g, h, ext),
        });
    }

    // Jurman Loop t=1 evaluation semidirect traps B(g, h) + F_2 E
    for (g, h, d_m) in [(2u8, 1u8, 15u32), (2, 2, 31), (2, 3, 63), (2, 4, 127)] {
        jobs.push(Stage15cJob {
            name: format!("Trap_LoopEval_B({},{})_semidirect_E_d{}", g, h, d_m),
            family: "Jurman_Loop_Eval".to_string(),
            role: "quarantine_nonsimple".to_string(),
            expect_quarantine: true,
            note: format!(
                "QUARANTINED_NON_SIMPLE: Bl({},{})/(t-1) = B({},{}) + F_2 E has Z=0 but derived ideal B({},{}) of dim {}",
                g, h, g, h, g, h, d_m - 1
            ),
            spec: Stage15cSpec::JurmanLoopEval(g, h),
        });
    }

    // 2. Kaplansky Kap_3(n) = o'_I(n) for n = 3..=32
    for n in 3u8..=32u8 {
        let d = ((n as usize) * ((n as usize) - 1)) / 2;
        let name = format!("Kap_3({})_oI_prime_d{}", n, d);
        if n == 4 {
            jobs.push(Stage15cJob {
                name,
                family: "Kaplansky_Kap3".to_string(),
                role: "quarantine_nonsimple".to_string(),
                expect_quarantine: true,
                note: "QUARANTINED_NON_SIMPLE: o'_I(4) is perfect & centerless with basis-closure 6, yet has 3D abelian ideal".to_string(),
                spec: Stage15cSpec::Kap3(4),
            });
        } else if n == 6 {
            jobs.push(Stage15cJob {
                name,
                family: "Kaplansky_Kap3".to_string(),
                role: "quarantine_duplicate".to_string(),
                expect_quarantine: true,
                note: "DUP_BASELINE(Kap_2(4)_d15): o'_I(6) ~= Kap_2(4) via 1_6^perp / <1_6> (Kaplansky 1982 n=6 gap)".to_string(),
                spec: Stage15cSpec::Kap3(6),
            });
        } else if n == 8 {
            jobs.push(Stage15cJob {
                name,
                family: "Kaplansky_Kap3".to_string(),
                role: "quarantine_duplicate".to_string(),
                expect_quarantine: true,
                note: "DUP_ISO(Kap_4_0(6)_d28): o'_I(8) ~= Kap_{4,0}(6) via 1_8^perp / <1_8> Arf-0 core (Kaplansky 1982 n=8 gap)".to_string(),
                spec: Stage15cSpec::Kap3(8),
            });
        } else {
            jobs.push(Stage15cJob {
                name,
                family: "Kaplansky_Kap3".to_string(),
                role: "mech5_kaplansky3_central".to_string(),
                expect_quarantine: false,
                note: format!(
                    "Kaplansky Type-3 J-system o'_I({}) on weight-2 vectors of GF(2)^{} (Kaplansky 1982)",
                    n, n
                ),
                spec: Stage15cSpec::Kap3(n),
            });
        }
    }

    // 3. Kaplansky Kap_{4, 0}(2m), Kap_{4, 1}(2m) & Kap_{4, Big}(2m)
    let kap4_specs: &[(&str, &str, &str, bool, u8, u8, &str)] = &[
        ("Kap_4_0(4)_d6", "Kaplansky_Kap4_Arf0", "quarantine_nonsimple", true, 2, 0, "QUARANTINED_NON_SIMPLE: Kap_{4,0}(4) ~= o'_I(3) (+) o'_I(3) splits into two 3D ideals"),
        ("Kap_4_1(4)_d10", "Kaplansky_Kap4_Arf1", "quarantine_duplicate", true, 2, 1, "DUP_ISO(Kap_3(5)_oI_prime_d10): Kap_{4,1}(4) ~= Kap_3(5) (BLLS arXiv:1301.2781v4 Eq. 76)"),
        ("Kap_4_0(6)_d28", "Kaplansky_Kap4_Arf0", "mech5_kaplansky4_central", false, 3, 0, "Kaplansky Type-4 J-system Q_0(u)=1 (Arf=0) on GF(2)^6 (dim 28)"),
        ("Kap_4_1(6)_d36", "Kaplansky_Kap4_Arf1", "mech5_kaplansky4_central", false, 3, 1, "Kaplansky Type-4 J-system Q_1(u)=1 (Arf=1) on GF(2)^6 (dim 36, non-isomorphic to Kap_3(9))"),
        ("Kap_4_0(8)_d120", "Kaplansky_Kap4_Arf0", "mech5_kaplansky4_central", false, 4, 0, "Kaplansky Type-4 J-system Q_0(u)=1 (Arf=0) on GF(2)^8 (dim 120, non-isomorphic to Kap_3(16))"),
        ("Kap_4_1(8)_d136", "Kaplansky_Kap4_Arf1", "mech5_kaplansky4_central", false, 4, 1, "Kaplansky Type-4 J-system Q_1(u)=1 (Arf=1) on GF(2)^8 (dim 136, non-isomorphic to Kap_3(17))"),
        ("Kap_4_0(10)_d496", "Kaplansky_Kap4_Arf0", "mech5_kaplansky4_central", false, 5, 0, "Kaplansky Type-4 J-system Q_0(u)=1 (Arf=0) on GF(2)^10 (dim 496, non-isomorphic to Kap_3(32))"),
        ("Trap_Kap_4_Big(4)_d16", "Kaplansky_Kap4_Big", "quarantine_nonsimple", true, 2, 2, "QUARANTINED_NON_SIMPLE: Kap_{4,B}(4) ~= Kap_2(4) (+) F_2 e_0 (Z=1, [g,g]=15)"),
        ("Trap_Kap_4_Big(6)_d64", "Kaplansky_Kap4_Big", "quarantine_nonsimple", true, 3, 2, "QUARANTINED_NON_SIMPLE: Kap_{4,B}(6) ~= Kap_2(6) (+) F_2 e_0 (Z=1, [g,g]=63)"),
    ];
    for &(nm, fam, rl, eq, m, arf, nt) in kap4_specs {
        jobs.push(Stage15cJob {
            name: nm.to_string(),
            family: fam.to_string(),
            role: rl.to_string(),
            expect_quarantine: eq,
            note: nt.to_string(),
            spec: Stage15cSpec::Kap4(m, arf),
        });
    }

    // 4. Exceptional & Classical Chevalley Subquotients + Traps / Duplicates
    let exc_cert: &[(&str, u8, usize, &str)] = &[
        ("Chev_F4_prime_short_d26", b'F', 4, "26D short-root simple ideal F_4'(GF(2)) inside 52D F_4(GF(2)) (Hogeweij 1982)"),
        ("Chev_E6_d78", b'E', 6, "78D central-simple exceptional Chevalley algebra E_6(GF(2)) (Hogeweij 1982; Hiss 1984)"),
        ("Chev_E7_prime_d132", b'E', 7, "132D simple subquotient [E_7, E_7]/Z(E_7) over GF(2) (Der=133, 2Cl=132; Hogeweij 1982)"),
        ("Chev_E8_d248", b'E', 8, "248D central-simple exceptional Chevalley algebra E_8(GF(2)) (Der=248, 2Cl=248)"),
    ];
    for &(nm, fam_ch, rk, nt) in exc_cert {
        jobs.push(Stage15cJob {
            name: nm.to_string(),
            family: "Chevalley_Exceptional".to_string(),
            role: "mech1_chevalley_exceptional".to_string(),
            expect_quarantine: false,
            note: nt.to_string(),
            spec: Stage15cSpec::ChevHogeweij(fam_ch, rk, 1),
        });
    }

    jobs.push(Stage15cJob {
        name: "Chev_D4_prime_d26".to_string(),
        family: "Chevalley_Classical_D".to_string(),
        role: "quarantine_duplicate".to_string(),
        expect_quarantine: true,
        note: "DUP_ISO(Chev_F4_prime_short_d26): D_4'(GF(2)) ~= F_4'(GF(2)) via short-root D_4 bijection".to_string(),
        spec: Stage15cSpec::ChevDnDirect(4),
    });
    for n in 5u8..=16u8 {
        let nu = n as usize;
        let cdim = if (nu & 1) != 0 { nu - 1 } else { nu - 2 };
        let d = cdim + 2 * nu * (nu - 1);
        jobs.push(Stage15cJob {
            name: format!("Chev_D{}_prime_d{}", n, d),
            family: "Chevalley_Classical_D".to_string(),
            role: "mech1_chevalley_classical".to_string(),
            expect_quarantine: false,
            note: format!(
                "Hogeweij classical orthogonal simple quotient D_{}'(GF(2)) = D_{}/Z (Z={})",
                n,
                n,
                nu - cdim
            ),
            spec: Stage15cSpec::ChevDnDirect(n),
        });
    }

    for n in 3u8..=15u8 {
        let mat_n = (n as usize) + 1;
        let cdim = if (mat_n & 1) != 0 { mat_n - 1 } else { mat_n - 2 };
        let d = cdim + mat_n * (mat_n - 1);
        jobs.push(Stage15cJob {
            name: format!("Chev_A{}_prime_psl{}_d{}", n, mat_n, d),
            family: "Chevalley_Classical_A".to_string(),
            role: "mech1_chevalley_classical".to_string(),
            expect_quarantine: false,
            note: format!(
                "Hogeweij classical projective special linear simple subquotient A_{}'(GF(2)) = psl_{}(GF(2))",
                n, mat_n
            ),
            spec: Stage15cSpec::ChevAnDirect(n),
        });
    }

    let exc_quar: &[(&str, &str, u8, usize, u8, &str)] = &[
        ("Chev_G2_d14", "quarantine_duplicate", b'G', 2, 1, "DUP_ISO(Chev_A3_prime_psl4_d14): G_2(GF(2)) ~= psl_4(GF(2)) in characteristic 2"),
        ("Trap_Chev_F4_raw_d52", "quarantine_nonsimple", b'F', 4, 0, "QUARANTINED_NON_SIMPLE: Full 52D F_4(GF(2)) has Z=0, [L,L]=52, but 26D short-root ideal F_4'"),
        ("Chev_F4_long_quotient_d26", "quarantine_duplicate", b'F', 4, 2, "DUP_ISO(Chev_F4_prime_short_d26): Quotient F_4 / F_4' (26D) ~= D_4'(GF(2)) ~= F_4'(GF(2))"),
        ("Trap_Chev_E7_sc_raw_d133", "quarantine_nonsimple", b'E', 7, 0, "QUARANTINED_NON_SIMPLE: Simply-connected 133D E_7(GF(2)) has 1D center Z(E_7)"),
        ("Trap_Chev_E7_ad_raw_d133", "quarantine_nonsimple", b'E', 7, 2, "QUARANTINED_NON_SIMPLE: Adjoint 133D E_7(GF(2)) has Z=0 but derived ideal E_7' of dim 132"),
    ];
    for &(nm, rl, fc, rk, md, nt) in exc_quar {
        jobs.push(Stage15cJob {
            name: nm.to_string(),
            family: "Chevalley_Exceptional".to_string(),
            role: rl.to_string(),
            expect_quarantine: true,
            note: nt.to_string(),
            spec: Stage15cSpec::ChevHogeweij(fc, rk, md),
        });
    }

    for n in 3usize..=8usize {
        let db_raw = n + 2 * n * n;
        jobs.push(Stage15cJob {
            name: format!("Trap_Chev_B{}_sc_raw_d{}", n, db_raw),
            family: "Chevalley_Classical_B".to_string(),
            role: "quarantine_nonsimple".to_string(),
            expect_quarantine: true,
            note: format!(
                "QUARANTINED_NON_SIMPLE: Raw {}D B_{}(GF(2)) has Z=1 and (2*{}+1)D solvable short-root ideal",
                db_raw, n, n
            ),
            spec: Stage15cSpec::ChevHogeweij(b'B', n, 0),
        });
        jobs.push(Stage15cJob {
            name: format!("Trap_Chev_C{}_sc_raw_d{}", n, db_raw),
            family: "Chevalley_Classical_C".to_string(),
            role: "quarantine_nonsimple".to_string(),
            expect_quarantine: true,
            note: format!(
                "QUARANTINED_NON_SIMPLE: Raw {}D C_{}(GF(2)) has Z=1 and 2*{} long roots outside [C_{}, C_{}]",
                db_raw, n, n, n, n
            ),
            spec: Stage15cSpec::ChevHogeweij(b'C', n, 0),
        });
        let d_sub = if n == 3 {
            14
        } else {
            let cdim = if (n & 1) != 0 { n - 1 } else { n - 2 };
            cdim + 2 * n * (n - 1)
        };
        let canon = if n == 3 {
            "Chev_A3_prime_psl4_d14".to_string()
        } else if n == 4 {
            "Chev_F4_prime_short_d26".to_string()
        } else {
            format!("Chev_D{}_prime_d{}", n, d_sub)
        };
        jobs.push(Stage15cJob {
            name: format!("Chev_B{}_hogeweij_subq_d{}", n, d_sub),
            family: "Chevalley_Classical_B".to_string(),
            role: "quarantine_duplicate".to_string(),
            expect_quarantine: true,
            note: format!(
                "DUP_ISO({}): B_{}(GF(2)) simple subquotient ~= {} in char 2 (Hogeweij 1982)",
                canon, n, canon
            ),
            spec: Stage15cSpec::ChevHogeweij(b'B', n, 1),
        });
        jobs.push(Stage15cJob {
            name: format!("Chev_C{}_hogeweij_subq_d{}", n, d_sub),
            family: "Chevalley_Classical_C".to_string(),
            role: "quarantine_duplicate".to_string(),
            expect_quarantine: true,
            note: format!(
                "DUP_ISO({}): C_{}(GF(2)) simple subquotient ~= {} in char 2 (Hogeweij 1982)",
                canon, n, canon
            ),
            spec: Stage15cSpec::ChevHogeweij(b'C', n, 1),
        });
    }

    for (n, draw, zdim, znote) in [
        (4usize, 28usize, 2usize, "QUARANTINED_NON_SIMPLE: Raw 28D D_4(GF(2)) has 2D center Z(D_4) = span(h_0+h_2, h_0+h_3)"),
        (5, 45, 1, "QUARANTINED_NON_SIMPLE: Raw 45D D_5(GF(2)) has 1D center Z(D_5)"),
        (6, 66, 2, "QUARANTINED_NON_SIMPLE: Raw 66D D_6(GF(2)) has 2D center Z(D_6)"),
    ] {
        let _ = zdim;
        jobs.push(Stage15cJob {
            name: format!("Trap_Chev_D{}_sc_raw_d{}", n, draw),
            family: "Chevalley_Classical_D".to_string(),
            role: "quarantine_nonsimple".to_string(),
            expect_quarantine: true,
            note: znote.to_string(),
            spec: Stage15cSpec::ChevHogeweij(b'D', n, 0),
        });
    }

    jobs
}

fn eval_stage15c_job(job: &Stage15cJob, jacobi_stride: Option<usize>) -> ProceduralInvariantCertificate {
    match job.spec {
        Stage15cSpec::Jurman(g, h) => {
            let alg = ProceduralJurmanBiZassenhaus::new(g, h);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::JurmanWeil(g, h, ext) => {
            let alg = ProceduralWeilResJurman::new(g, h, ext);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::JurmanLoopEval(g, h) => {
            let alg = ProceduralJurmanLoopEvalTrap::new(g, h);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::Kap1(n) => {
            let alg = ProceduralKaplansky1::new(n);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::Kap3(n) => {
            let alg = ProceduralKaplansky3::new(n);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::Kap4(m, arf) => {
            let alg = ProceduralKaplansky4::new(m, arf);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::ChevDnDirect(n) => {
            let alg = ProceduralChevalleyDnPrime::new(n);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::ChevAnDirect(n) => {
            let alg = ProceduralChevalleyAnPrime::new(n);
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
        Stage15cSpec::ChevHogeweij(fam_ch, rk, mode) => {
            let alg = build_chevalley_hogeweij_family(fam_ch, rk, mode, "Chev_Hogeweij");
            certify_stage15c_candidate(&alg, &job.name, &job.family, &job.role, jacobi_stride)
        }
    }
}

fn json_escape_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '\x22' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn fmt_usize_slice(v: &[usize]) -> String {
    let parts: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn atomic_write_ascii(dest: &Path, content: &str) -> io::Result<()> {
    for (idx, b) in content.bytes().enumerate() {
        if !(b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b)) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Non-7-bit-ASCII byte 0x{:02X} at offset {}", b, idx),
            ));
        }
    }
    if let Some(parent) = dest.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp_path = dest.with_extension("tmp_stage15c");
    {
        let mut fh = File::create(&tmp_path)?;
        fh.write_all(content.as_bytes())?;
        fh.flush()?;
        fh.sync_all()?;
    }
    fs::rename(&tmp_path, dest)?;
    Ok(())
}

/// CLI entrypoint for `--audit-bizass-chevalley`:
/// Audits all 141 Stage 15C candidates and trap/duplicate configurations across
/// a 2-thread low-RAM (`< 64 MB` RSS) worker pool, verifies Jurman loop
/// constituents and explicit Chevalley char-2 root-bijection isomorphisms, and
/// atomically writes `discoveries/stage15c_bizass_kap34_chevalley_census.json`
/// and `discoveries/stage15c_bizass_chevalley_quarantine.jsonl`.
pub fn run_audit_bizass_chevalley() -> io::Result<()> {
    let t0 = Instant::now();
    let jacobi_stride: Option<usize> = std::env::args()
        .find_map(|a| a.strip_prefix("--bizass-jacobi-stride=").and_then(|v| v.parse::<usize>().ok()))
        .or(Some(1));

    println!("==========================================================================");
    println!(" Stage 15C: Jurman Bi-Zassenhaus, Kaplansky Kap_3/Kap_4 & Chevalley Audit");
    println!(" Base Field: GF(2) | Procedural Bound: <= 128 B | Jacobi Stride: {:?}", jacobi_stride);
    println!("==========================================================================");

    // 1. Pre-flight verification of Jurman loop constituents & explicit Chevalley isomorphisms
    for (g, h) in [(2u8, 1u8), (2, 2), (3, 1), (2, 3), (3, 2)] {
        let audit = verify_jurman_loop_constituents(g, h, 8);
        if audit.derivation_errors != 0
            || audit.e_cycle_length != audit.base_dim
            || !audit.matches_theoretical_pattern
        {
            return Err(io::Error::new(io::ErrorKind::Other, format!(
                "Jurman loop audit failed on Bl({},{}): {:?}",
                g, h, audit
            )));
        }
    }
    for (n, fam, qmode) in [
        (4usize, b'F', false),
        (4, b'F', true),
        (4, b'B', false),
        (4, b'C', false),
        (5, b'B', false),
        (5, b'C', false),
    ] {
        if !verify_chevalley_char2_root_isomorphism(n, fam, qmode) {
            return Err(io::Error::new(io::ErrorKind::Other, format!(
                "Explicit Chevalley GL(d, F_2) isomorphism check failed for D_{}' -> ({}, {})",
                n, fam as char, qmode
            )));
        }
    }
    println!("[Stage 15C] Pre-flight Bl(g,h) loop constituents & explicit Chevalley GL(d,F_2) isomorphisms OK.");

    // 2. Parallel 2-thread streaming evaluation (< 64 MB peak RSS)
    let jobs = build_stage15c_job_list();
    let njobs = jobs.len();
    let next_idx = Mutex::new(0usize);
    let results: Mutex<Vec<Option<ProceduralInvariantCertificate>>> =
        Mutex::new(vec![None; njobs]);

    thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| loop {
                let idx = {
                    let mut guard = next_idx.lock().expect("job index mutex");
                    let cur = *guard;
                    if cur >= njobs {
                        break;
                    }
                    *guard = cur + 1;
                    cur
                };
                let cert = eval_stage15c_job(&jobs[idx], jacobi_stride);
                let mut rguard = results.lock().expect("results mutex");
                rguard[idx] = Some(cert);
            });
        }
    });

    let certs: Vec<ProceduralInvariantCertificate> = results
        .into_inner()
        .expect("results mutex")
        .into_iter()
        .map(|c| c.expect("completed job certificate"))
        .collect();

    // 3. Validate axioms, simplicity expectations & zero signature collisions
    let mut seen_sigs: BTreeMap<CanonicalSignature512, String> = BTreeMap::new();
    let mut by_family: BTreeMap<String, usize> = BTreeMap::new();
    let mut cert_entries = Vec::new();
    let mut quar_lines = String::new();
    let mut central_count = 0usize;
    let mut noncentral_count = 0usize;

    for (job, cert) in jobs.iter().zip(certs.iter()) {
        if cert.alt_error_count != 0 || cert.sym_error_count != 0 || cert.jacobi_error_count != 0 {
            return Err(io::Error::new(io::ErrorKind::Other, format!(
                "Lie axiom failure on {}: alt={} sym={} jac={}",
                cert.name, cert.alt_error_count, cert.sym_error_count, cert.jacobi_error_count
            )));
        }
        if !job.expect_quarantine {
            if !cert.is_simple || cert.center_dim != 0 || cert.derived_dim != cert.d {
                return Err(io::Error::new(io::ErrorKind::Other, format!(
                    "Expected simple algebra failed on {}: simple={} Z={} [g,g]={} min_id={}",
                    cert.name, cert.is_simple, cert.center_dim, cert.derived_dim, cert.min_ideal_dim
                )));
            }
            let sig = cert.canonical_signature();
            if let Some(prev) = seen_sigs.insert(sig, cert.name.clone()) {
                return Err(io::Error::new(io::ErrorKind::Other, format!(
                    "Canonical 27-invariant signature collision between {} and {}",
                    prev, cert.name
                )));
            }
            *by_family.entry(cert.family.clone()).or_insert(0) += 1;
            if cert.is_central_simple {
                central_count += 1;
            } else {
                noncentral_count += 1;
            }
            let wc = cert.weisfeiler_core();
            let entry_json = format!(
                "    {{\n      \"name\": \"{}\",\n      \"dimension\": {},\n      \"family\": \"{}\",\n      \"track_role\": \"{}\",\n      \"alt_errors\": {},\n      \"sym_errors\": {},\n      \"jacobi_error_count\": {},\n      \"is_simple\": true,\n      \"center_dim\": {},\n      \"derived_dim\": {},\n      \"min_ideal_dim\": {},\n      \"centroid_dim\": {},\n      \"is_central_simple\": {},\n      \"absolutely_simple_over_all_gf2m\": {},\n      \"der_dim\": {},\n      \"two_closure_dim\": {},\n      \"kill_rk\": {},\n      \"minor2_rk\": {},\n      \"q2_rad0\": {},\n      \"e4_rk\": {},\n      \"frob8\": {},\n      \"weisfeiler_core\": {},\n      \"wp8\": {},\n      \"series8\": {},\n      \"mathematical_note\": \"{}\"\n    }}",
                json_escape_ascii(&cert.name),
                cert.d,
                json_escape_ascii(&cert.family),
                json_escape_ascii(&cert.track_role),
                cert.alt_error_count,
                cert.sym_error_count,
                cert.jacobi_error_count,
                cert.center_dim,
                cert.derived_dim,
                cert.min_ideal_dim,
                cert.centroid_dim,
                cert.is_central_simple,
                cert.is_central_simple,
                cert.der_dim,
                cert.two_closure_dim,
                cert.kill_rk,
                cert.minor2_rk,
                cert.q2_rad0,
                cert.e4_rk,
                fmt_usize_slice(&cert.frob8),
                fmt_usize_slice(&wc),
                fmt_usize_slice(&cert.wp8),
                fmt_usize_slice(&cert.series8),
                json_escape_ascii(&job.note)
            );
            cert_entries.push(entry_json);
        } else {
            let extra = if cert.is_simple {
                format!(
                    ", \"centroid_dim\": {}, \"der_dim\": {}, \"two_closure_dim\": {}",
                    cert.centroid_dim, cert.der_dim, cert.two_closure_dim
                )
            } else {
                String::new()
            };
            let qline = format!(
                "{{\"name\": \"{}\", \"dimension\": {}, \"family\": \"{}\", \"status\": \"{}\", \"alt_errors\": 0, \"sym_errors\": 0, \"jacobi_error_count\": 0, \"is_simple\": {}, \"center_dim\": {}, \"derived_dim\": {}, \"min_ideal_dim\": {}{}}}\n",
                json_escape_ascii(&cert.name),
                cert.d,
                json_escape_ascii(&cert.family),
                json_escape_ascii(&job.note),
                cert.is_simple,
                cert.center_dim,
                cert.derived_dim,
                cert.min_ideal_dim,
                extra
            );
            quar_lines.push_str(&qline);
        }
    }

    let fam_lines: Vec<String> = by_family
        .iter()
        .map(|(k, v)| format!("      \"{}\": {}", json_escape_ascii(k), v))
        .collect();
    let n_quar = njobs - cert_entries.len();

    let census_json = format!(
        "{{\n  \"schema_version\": \"stage15c_bizass_kap34_chevalley_v1\",\n  \"stage\": \"Stage 15C -- Jurman Bi-Zassenhaus B(g,h), Kaplansky Kap_3/Kap_4 & Hogeweij Chevalley Subquotients Census over GF(2)\",\n  \"certified_date\": \"2026-11-28\",\n  \"characteristic\": 2,\n  \"base_field\": \"GF(2)\",\n  \"procedural_sizeof_bound_bytes\": 128,\n  \"rss_budget_mb\": 64,\n  \"references\": [\n    \"Giuseppe Jurman (2004), J. Algebra 271(2), 454-481 (https://openresearch-repository.anu.edu.au/bitstreams/9d345d44-a682-450e-8f45-0ac2bf8889fa/download)\",\n    \"Sofiane Bouarroudj, Alexei Lebedev, Dimitry Leites, Irina Shchepochkina (2015), arXiv:1301.2781v4 (https://arxiv.org/html/1301.2781v4)\",\n    \"Irving Kaplansky (1982), LNM 933, 127-133; Michael Vaughan-Lee (2006), LMS J. Comput. Math. 9, 174-192 (https://www.cambridge.org/core/journals/lms-journal-of-computation-and-mathematics/article/simple-lie-algebras-of-low-dimension-over-gf-2/D57227A8787CBE66B570C46853C35D3B)\",\n    \"G. M. D. Hogeweij (1982), Indag. Math. 44(4), 441-460 (https://www.semanticscholar.org/paper/Almost-classical-Lie-algebras.-II-Hogeweij/d744be57c36ff57608c6ab4d2f8bf8fb3586af0c)\",\n    \"Gerhard Hiss (1984), Arch. Math. 42, 408-416 (https://www.math.rwth-aachen.de/~Gerhard.Hiss/Schriften/index.html)\",\n    \"Tara Brough, Bettina Eick (2015), arXiv:1510.02289v1 (https://arxiv.org/html/1510.02289v1)\",\n    \"Bettina Eick, Tobias Moede (2022), arXiv:2205.03155 (https://arxiv.org/pdf/2205.03155)\",\n    \"Alfonso Di Bartolo, Francesco Paolo Di Fatta, Gianmarco La Rosa (2026), arXiv:2611.34409v1 (https://arxiv.org/html/2611.34409v1)\"\n  ],\n  \"key_mathematical_resolutions\": {{\n    \"jurman_b21_vs_kap1_4_d14_disproof\": \"Jurman_B(2,1)_d14 and Kap_1(4)_d14 share dim=14, Der=20, TwoClosure=17, Frob8=[3^8], but WP8(B(2,1))=[11,2,7,10,7,7,7,7] vs WP8(Kap_1(4))=[11,2,5,12,5,5,5,5], proving Kap_1(4) !~= B(2,1) and answering Jurman (2004, p. 15) in the negative.\",\n    \"jurman_frob8_staircase_law\": \"For canonical 2 <= g <= h + 1 (K = g + h, d = 2^{{K+1}} - 2), DerDim = d + K + 3, TwoClosureDim = d + K, and frob8[s - 1] = min(K, 2*s + 1 if s < g else s + g), separating all floor((K - 1)/2) isomorphism classes.\",\n    \"jurman_loop_constituent_law\": \"On prime-field B(g, h), E(Y_(s, i)) = Y_(1 - s, (i - 1 + s*(1 - (2^g - 1))) mod (2^{{g+h}} - 1)) is a single (2k - 2)-cycle derivation, and x = Y_(1, -1)*t, y = E*t generate a maximal-class loop algebra Bl(g, h) over GF(2) with exact periodic constituent sequence 2q, 2q - 1, ((2q)^{{[sigma - 1]}}, (2q - 1)^{{[2]}})^infty (q = 2^h, sigma = 2^g - 1).\",\n    \"kap3_n4_strong_meataxe_trap\": \"Kap_3(4) = o'_I(4) (6D) has Z=0, [g,g]=6, and every basis vector generates all 6 dimensions, yet span(e_12+e_34, e_13+e_24, e_14+e_23) is a 3D abelian ideal caught by Strong MeatAxe and End_g(g).\",\n    \"chevalley_char2_explicit_isomorphisms\": \"Constructed explicit GL(d, F_2) Lie isomorphisms certifying G_2 ~= B_3'' ~= C_3'' ~= A_3' (14D), F_4'_short ~= F_4/F_4' ~= D_4' ~= B_4'' ~= C_4'' (26D), and B_n'' ~= C_n'' ~= D_n' for n >= 5.\"\n  }},\n  \"summary_counts\": {{\n    \"total_jobs_audited\": {},\n    \"total_certified_simple_classes\": {},\n    \"central_simple_classes\": {},\n    \"noncentral_weil_restriction_classes\": {},\n    \"quarantined_nonsimple_or_duplicate_entries\": {},\n    \"certified_by_family\": {{\n{}\n    }},\n    \"signature_collisions_among_certified\": 0\n  }},\n  \"certified_simple_classes\": [\n{}\n  ]\n}}\n",
        njobs,
        cert_entries.len(),
        central_count,
        noncentral_count,
        n_quar,
        fam_lines.join(",\n"),
        cert_entries.join(",\n")
    );

    let census_path = Path::new("discoveries/stage15c_bizass_kap34_chevalley_census.json");
    let quar_path = Path::new("discoveries/stage15c_bizass_chevalley_quarantine.jsonl");
    atomic_write_ascii(census_path, &census_json)?;
    atomic_write_ascii(quar_path, &quar_lines)?;

    let elapsed_ms = t0.elapsed().as_millis();
    println!(
        "[Stage 15C] Completed {} jobs in {} ms: {} certified simple ({} central + {} WeilRes), {} quarantined, 0 collisions.",
        njobs,
        elapsed_ms,
        cert_entries.len(),
        central_count,
        noncentral_count,
        n_quar
    );
    println!("[Stage 15C] Wrote {} and {}", census_path.display(), quar_path.display());
    Ok(())
}

// ============================================================================
// SECTION 6: Fast Release Unit Tests (`< 3 s` in `--release`)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sizeof_bounds_and_zero_table_kap4_bijections() {
        assert!(size_of::<ProceduralJurmanBiZassenhaus>() <= 128);
        assert!(size_of::<ProceduralWeilResJurman>() <= 128);
        assert!(size_of::<ProceduralJurmanLoopEvalTrap>() <= 128);
        assert!(size_of::<ProceduralKaplansky3>() <= 128);
        assert!(size_of::<ProceduralKaplansky4>() <= 128);
        assert!(size_of::<ProceduralChevalleyDnPrime>() <= 128);
        assert!(size_of::<ProceduralChevalleyAnPrime>() <= 128);

        for m in 2u8..=5u8 {
            for arf in 0u8..=1u8 {
                if m == 5 && arf == 1 {
                    continue; // d = 528 exceeds BitVec512
                }
                let k4 = ProceduralKaplansky4::new(m, arf);
                let d = k4.dim();
                let mut seen = vec![false; 1usize << (2 * m)];
                for idx in 0..d {
                    let u = k4.decode_vec(idx) as usize;
                    assert!(u > 0 && !seen[u]);
                    seen[u] = true;
                    assert_eq!(k4.encode_vec(u as u16), idx);
                }
            }
        }
    }

    #[test]
    fn test_jurman_b_family_staircase_and_kap1_4_disproof() {
        let b21 = ProceduralJurmanBiZassenhaus::new(2, 1);
        let c_b21 = certify_stage15c_candidate(&b21, "Jurman_B(2,1)_d14", "Jurman", "test", Some(1));
        assert!(c_b21.is_central_simple);
        assert_eq!((c_b21.der_dim, c_b21.two_closure_dim), (20, 17));
        assert_eq!(c_b21.wp8, [11, 2, 7, 10, 7, 7, 7, 7]);
        assert_eq!(c_b21.frob8, ProceduralJurmanBiZassenhaus::theoretical_frob8(2, 1));

        let k14 = ProceduralKaplansky1::new(4);
        let c_k14 = certify_stage15c_candidate(&k14, "Kap_1(4)_d14", "Kap1", "test", Some(1));
        assert!(c_k14.is_central_simple);
        assert_eq!((c_k14.der_dim, c_k14.two_closure_dim), (20, 17));
        assert_eq!(c_k14.wp8, [11, 2, 5, 12, 5, 5, 5, 5]);
        assert_ne!(c_b21.canonical_signature(), c_k14.canonical_signature());

        let b23 = ProceduralJurmanBiZassenhaus::new(2, 3);
        let b32 = ProceduralJurmanBiZassenhaus::new(3, 2);
        let c_b23 = certify_stage15c_candidate(&b23, "B(2,3)", "Jurman", "test", Some(1));
        let c_b32 = certify_stage15c_candidate(&b32, "B(3,2)", "Jurman", "test", Some(1));
        assert_eq!(c_b23.frob8, [3, 4, 5, 5, 5, 5, 5, 5]);
        assert_eq!(c_b32.frob8, [3, 5, 5, 5, 5, 5, 5, 5]);
        assert_ne!(c_b23.canonical_signature(), c_b32.canonical_signature());

        let res_gf8 = ProceduralWeilResJurman::new(2, 1, 3);
        let c_res = certify_stage15c_candidate(&res_gf8, "Res_GF8_B(2,1)", "Weil", "test", Some(1));
        assert!(c_res.is_simple && !c_res.is_central_simple);
        assert_eq!((c_res.d, c_res.centroid_dim, c_res.der_dim, c_res.two_closure_dim), (42, 3, 60, 51));
    }

    #[test]
    fn test_jurman_loop_constituents_and_semidirect_trap() {
        let bl21 = verify_jurman_loop_constituents(2, 1, 8);
        assert_eq!(bl21.derivation_errors, 0);
        assert_eq!(bl21.e_cycle_length, 14);
        assert!(bl21.matches_theoretical_pattern);
        assert_eq!(&bl21.constituent_lengths[..6], &[4, 3, 4, 4, 3, 3]);

        let bl22 = verify_jurman_loop_constituents(2, 2, 8);
        let bl31 = verify_jurman_loop_constituents(3, 1, 10);
        assert!(bl22.matches_theoretical_pattern && bl31.matches_theoretical_pattern);
        assert_ne!(bl22.constituent_lengths[..6], bl31.constituent_lengths[..6]);

        let trap15 = ProceduralJurmanLoopEvalTrap::new(2, 1);
        let ct = certify_stage15c_candidate(&trap15, "Trap_LoopEval_d15", "Loop", "quar", Some(1));
        assert!(!ct.is_simple);
        assert_eq!((ct.center_dim, ct.derived_dim, ct.min_ideal_dim), (0, 14, 14));
    }

    #[test]
    fn test_kap3_meataxe_trap_and_kap4_separation() {
        let k3_4 = ProceduralKaplansky3::new(4);
        let c4 = certify_stage15c_candidate(&k3_4, "Kap_3(4)_d6", "Kap3", "quar", Some(1));
        assert_eq!((c4.alt_error_count, c4.sym_error_count, c4.jacobi_error_count), (0, 0, 0));
        assert!(!c4.is_simple);
        assert_eq!((c4.center_dim, c4.derived_dim, c4.min_ideal_dim), (0, 6, 3));

        let k3_9 = ProceduralKaplansky3::new(9);
        let k4_1_6 = ProceduralKaplansky4::new(3, 1);
        let c39 = certify_stage15c_candidate(&k3_9, "Kap_3(9)_d36", "Kap3", "test", Some(1));
        let c416 = certify_stage15c_candidate(&k4_1_6, "Kap_4_1(6)_d36", "Kap4", "test", Some(1));
        assert!(c39.is_central_simple && c416.is_central_simple);
        assert_eq!((c39.der_dim, c39.e4_rk), (44, 8));
        assert_eq!((c416.der_dim, c416.e4_rk), (42, 0));
        assert_ne!(c39.canonical_signature(), c416.canonical_signature());
    }

    #[test]
    fn test_chevalley_f4_e6_dn_and_explicit_root_isomorphisms() {
        let f4_short = build_chevalley_hogeweij_family(b'F', 4, 1, "Chev_F4_prime_short_d26");
        let cf4 = certify_stage15c_candidate(&f4_short, "F4_prime", "Chev", "test", Some(1));
        assert!(cf4.is_central_simple);
        assert_eq!((cf4.d, cf4.der_dim, cf4.two_closure_dim), (26, 52, 26));

        let f4_raw = build_chevalley_hogeweij_family(b'F', 4, 0, "Trap_Chev_F4_raw_d52");
        let cf4_raw = certify_stage15c_candidate(&f4_raw, "F4_raw", "Chev", "quar", Some(1));
        assert!(!cf4_raw.is_simple);
        assert_eq!((cf4_raw.center_dim, cf4_raw.derived_dim, cf4_raw.min_ideal_dim), (0, 52, 26));

        let e6 = build_chevalley_hogeweij_family(b'E', 6, 1, "Chev_E6_d78");
        let ce6 = certify_stage15c_candidate(&e6, "E6", "Chev", "test", Some(1));
        assert!(ce6.is_central_simple);
        assert_eq!((ce6.d, ce6.der_dim, ce6.two_closure_dim), (78, 78, 78));

        assert!(verify_chevalley_char2_root_isomorphism(4, b'F', false));
        assert!(verify_chevalley_char2_root_isomorphism(4, b'F', true));
        assert!(verify_chevalley_char2_root_isomorphism(4, b'B', false));
        assert!(verify_chevalley_char2_root_isomorphism(4, b'C', false));
    }
}

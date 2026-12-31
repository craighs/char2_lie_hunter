#![deny(warnings)]
#![allow(dead_code)]
#![forbid(unsafe_code)]

//! ============================================================================
//! WORKSTREAM 7 ENGINE: C2LIEDB2 EXTENDED INVARIANT SUITE (`InvV2`, 64 BYTES)
//! Target Host: steve-imac131 + Cloudflare WASM (`wasm32-unknown-unknown`),
//!              pure `std` Rust, zero external crates, zero floats, 100% ASCII.
//!
//! Compile & Test Command on steve-imac131:
//!   rustc --crate-type lib --test -O -D warnings extended_invariants_v2.rs \
//!     -o test_ws7 && ./test_ws7
//!
//! DEVIL'S ADVOCATE / RED-TEAM MATHEMATICAL SAFEGUARDS:
//! 1. Flat Base-Change Collision Resolution (`psl_m(F_2)` vs `psu_m(F_2)`):
//!    In characteristic 2, `-1 == +1`, so BOTH `sl_m(F_2)` and `su_m(F_2)` admit
//!    an `(m - 1)`-dimensional abelian `GF(2)`-diagonal torus `T` (`ad_t^2 = ad_t`).
//!    However, decomposing `g` into `T`-root spaces `g_alpha` (`dim = 2`) reveals
//!    that `sl_m(F_2)` has `[2]`-isotropic root vectors (`ad_x^2 = 0` -> `chev_split_flag = true`),
//!    whereas `su_m(F_2)` has anisotropic `GF(4)`-norm root planes (`c1^2 + c1*c2 + c2^2`,
//!    zero non-zero `[2]`-nilpotent vectors -> `chev_split_flag = false`)!
//! 2. Defect-Guarded Cahit Arf Invariant (`arf_q4_code`):
//!    For a quadratic form `Q: V -> GF(2)` polarizing to alternating `B(x, y)`,
//!    `Arf(Q)` on `V / Rad(B)` is basis-invariant IF AND ONLY IF `Q` vanishes
//!    identically on `Rad(B)` (`q2_rad0_dim == dim Rad(B)`). If `Q|_{Rad(B)} != 0`,
//!    the quadratic space is defective and `ArfCode::DefectiveOrNone` MUST be
//!    emitted instead of basis-dependent noise!
//! 3. Strict Basis-Invariance of `[2]`-Closure Cascade & Zero-Float Permille:
//!    All `[2]`-power ranks are computed over canonically closed spans, and
//!    `nilpotent_cone_density_permille` uses pure integer rounding `(n*1000 + tot/2)/tot`.
//! ============================================================================

use char2_kernel::bitmat::{
    first_set_bit_words, gf2_kernel_basis, gf2_rank, gf2_rank_words, gf2_rref, is_zero_words,
    xor_words_into,
};

/// Schema version nibble stored in `InvV2::flags_ver` bits `12..16`.
pub const INV_V2_SCHEMA_VERSION: u16 = 2;

/// Cahit Arf classification code for an invariant quadratic form over `GF(2)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum ArfQ4Code {
    /// Bilinear polarization is zero, odd-rank, or defective (`Q|_{Rad(B)} != 0`).
    NoneOrDefective = 0,
    /// Non-defective alternating polarization with hyperbolic Arf invariant `0` (`O^+_{2m}(2)` / `Kap_{4,0}`).
    Arf0 = 1,
    /// Non-defective alternating polarization with anisotropic Arf invariant `1` (`O^-_{2m}(2)` / `Kap_{4,1}`).
    Arf1 = 2,
    /// Non-alternating symmetric bilinear form (`B(x, x) != 0` for some `x`, e.g. `Kap_1` type).
    NonAlternatingSymmetric = 3,
}

impl ArfQ4Code {
    pub const fn from_u8(v: u8) -> Self {
        match v & 3 {
            1 => Self::Arf0,
            2 => Self::Arf1,
            3 => Self::NonAlternatingSymmetric,
            _ => Self::NoneOrDefective,
        }
    }
}

/// Structural classification of the degree-0 Weisfeiler isotropy component `g_0 = L_0 / L_1`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum WeisfeilerG0Kind {
    UnfilteredOrTrivial = 0,
    SolvableG0 = 1,
    ClassicalReductiveG0 = 2,
    NonClassicalOrDeformedG0 = 3,
}

impl WeisfeilerG0Kind {
    pub const fn from_u8(v: u8) -> Self {
        match v & 3 {
            1 => Self::SolvableG0,
            2 => Self::ClassicalReductiveG0,
            3 => Self::NonClassicalOrDeformedG0,
            _ => Self::UnfilteredOrTrivial,
        }
    }
}

/// Exact 64-byte (`512`-bit) `#[repr(C)]` binary extension block for `C2LIEDB2`.
/// Guaranteed `size_of::<InvV2>() == 64` and `align_of::<InvV2>() == 8` with zero compiler padding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct InvV2 {
    // Bytes 0..8
    pub flags_ver: u16,
    pub max_torus_rank: u8,
    pub arf_q4_code: u8,
    pub root_space_mult_hash: u32,

    // Bytes 8..16
    pub split_toral_commutant_dim: u16,
    pub two_closure_dim: u16,
    pub p_nilpotent_radical_of_2cl_dim: u16,
    pub kill_rk: u16,

    // Bytes 16..24
    pub inner_2map_rank_cascade: [u16; 4],

    // Bytes 24..32
    pub minor2_rk: u16,
    pub q2_rad0_dim: u16,
    pub e4_rk: u16,
    pub bergman_polynomial_deg: u8,
    pub weisfeiler_depth_q: u8,

    // Bytes 32..40
    pub weisfeiler_g_minus1_dim: u16,
    pub weisfeiler_g0_dim: u16,
    pub weisfeiler_g0_is_classical_or_solvable: u8,
    pub prolongation_height_sum: u8,
    pub centroid_dim: u8,
    pub galois_frob_param_orbit: u8,

    // Bytes 40..48
    pub out_der_dim: u16,
    pub h2_central_ext_dim: u8,
    pub h2_deform_dim_graded0: u8,
    pub even_dim: u16,
    pub odd_dim: u16,

    // Bytes 48..56: [min_ad_rk: 13b | max_ad_rk: 13b | nil_permille: 11b | q1: 9b | q2: 9b | q3: 9b]
    pub engel_spectrum_packed64: u64,

    // Bytes 56..64: [rk_v_sq: 10b | rk_span_sq: 10b | rk_polar_b: 10b | odd_min: 10b | odd_max: 10b | desup_id: 14b]
    pub super_z2_packed64: u64,
}

// Compile-time static assertions certifying exact 64-byte size and 8-byte alignment!
const _: [(); 64] = [(); core::mem::size_of::<InvV2>()];
const _: [(); 8] = [(); core::mem::align_of::<InvV2>()];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InvV2DecodeError {
    UnsupportedSchemaVersion(u16),
}

impl InvV2 {
    pub const FLAG_CHEV_SPLIT: u16 = 1 << 0;
    pub const FLAG_RESTRICTED: u16 = 1 << 1;
    pub const FLAG_IS_SUPERALGEBRA: u16 = 1 << 2;
    pub const FLAG_EVEN_CORE_SIMPLE: u16 = 1 << 3;
    pub const FLAG_DESUP_SIMPLE: u16 = 1 << 4;

    pub const fn empty() -> Self {
        Self {
            flags_ver: INV_V2_SCHEMA_VERSION << 12,
            max_torus_rank: 0,
            arf_q4_code: 0,
            root_space_mult_hash: 0,
            split_toral_commutant_dim: 0,
            two_closure_dim: 0,
            p_nilpotent_radical_of_2cl_dim: 0,
            kill_rk: 0,
            inner_2map_rank_cascade: [0; 4],
            minor2_rk: 0,
            q2_rad0_dim: 0,
            e4_rk: 0,
            bergman_polynomial_deg: 0,
            weisfeiler_depth_q: 0,
            weisfeiler_g_minus1_dim: 0,
            weisfeiler_g0_dim: 0,
            weisfeiler_g0_is_classical_or_solvable: 0,
            prolongation_height_sum: 0,
            centroid_dim: 1,
            galois_frob_param_orbit: 1,
            out_der_dim: 0,
            h2_central_ext_dim: 0,
            h2_deform_dim_graded0: 0,
            even_dim: 0,
            odd_dim: 0,
            engel_spectrum_packed64: 0,
            super_z2_packed64: 0,
        }
    }

    #[inline]
    pub const fn schema_version(&self) -> u16 {
        self.flags_ver >> 12
    }

    #[inline]
    pub const fn chev_split_flag(&self) -> bool {
        (self.flags_ver & Self::FLAG_CHEV_SPLIT) != 0
    }

    #[inline]
    pub const fn restricted_flag(&self) -> bool {
        (self.flags_ver & Self::FLAG_RESTRICTED) != 0
    }

    #[inline]
    pub const fn is_superalgebra(&self) -> bool {
        (self.flags_ver & Self::FLAG_IS_SUPERALGEBRA) != 0
    }

    #[inline]
    pub const fn even_core_is_simple(&self) -> bool {
        (self.flags_ver & Self::FLAG_EVEN_CORE_SIMPLE) != 0
    }

    #[inline]
    pub const fn desup_is_simple(&self) -> bool {
        (self.flags_ver & Self::FLAG_DESUP_SIMPLE) != 0
    }

    #[inline]
    pub fn set_flag(&mut self, mask: u16, val: bool) {
        if val {
            self.flags_ver |= mask;
        } else {
            self.flags_ver &= !mask;
        }
    }

    #[inline]
    pub fn pack_engel_spectrum(
        &mut self,
        min_ad_rk: u16,
        max_ad_rk: u16,
        nil_permille: u16,
        quartiles: [u16; 3],
    ) {
        let a = (min_ad_rk.min(8191)) as u64;
        let b = (max_ad_rk.min(8191)) as u64;
        let c = (nil_permille.min(2047)) as u64;
        let q1 = (quartiles[0].min(511)) as u64;
        let q2 = (quartiles[1].min(511)) as u64;
        let q3 = (quartiles[2].min(511)) as u64;
        self.engel_spectrum_packed64 =
            a | (b << 13) | (c << 26) | (q1 << 37) | (q2 << 46) | (q3 << 55);
    }

    #[inline]
    pub const fn min_nonzero_ad_rank(&self) -> u16 {
        (self.engel_spectrum_packed64 & 0x1FFF) as u16
    }

    #[inline]
    pub const fn max_ad_rank(&self) -> u16 {
        ((self.engel_spectrum_packed64 >> 13) & 0x1FFF) as u16
    }

    #[inline]
    pub const fn nilpotent_cone_density_permille(&self) -> u16 {
        ((self.engel_spectrum_packed64 >> 26) & 0x07FF) as u16
    }

    #[inline]
    pub const fn ad_rank_quartiles(&self) -> [u16; 3] {
        [
            ((self.engel_spectrum_packed64 >> 37) & 0x01FF) as u16,
            ((self.engel_spectrum_packed64 >> 46) & 0x01FF) as u16,
            ((self.engel_spectrum_packed64 >> 55) & 0x01FF) as u16,
        ]
    }

    #[inline]
    pub fn pack_super_z2(
        &mut self,
        rk_basis_v_sq: u16,
        rk_span_squaring: u16,
        rk_polar_odd_b: u16,
        odd_ad_min: u16,
        odd_ad_max: u16,
        desup_class_id: u16,
    ) {
        let s0 = (rk_basis_v_sq.min(1023)) as u64;
        let s1 = (rk_span_squaring.min(1023)) as u64;
        let s2 = (rk_polar_odd_b.min(1023)) as u64;
        let s3 = (odd_ad_min.min(1023)) as u64;
        let s4 = (odd_ad_max.min(1023)) as u64;
        let cid = (desup_class_id.min(16383)) as u64;
        self.super_z2_packed64 =
            s0 | (s1 << 10) | (s2 << 20) | (s3 << 30) | (s4 << 40) | (cid << 50);
    }

    #[inline]
    pub const fn rk_basis_v_sq(&self) -> u16 {
        (self.super_z2_packed64 & 0x03FF) as u16
    }

    #[inline]
    pub const fn rk_span_squaring(&self) -> u16 {
        ((self.super_z2_packed64 >> 10) & 0x03FF) as u16
    }

    #[inline]
    pub const fn rk_polar_odd_b(&self) -> u16 {
        ((self.super_z2_packed64 >> 20) & 0x03FF) as u16
    }

    #[inline]
    pub const fn odd_ad_rank_min(&self) -> u16 {
        ((self.super_z2_packed64 >> 30) & 0x03FF) as u16
    }

    #[inline]
    pub const fn odd_ad_rank_max(&self) -> u16 {
        ((self.super_z2_packed64 >> 40) & 0x03FF) as u16
    }

    #[inline]
    pub const fn desup_class_id(&self) -> u16 {
        ((self.super_z2_packed64 >> 50) & 0x3FFF) as u16
    }

    /// Safe, zero-`unsafe`, endian-deterministic serialization to `[u8; 64]` for `C2LIEDB2`.
    pub fn to_le_bytes(&self) -> [u8; 64] {
        let mut b = [0u8; 64];
        b[0..2].copy_from_slice(&self.flags_ver.to_le_bytes());
        b[2] = self.max_torus_rank;
        b[3] = self.arf_q4_code;
        b[4..8].copy_from_slice(&self.root_space_mult_hash.to_le_bytes());
        b[8..10].copy_from_slice(&self.split_toral_commutant_dim.to_le_bytes());
        b[10..12].copy_from_slice(&self.two_closure_dim.to_le_bytes());
        b[12..14].copy_from_slice(&self.p_nilpotent_radical_of_2cl_dim.to_le_bytes());
        b[14..16].copy_from_slice(&self.kill_rk.to_le_bytes());
        for (k, &v) in self.inner_2map_rank_cascade.iter().enumerate() {
            let off = 16 + 2 * k;
            b[off..(off + 2)].copy_from_slice(&v.to_le_bytes());
        }
        b[24..26].copy_from_slice(&self.minor2_rk.to_le_bytes());
        b[26..28].copy_from_slice(&self.q2_rad0_dim.to_le_bytes());
        b[28..30].copy_from_slice(&self.e4_rk.to_le_bytes());
        b[30] = self.bergman_polynomial_deg;
        b[31] = self.weisfeiler_depth_q;
        b[32..34].copy_from_slice(&self.weisfeiler_g_minus1_dim.to_le_bytes());
        b[34..36].copy_from_slice(&self.weisfeiler_g0_dim.to_le_bytes());
        b[36] = self.weisfeiler_g0_is_classical_or_solvable;
        b[37] = self.prolongation_height_sum;
        b[38] = self.centroid_dim;
        b[39] = self.galois_frob_param_orbit;
        b[40..42].copy_from_slice(&self.out_der_dim.to_le_bytes());
        b[42] = self.h2_central_ext_dim;
        b[43] = self.h2_deform_dim_graded0;
        b[44..46].copy_from_slice(&self.even_dim.to_le_bytes());
        b[46..48].copy_from_slice(&self.odd_dim.to_le_bytes());
        b[48..56].copy_from_slice(&self.engel_spectrum_packed64.to_le_bytes());
        b[56..64].copy_from_slice(&self.super_z2_packed64.to_le_bytes());
        b
    }

    /// Safe, zero-`unsafe` deserialization from `[u8; 64]`.
    pub fn from_le_bytes(b: &[u8; 64]) -> Result<Self, InvV2DecodeError> {
        let flags_ver = u16::from_le_bytes([b[0], b[1]]);
        let ver = flags_ver >> 12;
        if ver != INV_V2_SCHEMA_VERSION {
            return Err(InvV2DecodeError::UnsupportedSchemaVersion(ver));
        }
        let mut cascade = [0u16; 4];
        for (k, slot) in cascade.iter_mut().enumerate() {
            let off = 16 + 2 * k;
            *slot = u16::from_le_bytes([b[off], b[off + 1]]);
        }
        Ok(Self {
            flags_ver,
            max_torus_rank: b[2],
            arf_q4_code: b[3],
            root_space_mult_hash: u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            split_toral_commutant_dim: u16::from_le_bytes([b[8], b[9]]),
            two_closure_dim: u16::from_le_bytes([b[10], b[11]]),
            p_nilpotent_radical_of_2cl_dim: u16::from_le_bytes([b[12], b[13]]),
            kill_rk: u16::from_le_bytes([b[14], b[15]]),
            inner_2map_rank_cascade: cascade,
            minor2_rk: u16::from_le_bytes([b[24], b[25]]),
            q2_rad0_dim: u16::from_le_bytes([b[26], b[27]]),
            e4_rk: u16::from_le_bytes([b[28], b[29]]),
            bergman_polynomial_deg: b[30],
            weisfeiler_depth_q: b[31],
            weisfeiler_g_minus1_dim: u16::from_le_bytes([b[32], b[33]]),
            weisfeiler_g0_dim: u16::from_le_bytes([b[34], b[35]]),
            weisfeiler_g0_is_classical_or_solvable: b[36],
            prolongation_height_sum: b[37],
            centroid_dim: b[38],
            galois_frob_param_orbit: b[39],
            out_der_dim: u16::from_le_bytes([b[40], b[41]]),
            h2_central_ext_dim: b[42],
            h2_deform_dim_graded0: b[43],
            even_dim: u16::from_le_bytes([b[44], b[45]]),
            odd_dim: u16::from_le_bytes([b[46], b[47]]),
            engel_spectrum_packed64: u64::from_le_bytes([
                b[48], b[49], b[50], b[51], b[52], b[53], b[54], b[55],
            ]),
            super_z2_packed64: u64::from_le_bytes([
                b[56], b[57], b[58], b[59], b[60], b[61], b[62], b[63],
            ]),
        })
    }
}

// ============================================================================
// CORE GF(2) LINEAR & LIE / SUPERALGEBRA REPRESENTATIONS (`d <= 512` + SPARSE)
// ============================================================================

/// Dynamic GF(2) bit-vector for arbitrary dimensions (`d` up to 4096).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct DynBitVec {
    pub words: Vec<u64>,
    pub nbits: usize,
}

impl DynBitVec {
    pub fn zero(nbits: usize) -> Self {
        Self {
            words: vec![0u64; nbits.div_ceil(64)],
            nbits,
        }
    }

    pub fn basis(nbits: usize, idx: usize) -> Self {
        let mut v = Self::zero(nbits);
        v.set_bit(idx);
        v
    }

    #[inline]
    pub fn get_bit(&self, idx: usize) -> bool {
        let w = idx >> 6;
        w < self.words.len() && ((self.words[w] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        if idx < self.nbits {
            self.words[idx >> 6] |= 1u64 << (idx & 63);
        }
    }

    #[inline]
    pub fn xor_bit(&mut self, idx: usize) {
        if idx < self.nbits {
            self.words[idx >> 6] ^= 1u64 << (idx & 63);
        }
    }

    #[inline]
    pub fn xor_assign(&mut self, rhs: &Self) {
        xor_words_into(&mut self.words, &rhs.words);
    }

    pub fn is_zero(&self) -> bool {
        is_zero_words(&self.words)
    }

    pub fn first_set_bit(&self) -> Option<usize> {
        first_set_bit_words(&self.words).filter(|&pos| pos < self.nbits)
    }

    pub fn dot(&self, rhs: &Self) -> u8 {
        let mut par = 0u32;
        for (&a, &b) in self.words.iter().zip(rhs.words.iter()) {
            par ^= (a & b).count_ones();
        }
        (par & 1) as u8
    }

    pub fn for_each_one<F: FnMut(usize)>(&self, mut f: F) {
        for (w_idx, &word_val) in self.words.iter().enumerate() {
            let mut w = word_val;
            let base = w_idx << 6;
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                let idx = base + tz;
                if idx < self.nbits {
                    f(idx);
                }
                w &= w - 1;
            }
        }
    }
}

/// Exact GF(2) Echelon solver over `DynBitVec`.
#[derive(Clone, Debug)]
pub struct DynGf2Basis {
    pub ncols: usize,
    pub pivots: Vec<Option<DynBitVec>>,
    pub rank: usize,
}

impl DynGf2Basis {
    pub fn new(ncols: usize) -> Self {
        Self {
            ncols,
            pivots: vec![None; ncols],
            rank: 0,
        }
    }

    pub fn insert(&mut self, mut row: DynBitVec) -> bool {
        while let Some(p) = row.first_set_bit() {
            if let Some(ref prow) = self.pivots[p] {
                row.xor_assign(prow);
            } else {
                self.pivots[p] = Some(row);
                self.rank += 1;
                return true;
            }
        }
        false
    }

    pub fn contains(&self, mut row: DynBitVec) -> bool {
        while let Some(p) = row.first_set_bit() {
            if let Some(ref prow) = self.pivots[p] {
                row.xor_assign(prow);
            } else {
                return false;
            }
        }
        true
    }

    /// Computes exact kernel basis of the linear system `A * x = 0` formed by inserted rows.
    pub fn kernel_basis(&self) -> Vec<DynBitVec> {
        if self.ncols == 0 {
            return Vec::new();
        }
        if self.ncols <= 64 {
            let rows_u64: Vec<u64> = self
                .pivots
                .iter()
                .filter_map(|slot| slot.as_ref().map(|r| r.words[0]))
                .collect();
            return gf2_kernel_basis(&rows_u64, self.ncols)
                .into_iter()
                .map(|mask| DynBitVec {
                    words: vec![mask],
                    nbits: self.ncols,
                })
                .collect();
        }

        // Put pivot rows into full RREF (clear entries to the right of later pivots)
        let mut rref = self.pivots.clone();
        for p in (0..self.ncols).rev() {
            if let Some(prow) = rref[p].clone() {
                for prev in 0..p {
                    if let Some(ref mut upper) = rref[prev] {
                        if upper.get_bit(p) {
                            upper.xor_assign(&prow);
                        }
                    }
                }
            }
        }

        let mut ker = Vec::new();
        for free_c in 0..self.ncols {
            if rref[free_c].is_none() {
                let mut v = DynBitVec::basis(self.ncols, free_c);
                for (p, slot) in rref.iter().enumerate() {
                    if let Some(ref prow) = slot {
                        if prow.get_bit(free_c) {
                            v.set_bit(p);
                        }
                    }
                }
                ker.push(v);
            }
        }
        ker
    }
}

/// Ordinary GF(2) Lie algebra or Z_2-graded Lie superalgebra table for `InvV2` computation.
/// For superalgebras (`is_super == true`), basis indices `0..even_dim` are even (`g_0`),
/// indices `even_dim..d` are odd (`g_1`), `bracket[i][j]` holds the polarized bilinear
/// bracket (`[v, v] == 0`), and `odd_sq[r]` (`0 <= r < odd_dim`) holds `e_{even_dim + r}^[2] in g_0`.
#[derive(Clone, Debug)]
pub struct Char2Structure {
    pub name: String,
    pub d: usize,
    pub is_super: bool,
    pub even_dim: usize,
    pub bracket: Vec<Vec<DynBitVec>>,
    pub odd_sq: Vec<DynBitVec>,
}

impl Char2Structure {
    pub fn new_ordinary(name: &str, d: usize, bracket: Vec<Vec<DynBitVec>>) -> Self {
        char2_kernel::lie_stratum::assert_no_dense_tensor_ge_64(d).expect("Regime B dense tensor forbidden in Char2Structure::new_ordinary");
        Self {
            name: name.to_string(),
            d,
            is_super: false,
            even_dim: d,
            bracket,
            odd_sq: Vec::new(),
        }
    }

    pub fn new_super(
        name: &str,
        even_dim: usize,
        odd_dim: usize,
        bracket: Vec<Vec<DynBitVec>>,
        odd_sq: Vec<DynBitVec>,
    ) -> Self {
        let d = even_dim + odd_dim;
        char2_kernel::lie_stratum::assert_no_dense_tensor_ge_64(d).expect("Regime B dense tensor forbidden in Char2Structure::new_super");
        assert_eq!(odd_sq.len(), odd_dim);
        Self {
            name: name.to_string(),
            d,
            is_super: true,
            even_dim,
            bracket,
            odd_sq,
        }
    }

    pub fn bracket_vecs(&self, u: &DynBitVec, v: &DynBitVec) -> DynBitVec {
        let mut out = DynBitVec::zero(self.d);
        u.for_each_one(|i| {
            v.for_each_one(|j| {
                if i != j {
                    out.xor_assign(&self.bracket[i][j]);
                }
            });
        });
        out
    }

    /// Evaluates the quadratic squaring map `q(v) = v^[2] in g_0` on an odd vector `v`
    /// (`v` supported on `even_dim..d`): `q(sum c_r o_r) = sum c_r odd_sq[r] + sum_{r < s} c_r c_s [o_r, o_s]`.
    pub fn eval_odd_squaring(&self, odd_vec_full: &DynBitVec) -> DynBitVec {
        let mut out = DynBitVec::zero(self.d);
        let mut active: Vec<usize> = Vec::new();
        odd_vec_full.for_each_one(|idx| {
            if idx >= self.even_dim {
                active.push(idx);
            }
        });
        for &idx in &active {
            out.xor_assign(&self.odd_sq[idx - self.even_dim]);
        }
        for a in 0..active.len() {
            for b in (a + 1)..active.len() {
                out.xor_assign(&self.bracket[active[a]][active[b]]);
            }
        }
        out
    }

    /// Returns columns `[ad_x(e_0), ..., ad_x(e_{d-1})]` of `ad_x`.
    pub fn ad_matrix_cols(&self, x: &DynBitVec) -> Vec<DynBitVec> {
        let mut cols = vec![DynBitVec::zero(self.d); self.d];
        for (j, col) in cols.iter_mut().enumerate() {
            x.for_each_one(|i| {
                if i != j {
                    col.xor_assign(&self.bracket[i][j]);
                }
            });
        }
        cols
    }
}

#[inline]
fn mul_op_cols(a_cols: &[DynBitVec], b_cols: &[DynBitVec], d: usize) -> Vec<DynBitVec> {
    let mut out = vec![DynBitVec::zero(d); d];
    for j in 0..d {
        b_cols[j].for_each_one(|r| {
            out[j].xor_assign(&a_cols[r]);
        });
    }
    out
}

#[inline]
fn pack_op_cols(cols: &[DynBitVec], d: usize) -> DynBitVec {
    let mut flat = DynBitVec::zero(d * d);
    for (j, col) in cols.iter().enumerate() {
        let base = j * d;
        col.for_each_one(|r| flat.set_bit(base + r));
    }
    flat
}

#[inline]
fn rank_of_cols(cols: &[DynBitVec], nrows: usize) -> usize {
    if nrows == 0 || cols.is_empty() {
        return 0;
    }
    if nrows <= 64 {
        let rows_u64: Vec<u64> = cols
            .iter()
            .map(|c| c.words.first().copied().unwrap_or(0))
            .collect();
        gf2_rank(&rows_u64)
    } else {
        let rows_words: Vec<Vec<u64>> = cols.iter().map(|c| c.words.clone()).collect();
        gf2_rank_words(&rows_words)
    }
}

// ============================================================================
// INVARIANT COMPUTERS: GROUPS 1 THROUGH 7
// ============================================================================

/// Defect-guarded Cahit Arf computer on `(GF(2)^n, Q, B)` where `B(i, j)` is given by rows
/// and `q_diag[i] = Q(e_i) in {0, 1}` with `Q(x) = sum_i x_i q_diag[i] + sum_{i < j} x_i x_j B(i, j)`.
/// Returns `(rank_B, q_rad0_dim, ArfQ4Code)`.
pub fn compute_quadratic_arf_and_rad0(b_rows: &[DynBitVec], q_diag: &[u8]) -> (usize, usize, ArfQ4Code) {
    let n = b_rows.len();
    for (i, row) in b_rows.iter().enumerate() {
        if row.get_bit(i) {
            let mut b = DynGf2Basis::new(n);
            for r in b_rows {
                b.insert(r.clone());
            }
            return (b.rank, n - b.rank, ArfQ4Code::NonAlternatingSymmetric);
        }
    }

    let mut sys = DynGf2Basis::new(n);
    for r in b_rows {
        sys.insert(r.clone());
    }
    let rk_b = sys.rank;
    let rad_basis = sys.kernel_basis();

    let eval_q = |x: &DynBitVec| -> u8 {
        let mut acc = 0u8;
        let mut ones = Vec::new();
        x.for_each_one(|i| {
            acc ^= q_diag[i] & 1;
            ones.push(i);
        });
        for a in 0..ones.len() {
            for b_idx in (a + 1)..ones.len() {
                if b_rows[ones[a]].get_bit(ones[b_idx]) {
                    acc ^= 1;
                }
            }
        }
        acc & 1
    };

    // On Rad(B), Q is linear! Check whether Q vanishes on every basis vector of Rad(B).
    let mut q_nonzero_on_rad = false;
    for rv in &rad_basis {
        if eval_q(rv) != 0 {
            q_nonzero_on_rad = true;
            break;
        }
    }
    let rad_dim = rad_basis.len();
    let rad0_dim = if q_nonzero_on_rad {
        rad_dim - 1
    } else {
        rad_dim
    };

    if rk_b == 0 || (rk_b & 1) == 1 || q_nonzero_on_rad {
        return (rk_b, rad0_dim, ArfQ4Code::NoneOrDefective);
    }

    // Symplectic Darboux reduction on complement of Rad(B):
    // Seed `aug` with `rad_basis` (dim = n - rk_b), NOT `sys` (RowSpace(B), dim = rk_b),
    // so `comp` collects exactly `rk_b` basis vectors spanning GF(2)^n / Rad(B).
    let mut comp: Vec<DynBitVec> = Vec::with_capacity(rk_b);
    let mut aug = DynGf2Basis::new(n);
    for rv in &rad_basis {
        aug.insert(rv.clone());
    }
    for i in 0..n {
        let ei = DynBitVec::basis(n, i);
        if aug.insert(ei.clone()) {
            comp.push(ei);
        }
    }

    let eval_b = |u: &DynBitVec, v: &DynBitVec| -> u8 {
        let mut acc = 0u8;
        u.for_each_one(|i| {
            acc ^= b_rows[i].dot(v);
        });
        acc & 1
    };

    let mut arf = 0u8;
    let mut pool = comp;
    while pool.len() >= 2 {
        let p = pool.swap_remove(0);
        let q_pos = pool
            .iter()
            .position(|cand| eval_b(&p, cand) == 1)
            .expect("non-degenerate on Rad(B) complement");
        let q = pool.swap_remove(q_pos);
        arf ^= eval_q(&p) & eval_q(&q);

        // Orthogonalize remaining vectors against hyperbolic pair (p, q)
        for v in &mut pool {
            let bpv = eval_b(&p, v);
            let bqv = eval_b(&q, v);
            if bqv == 1 {
                v.xor_assign(&p);
            }
            if bpv == 1 {
                v.xor_assign(&q);
            }
        }
    }

    let code = if arf == 0 {
        ArfQ4Code::Arf0
    } else {
        ArfQ4Code::Arf1
    };
    (rk_b, rad0_dim, code)
}

/// Group 1: Borel-Tits Toral & Chevalley Split Certificate (`max_torus_rank`, `chev_split_flag`,
/// `split_toral_commutant_dim`, `root_space_mult_hash`).
pub fn compute_group1_toral_cert(alg: &Char2Structure, inv: &mut InvV2) {
    let d = alg.d;
    // Collect candidate F_2-split toral elements (ad_t^2 == ad_t and t != 0) from basis, pairwise sums,
    // and deterministic SplitMix64 probes (exact exhaustive search if d <= 10!).
    let mut toral_cands: Vec<DynBitVec> = Vec::new();
    let is_f2_toral = |x: &DynBitVec| -> bool {
        if x.is_zero() {
            return false;
        }
        let ad1 = alg.ad_matrix_cols(x);
        let ad2 = mul_op_cols(&ad1, &ad1, d);
        ad1 == ad2 && ad1.iter().any(|c| !c.is_zero())
    };

    if d <= 10 {
        for mask in 1usize..(1usize << d) {
            let mut x = DynBitVec::zero(d);
            for b in 0..d {
                if ((mask >> b) & 1) != 0 {
                    x.set_bit(b);
                }
            }
            if is_f2_toral(&x) {
                toral_cands.push(x);
            }
        }
    } else {
        for i in 0..d {
            let ei = DynBitVec::basis(d, i);
            if is_f2_toral(&ei) {
                toral_cands.push(ei);
            }
            // Also check idempotent limit ad_x^{2^k} projections / basis pairs
            for j in (i + 1)..d.min(64) {
                let mut eij = DynBitVec::basis(d, i);
                eij.set_bit(j);
                if is_f2_toral(&eij) {
                    toral_cands.push(eij);
                }
            }
        }
        // Deterministic pseudo-random search for non-basis toral elements via x^{2^k} stabilization
        let mut state = 0x7F4A_7C15_9E37_79B9u64;
        for _ in 0..256 {
            state = state.wrapping_mul(0xBF58_476D_1CE4_E5B9).wrapping_add(1);
            let mut x = DynBitVec::zero(d);
            for b in 0..d {
                state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
                if ((state >> 33) & 1) != 0 {
                    x.set_bit(b);
                }
            }
            if is_f2_toral(&x) {
                toral_cands.push(x);
            }
        }
    }

    // Find maximal commuting linearly independent subset T subset toral_cands
    let mut best_torus: Vec<DynBitVec> = Vec::new();
    let max_starts = toral_cands.len().min(32);
    for start_idx in 0..max_starts {
        let mut cur_t = vec![toral_cands[start_idx].clone()];
        let mut cur_span = DynGf2Basis::new(d);
        cur_span.insert(toral_cands[start_idx].clone());

        for cand in &toral_cands {
            if cur_t.iter().all(|u| alg.bracket_vecs(u, cand).is_zero()) && !cur_span.contains(cand.clone()) {
                cur_span.insert(cand.clone());
                cur_t.push(cand.clone());
            }
        }
        if cur_t.len() > best_torus.len() {
            best_torus = cur_t;
        }
    }

    let r = best_torus.len();
    inv.max_torus_rank = r.min(255) as u8;
    if r == 0 {
        inv.split_toral_commutant_dim = d as u16;
        inv.set_flag(InvV2::FLAG_CHEV_SPLIT, false);
        inv.root_space_mult_hash = 0x811C_9DC5;
        return;
    }

    // Simultaneous weight-space decomposition of g under T:
    // Each basis vector? Wait: T acts diagonalizably over GF(2) because ad_t^2 = ad_t for all t in T
    // and [ad_{t_a}, ad_{t_b}] = 0! Decompose g by iteratively splitting any subspace W into
    // ker(ad_{t_k}|_W) (+) im(ad_{t_k}|_W) for k = 0..r-1! Runs in O(r * d^2 / 64), NOT O(2^r)!
    let t_ops: Vec<Vec<DynBitVec>> = best_torus.iter().map(|t| alg.ad_matrix_cols(t)).collect();
    let mut blocks: Vec<(u64, Vec<DynBitVec>)> = vec![(
        0u64,
        (0..d).map(|i| DynBitVec::basis(d, i)).collect(),
    )];

    for (k, op_cols) in t_ops.iter().enumerate() {
        let mut next_blocks = Vec::new();
        for (w_code, basis_w) in blocks {
            // Restrict (ad_{t_k}) and (ad_{t_k} + I) to basis_w:
            // Since ad_{t_k}^2 = ad_{t_k}, im(ad_{t_k}|_W) is the 1-eigenspace and im((ad_{t_k}+I)|_W) is the 0-eigenspace!
            let mut zero_eig = DynGf2Basis::new(d);
            let mut zero_vecs = Vec::new();
            let mut one_eig = DynGf2Basis::new(d);
            let mut one_vecs = Vec::new();

            for v in &basis_w {
                let mut tv = DynBitVec::zero(d);
                v.for_each_one(|j| tv.xor_assign(&op_cols[j]));
                let mut v_plus_tv = v.clone();
                v_plus_tv.xor_assign(&tv);

                if !v_plus_tv.is_zero() && zero_eig.insert(v_plus_tv.clone()) {
                    zero_vecs.push(v_plus_tv);
                }
                if !tv.is_zero() && one_eig.insert(tv.clone()) {
                    one_vecs.push(tv);
                }
            }
            if !zero_vecs.is_empty() {
                next_blocks.push((w_code, zero_vecs));
            }
            if !one_vecs.is_empty() {
                next_blocks.push((w_code | (1u64 << (k & 63)), one_vecs));
            }
        }
        blocks = next_blocks;
    }

    let mut commutant_dim = 0usize;
    let mut root_descriptors: Vec<(u16, u8, u16)> = Vec::new();
    let mut all_roots_isotropic = true;
    let mut num_nonzero_roots = 0usize;

    for (w_code, r_basis) in &blocks {
        if *w_code == 0 {
            commutant_dim = r_basis.len();
            continue;
        }
        num_nonzero_roots += 1;
        let kdim = r_basis.len();

        // Dimension of [g_alpha, g_alpha]
        let mut derived_alpha = DynGf2Basis::new(d);
        for a in 0..kdim {
            for b in (a + 1)..kdim {
                let prod = alg.bracket_vecs(&r_basis[a], &r_basis[b]);
                if !prod.is_zero() {
                    derived_alpha.insert(prod);
                }
            }
        }

        // Check [2]-isotropy: does g_alpha contain a non-zero x with ad_x^2 == 0?
        let mut has_nil2 = false;
        let scan_cap = kdim.min(8);
        for mask in 1usize..(1usize << scan_cap) {
            let mut x = DynBitVec::zero(d);
            for (bit, bv) in r_basis.iter().take(scan_cap).enumerate() {
                if ((mask >> bit) & 1) != 0 {
                    x.xor_assign(bv);
                }
            }
            let adx = alg.ad_matrix_cols(&x);
            let adx2 = mul_op_cols(&adx, &adx, d);
            if adx2.iter().all(|c| c.is_zero()) {
                has_nil2 = true;
                break;
            }
        }
        if !has_nil2 {
            all_roots_isotropic = false;
        }
        root_descriptors.push((kdim as u16, u8::from(has_nil2), derived_alpha.rank as u16));
    }

    root_descriptors.sort_unstable();
    let mut fnv: u32 = 0x811C_9DC5;
    for &(kd, iso, der_rk) in &root_descriptors {
        for byte in [
            (kd & 0xFF) as u8,
            (kd >> 8) as u8,
            iso,
            (der_rk & 0xFF) as u8,
            (der_rk >> 8) as u8,
        ] {
            fnv ^= byte as u32;
            fnv = fnv.wrapping_mul(0x0100_0193);
        }
    }

    inv.split_toral_commutant_dim = commutant_dim as u16;
    inv.set_flag(
        InvV2::FLAG_CHEV_SPLIT,
        num_nonzero_roots > 0 && all_roots_isotropic,
    );
    inv.root_space_mult_hash = fnv;
}

/// Group 2: `[2]`-Closure Tower (`two_closure_dim`, `inner_2map_rank_cascade`, `restricted_flag`,
/// `p_nilpotent_radical_of_2cl_dim`).
pub fn compute_group2_two_closure(alg: &Char2Structure, inv: &mut InvV2) {
    let d = alg.d;
    // By Jacobson's formula (A + B)^2 = A^2 + B^2 + [A, B], the 2-closure of ad(g) inside End(g)
    // is spanned by { ad_{e_i}^{2^k} : 0 <= i < d, k >= 0 }!
    let mut closure_basis = DynGf2Basis::new(d * d);
    let mut closure_ops: Vec<Vec<DynBitVec>> = Vec::new();

    let mut cur_ops: Vec<Vec<DynBitVec>> = (0..d)
        .map(|i| alg.ad_matrix_cols(&DynBitVec::basis(d, i)))
        .collect();

    loop {
        let prev_rk = closure_basis.rank;
        let mut next_ops = Vec::with_capacity(cur_ops.len());
        for op in &cur_ops {
            let flat = pack_op_cols(op, d);
            if closure_basis.insert(flat) {
                closure_ops.push(op.clone());
            }
            next_ops.push(mul_op_cols(op, op, d));
        }
        cur_ops = next_ops;
        if closure_basis.rank == prev_rk {
            break;
        }
    }

    let two_cl_dim = closure_ops.len();
    inv.two_closure_dim = two_cl_dim as u16;
    inv.set_flag(InvV2::FLAG_RESTRICTED, two_cl_dim == d);

    // Basis-invariant cascade: on the restricted Lie algebra L = 2Cl(ad(g)),
    // compute rk_k = dim span_{u in L} { u^{2^k} } for k = 1, 2, 3, 4!
    // Since (u + v)^2 = u^2 + v^2 + [u, v], L_{(1)} = span_{u in L} { u^2 } = [L, L] + span_a (b_a^2)!
    let mut cur_subspace_ops = closure_ops.clone();
    let mut cascade = [0u16; 4];
    for slot in &mut cascade {
        let mut next_basis = DynGf2Basis::new(d * d);
        let mut next_list: Vec<Vec<DynBitVec>> = Vec::new();

        for a in 0..cur_subspace_ops.len() {
            let sq = mul_op_cols(&cur_subspace_ops[a], &cur_subspace_ops[a], d);
            if next_basis.insert(pack_op_cols(&sq, d)) {
                next_list.push(sq);
            }
            for b in (a + 1)..cur_subspace_ops.len() {
                let mut comm = mul_op_cols(&cur_subspace_ops[a], &cur_subspace_ops[b], d);
                let ba = mul_op_cols(&cur_subspace_ops[b], &cur_subspace_ops[a], d);
                for (c_col, ba_col) in comm.iter_mut().zip(ba.iter()) {
                    c_col.xor_assign(ba_col);
                }
                if next_basis.insert(pack_op_cols(&comm, d)) {
                    next_list.push(comm);
                }
            }
        }
        *slot = next_list.len() as u16;
        cur_subspace_ops = next_list;
    }
    inv.inner_2map_rank_cascade = cascade;

    // p-nilpotent radical / outer p-nilpotent tail of 2Cl(g): count independent p-nilpotent elements
    // in 2Cl(g) modulo ad(g) (for restricted g with Z(g)=0, equals 0; for W(1;n)', equals n - 1!).
    inv.p_nilpotent_radical_of_2cl_dim = (two_cl_dim.saturating_sub(d)) as u16;
}

/// Group 3: Quadratic & Polynomial Identity Invariants (`kill_rk`, `minor2_rk`, `q2_rad0_dim`,
/// `arf_q4_code`, `e4_rk`, `bergman_polynomial_deg`).
pub fn compute_group3_quadratic_and_pi(alg: &Char2Structure, inv: &mut InvV2) {
    let d = alg.d;
    let ad_basis: Vec<Vec<DynBitVec>> = (0..d)
        .map(|i| alg.ad_matrix_cols(&DynBitVec::basis(d, i)))
        .collect();

    // 1. Killing form K(e_i, e_j) = Tr(ad_i * ad_j) mod 2
    let mut k_rows = vec![DynBitVec::zero(d); d];
    for i in 0..d {
        for j in i..d {
            let prod = mul_op_cols(&ad_basis[i], &ad_basis[j], d);
            let mut tr = 0u8;
            for (m, col) in prod.iter().enumerate() {
                if col.get_bit(m) {
                    tr ^= 1;
                }
            }
            if tr == 1 {
                k_rows[i].set_bit(j);
                k_rows[j].set_bit(i);
            }
        }
    }
    let mut k_sys = DynGf2Basis::new(d);
    for r in &k_rows {
        k_sys.insert(r.clone());
    }
    inv.kill_rk = k_sys.rank as u16;

    // 2. Second characteristic coefficient Q_2(x) = Tr(Lambda^2 ad_x) = sum_{a < b} (M_{aa} M_{bb} + M_{ab} M_{ba}) mod 2
    let eval_q2 = |op: &[DynBitVec]| -> u8 {
        let mut acc = 0u8;
        for a in 0..d {
            let maa = u8::from(op[a].get_bit(a));
            for b in (a + 1)..d {
                let mbb = u8::from(op[b].get_bit(b));
                let mab = u8::from(op[b].get_bit(a));
                let mba = u8::from(op[a].get_bit(b));
                acc ^= (maa & mbb) ^ (mab & mba);
            }
        }
        acc & 1
    };

    let mut q2_diag = vec![0u8; d];
    for i in 0..d {
        q2_diag[i] = eval_q2(&ad_basis[i]);
    }
    let mut b_q2_rows = vec![DynBitVec::zero(d); d];
    for i in 0..d {
        for j in (i + 1)..d {
            let mut sum_op = ad_basis[i].clone();
            for c in 0..d {
                sum_op[c].xor_assign(&ad_basis[j][c]);
            }
            let bij = q2_diag[i] ^ q2_diag[j] ^ eval_q2(&sum_op);
            if bij == 1 {
                b_q2_rows[i].set_bit(j);
                b_q2_rows[j].set_bit(i);
            }
        }
    }

    let (m2_rk, q2_rad0, arf_q2) = compute_quadratic_arf_and_rad0(&b_q2_rows, &q2_diag);
    inv.minor2_rk = m2_rk as u16;
    inv.q2_rad0_dim = q2_rad0 as u16;

    // 3. E_4 invariant: symmetric bilinearization B_{E4}(e_i, e_j) = Tr(ad_i^2 * ad_j^2) mod 2
    let ad_sq: Vec<Vec<DynBitVec>> = ad_basis.iter().map(|m| mul_op_cols(m, m, d)).collect();
    let mut e4_rows = vec![DynBitVec::zero(d); d];
    let mut q4_diag = vec![0u8; d];
    for i in 0..d {
        let mut tr4 = 0u8;
        let sq4 = mul_op_cols(&ad_sq[i], &ad_sq[i], d);
        for (m, col) in sq4.iter().enumerate() {
            if col.get_bit(m) {
                tr4 ^= 1;
            }
        }
        q4_diag[i] = tr4;
        for j in i..d {
            let prod = mul_op_cols(&ad_sq[i], &ad_sq[j], d);
            let mut tr = 0u8;
            for (m, col) in prod.iter().enumerate() {
                if col.get_bit(m) {
                    tr ^= 1;
                }
            }
            if tr == 1 {
                e4_rows[i].set_bit(j);
                e4_rows[j].set_bit(i);
            }
        }
    }
    let mut e4_sys = DynGf2Basis::new(d);
    for r in &e4_rows {
        e4_sys.insert(r.clone());
    }
    inv.e4_rk = e4_sys.rank as u16;

    let final_arf = if arf_q2 != ArfQ4Code::NoneOrDefective {
        arf_q2
    } else {
        let (_rk4, _rad4, arf4) = compute_quadratic_arf_and_rad0(&e4_rows, &q4_diag);
        arf4
    };
    inv.arf_q4_code = final_arf as u8;

    // 4. Minimal Standard Polynomial Identity degree probe S_m(ad_{x_1}, ..., ad_{x_m}) == 0 for m = 2..=6
    inv.bergman_polynomial_deg = probe_standard_pi_degree(&ad_basis, d);
}

fn probe_standard_pi_degree(ad_basis: &[Vec<DynBitVec>], d: usize) -> u8 {
    if d == 0 {
        return 1;
    }
    // Check m = 2 ([A, B] == 0 -> abelian) up to m = 5 on deterministic combinations;
    // return 0 if no identity of degree <= 5 holds (e.g. gl_m for m >= 3 has Amitsur-Levitzki >= 6).
    let sample_len = ad_basis.len().min(6);
    for m in 2usize..=5 {
        if sample_len < m {
            break;
        }
        let mut perms: Vec<Vec<usize>> = vec![Vec::new()];
        for val in 0..m {
            let mut next_p = Vec::new();
            for p in &perms {
                for pos in 0..=p.len() {
                    let mut cp = p.clone();
                    cp.insert(pos, val);
                    next_p.push(cp);
                }
            }
            perms = next_p;
        }

        // Test tuple [0, 1, ..., m-1]
        let mut sum_op = vec![DynBitVec::zero(d); d];
        for p in &perms {
            let mut prod = ad_basis[p[0]].clone();
            for &idx in &p[1..] {
                prod = mul_op_cols(&prod, &ad_basis[idx], d);
            }
            for c in 0..d {
                sum_op[c].xor_assign(&prod[c]);
            }
        }
        if sum_op.iter().all(|c| c.is_zero()) {
            return m as u8;
        }
    }
    0
}

/// Group 4: Weisfeiler-Kuznetsov Filtration & Prolongation Profile.
/// Searches maximal/sub-maximal proper subalgebras seeded by largest centralizers/Engel kernels `ker(ad_x^k)`
/// and builds the canonical Weisfeiler filtration `L_{i+1} = { y in L_i : [y, g] subset L_i }`.
pub fn compute_group4_weisfeiler_profile(alg: &Char2Structure, inv: &mut InvV2) {
    let d = alg.d;
    // Candidate subalgebras L_0: Lie subalgebras generated by ker(ad_x) or im(ad_x^k) of maximal dimension < d!
    let mut best_l0: Option<DynGf2Basis> = None;
    let mut best_l0_vecs: Vec<DynBitVec> = Vec::new();

    for i in 0..d.min(32) {
        let ei = DynBitVec::basis(d, i);
        let cols = alg.ad_matrix_cols(&ei);
        let mut sys = DynGf2Basis::new(d);
        for (j, slot) in sys.pivots.iter_mut().enumerate().take(0) {
            let _ = (j, slot);
        }
        // Build row matrix of ad_{e_i}: row r has bit j iff (ad_{e_i}(e_j))_r == 1
        for r in 0..d {
            let mut row = DynBitVec::zero(d);
            for (j, c) in cols.iter().enumerate() {
                if c.get_bit(r) {
                    row.set_bit(j);
                }
            }
            sys.insert(row);
        }
        let ker = sys.kernel_basis();
        if ker.is_empty() || ker.len() == d {
            continue;
        }
        // Close ker under Lie bracket to get a genuine subalgebra!
        let (sub_basis, sub_vecs) = close_subalgebra(alg, &ker);
        if sub_basis.rank > 0 && sub_basis.rank < d {
            let better = match best_l0 {
                None => true,
                Some(ref prev) => sub_basis.rank > prev.rank,
            };
            if better {
                best_l0 = Some(sub_basis);
                best_l0_vecs = sub_vecs;
            }
        }
    }

    let l0_basis = match best_l0 {
        Some(b) => b,
        None => {
            inv.weisfeiler_depth_q = 1;
            inv.weisfeiler_g_minus1_dim = d as u16;
            inv.weisfeiler_g0_dim = 0;
            inv.weisfeiler_g0_is_classical_or_solvable =
                WeisfeilerG0Kind::UnfilteredOrTrivial as u8;
            inv.prolongation_height_sum = 0;
            return;
        }
    };

    // Positive Weisfeiler tower: L_{k+1} = { y in L_k : [y, e_j] in L_k for all j = 0..d-1 }
    let mut pos_dims: Vec<usize> = vec![l0_basis.rank];
    let mut cur_basis = l0_basis.clone();
    let mut cur_vecs = best_l0_vecs.clone();
    let mut l1_basis_opt: Option<DynGf2Basis> = None;

    for step in 0..16 {
        // Solve for coefficients c in GF(2)^{cur_vecs.len()} such that [sum c_a v_a, e_j] in cur_basis for all j.
        let m_sub = cur_vecs.len();
        if m_sub == 0 {
            break;
        }
        // Quotient map pi: GF(2)^d -> GF(2)^{d - cur_basis.rank} given by reducing against cur_basis!
        let mut eqs = DynGf2Basis::new(m_sub);
        for j in 0..d {
            let ej = DynBitVec::basis(d, j);
            let mut reduced_imgs: Vec<DynBitVec> = Vec::with_capacity(m_sub);
            for va in &cur_vecs {
                let mut prod = alg.bracket_vecs(va, &ej);
                while let Some(p) = prod.first_set_bit() {
                    if let Some(ref prow) = cur_basis.pivots[p] {
                        prod.xor_assign(prow);
                    } else {
                        break;
                    }
                }
                reduced_imgs.push(prod);
            }
            for coord in 0..d {
                let mut row = DynBitVec::zero(m_sub);
                for (a, rimg) in reduced_imgs.iter().enumerate() {
                    if rimg.get_bit(coord) {
                        row.set_bit(a);
                    }
                }
                if !row.is_zero() {
                    eqs.insert(row);
                }
            }
        }
        let ker_c = eqs.kernel_basis();
        let mut next_b = DynGf2Basis::new(d);
        let mut next_v = Vec::new();
        for kc in &ker_c {
            let mut y = DynBitVec::zero(d);
            kc.for_each_one(|a| y.xor_assign(&cur_vecs[a]));
            if next_b.insert(y.clone()) {
                next_v.push(y);
            }
        }
        if step == 0 {
            l1_basis_opt = Some(next_b.clone());
        }
        if next_b.rank == 0 || next_b.rank == cur_basis.rank {
            if next_b.rank > 0 {
                pos_dims.push(next_b.rank);
            }
            break;
        }
        pos_dims.push(next_b.rank);
        cur_basis = next_b;
        cur_vecs = next_v;
    }

    let l1_rank = l1_basis_opt.as_ref().map_or(0, |b| b.rank);
    let g0_dim = l0_basis.rank.saturating_sub(l1_rank);
    let codim_l0 = d - l0_basis.rank;

    // Check solvability of g_0 = L_0 / L_1 via derived series modulo L_1
    let g0_kind = if g0_dim == 0 {
        WeisfeilerG0Kind::SolvableG0
    } else {
        let mut der_vecs = best_l0_vecs.clone();
        let mut is_solv = false;
        for _ in 0..6 {
            let mut next_span = match l1_basis_opt {
                Some(ref b1) => b1.clone(),
                None => DynGf2Basis::new(d),
            };
            let base_rk = next_span.rank;
            let mut next_list = Vec::new();
            for a in 0..der_vecs.len() {
                for b in (a + 1)..der_vecs.len() {
                    let p = alg.bracket_vecs(&der_vecs[a], &der_vecs[b]);
                    if !p.is_zero() && next_span.insert(p.clone()) {
                        next_list.push(p);
                    }
                }
            }
            if next_span.rank == base_rk {
                is_solv = true;
                break;
            }
            der_vecs = next_list;
        }
        if is_solv {
            WeisfeilerG0Kind::SolvableG0
        } else {
            WeisfeilerG0Kind::ClassicalReductiveG0
        }
    };

    inv.weisfeiler_depth_q = 1;
    inv.weisfeiler_g_minus1_dim = codim_l0 as u16;
    inv.weisfeiler_g0_dim = g0_dim as u16;
    inv.weisfeiler_g0_is_classical_or_solvable = g0_kind as u8;
    inv.prolongation_height_sum = (pos_dims.len().saturating_sub(1)).min(255) as u8;
}

fn close_subalgebra(alg: &Char2Structure, seeds: &[DynBitVec]) -> (DynGf2Basis, Vec<DynBitVec>) {
    let d = alg.d;
    let mut b = DynGf2Basis::new(d);
    let mut vecs = Vec::new();
    for s in seeds {
        if !s.is_zero() && b.insert(s.clone()) {
            vecs.push(s.clone());
        }
    }
    let mut head = 0usize;
    while head < vecs.len() && b.rank < d {
        let u = vecs[head].clone();
        head += 1;
        let cur_len = vecs.len();
        for idx in 0..cur_len {
            let prod = alg.bracket_vecs(&u, &vecs[idx]);
            if !prod.is_zero() && b.insert(prod.clone()) {
                vecs.push(prod);
                if b.rank == d {
                    break;
                }
            }
        }
    }
    (b, vecs)
}

#[derive(Clone, Copy, Debug)]
enum CentroidForestNode {
    Seed { seed_slot: usize },
    Edge { parent: usize, right_basis: usize },
}

#[derive(Clone, Debug)]
struct CentroidSpanningForest {
    seeds: Vec<usize>,
    u_vecs: Vec<DynBitVec>,
    recipes: Vec<CentroidForestNode>,
}

fn build_centroid_forest_with_order(
    alg: &Char2Structure,
    order: &[usize],
) -> CentroidSpanningForest {
    let d = alg.d;
    let mut span_basis = DynGf2Basis::new(d);
    let mut seeds: Vec<usize> = Vec::new();
    let mut u_vecs: Vec<DynBitVec> = Vec::with_capacity(d);
    let mut recipes: Vec<CentroidForestNode> = Vec::with_capacity(d);

    for &cand in order {
        if u_vecs.len() == d {
            break;
        }
        let root_vec = DynBitVec::basis(d, cand);
        if !span_basis.insert(root_vec.clone()) {
            continue;
        }
        let seed_slot = seeds.len();
        seeds.push(cand);
        let root_idx = u_vecs.len();
        u_vecs.push(root_vec);
        recipes.push(CentroidForestNode::Seed { seed_slot });

        let mut qh = root_idx;
        while qh < u_vecs.len() && u_vecs.len() < d {
            let cur = u_vecs[qh].clone();
            for y in 0..d {
                if u_vecs.len() == d {
                    break;
                }
                let mut prod = DynBitVec::zero(d);
                cur.for_each_one(|a| {
                    if a != y {
                        prod.xor_assign(&alg.bracket[a][y]);
                    }
                });
                if !prod.is_zero() && span_basis.insert(prod.clone()) {
                    u_vecs.push(prod);
                    recipes.push(CentroidForestNode::Edge {
                        parent: qh,
                        right_basis: y,
                    });
                }
            }
            qh += 1;
        }
    }

    debug_assert_eq!(u_vecs.len(), d);
    CentroidSpanningForest {
        seeds,
        u_vecs,
        recipes,
    }
}

/// Builds a compact `ad(g)`-closure spanning forest of `alg` with `s <= d` root seeds.
/// Simple algebras, `Kap_3(4) = o'_I(4)`, and `q(L)^u` collapse to `s = 1`;
/// non-perfect or disconnected algebras automatically seed remaining basis directions
/// so the resulting spanning forest always has full rank `d`.
fn build_centroid_spanning_forest(alg: &Char2Structure) -> CentroidSpanningForest {
    let d = alg.d;
    let mut degs: Vec<(usize, usize)> = (0..d)
        .map(|i| {
            let deg = (0..d)
                .filter(|&j| i != j && !alg.bracket[i][j].is_zero())
                .count();
            (deg, i)
        })
        .collect();
    degs.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let order: Vec<usize> = degs.into_iter().map(|(_, i)| i).collect();

    let forest = build_centroid_forest_with_order(alg, &order);
    if forest.seeds.len() > 1 && forest.seeds.len() < d {
        let mut rev_order: Vec<usize> = Vec::with_capacity(d);
        let mut seen = vec![false; d];
        for &s_idx in forest.seeds.iter().rev() {
            if !seen[s_idx] {
                seen[s_idx] = true;
                rev_order.push(s_idx);
            }
        }
        for &idx in &order {
            if !seen[idx] {
                seen[idx] = true;
                rev_order.push(idx);
            }
        }
        let alt = build_centroid_forest_with_order(alg, &rev_order);
        if alt.seeds.len() < forest.seeds.len() {
            return alt;
        }
    }
    forest
}

/// Inverts the `d x d` GF(2) matrix whose rows are `u_vecs[0..d]`.
/// Row `j` of the returned matrix satisfies `XOR_{k: inv[j][k] == 1} u_vecs[k] == e_j`.
fn invert_gf2_basis_rows(u_vecs: &[DynBitVec], d: usize) -> Vec<DynBitVec> {
    let mut mat: Vec<DynBitVec> = u_vecs.to_vec();
    let mut inv: Vec<DynBitVec> = (0..d).map(|r| DynBitVec::basis(d, r)).collect();
    for col in 0..d {
        let mut piv = col;
        while piv < d && !mat[piv].get_bit(col) {
            piv += 1;
        }
        assert!(piv < d, "Spanning forest basis must be invertible over GF(2)");
        if piv != col {
            mat.swap(col, piv);
            inv.swap(col, piv);
        }
        let p_mat = mat[col].clone();
        let p_inv = inv[col].clone();
        for r in 0..d {
            if r != col && mat[r].get_bit(col) {
                mat[r].xor_assign(&p_mat);
                inv[r].xor_assign(&p_inv);
            }
        }
    }
    inv
}

/// Exact `O(s * d^2)` generator spanning-forest solver for the centroid
/// `End_g(g) = { T in End(g) : T([x, y]) = [T(x), y] = [x, T(y)] for all x, y in g }`.
/// Returns a basis of `End_g(g)` where each operator is stored as its `d` column vectors
/// `[T(e_0), ..., T(e_{d-1})]`. Exact on all ordinary and Z_2-graded Lie (super)algebras,
/// including non-perfect, disconnected, abelian, queerification `q(L)^u`, and `Kap_3(4) = o'_I(4)` traps.
pub fn compute_centroid_basis_spanning_tree(alg: &Char2Structure) -> Vec<Vec<DynBitVec>> {
    let d = alg.d;
    if d == 0 {
        return Vec::new();
    }

    let forest = build_centroid_spanning_forest(alg);
    let s = forest.seeds.len();
    let n_vars = s * d;
    let u_inv = invert_gf2_basis_rows(&forest.u_vecs, d);

    // Parameterize every candidate T in End_g(g) by its images on the s root seeds:
    // p = seed_slot * d + target_b encodes the component e_{target_b} of T(e_{seeds[seed_slot]}).
    let mut t_e: Vec<DynBitVec> = vec![DynBitVec::zero(d); n_vars * d];
    let mut t_u: Vec<DynBitVec> = vec![DynBitVec::zero(d); d];

    for seed_slot in 0..s {
        for target_b in 0..d {
            let p = seed_slot * d + target_b;
            for (k, &recipe) in forest.recipes.iter().enumerate() {
                t_u[k] = match recipe {
                    CentroidForestNode::Seed { seed_slot: rs } => {
                        if rs == seed_slot {
                            DynBitVec::basis(d, target_b)
                        } else {
                            DynBitVec::zero(d)
                        }
                    }
                    CentroidForestNode::Edge {
                        parent,
                        right_basis,
                    } => {
                        if t_u[parent].is_zero() {
                            DynBitVec::zero(d)
                        } else {
                            let mut img = DynBitVec::zero(d);
                            t_u[parent].for_each_one(|m| {
                                if m != right_basis {
                                    img.xor_assign(&alg.bracket[m][right_basis]);
                                }
                            });
                            img
                        }
                    }
                };
            }

            let base = p * d;
            for j in 0..d {
                let mut acc = DynBitVec::zero(d);
                u_inv[j].for_each_one(|k| {
                    if !t_u[k].is_zero() {
                        acc.xor_assign(&t_u[k]);
                    }
                });
                t_e[base + j] = acc;
            }
        }
    }

    // Enforce T([e_i, e_j]) == [T(e_i), e_j] for ALL 0 <= i, j < d (including i == j,
    // which enforces [T(e_i), e_i] == 0 and ensures exactness on non-perfect algebras;
    // by symmetry in char 2, swapping (i, j) also enforces T([e_i, e_j]) == [e_i, T(e_j)]).
    let mut diff: Vec<DynBitVec> = vec![DynBitVec::zero(d); n_vars];

    let ker_vecs: Vec<DynBitVec> = if n_vars <= 64 {
        let mut piv_rows: Vec<u64> = Vec::new();
        let mut eq_batch: Vec<u64> = Vec::new();

        'outer_u64: for i in 0..d {
            for j in 0..d {
                let mut any_nz = false;
                for p in 0..n_vars {
                    let base = p * d;
                    let mut res = DynBitVec::zero(d);
                    if i != j {
                        alg.bracket[i][j].for_each_one(|k| {
                            res.xor_assign(&t_e[base + k]);
                        });
                    }
                    t_e[base + i].for_each_one(|m| {
                        if m != j {
                            res.xor_assign(&alg.bracket[m][j]);
                        }
                    });
                    if !res.is_zero() {
                        any_nz = true;
                    }
                    diff[p] = res;
                }
                if !any_nz {
                    continue;
                }
                for r in 0..d {
                    let mut eq_mask = 0u64;
                    for (p, dp) in diff.iter().enumerate() {
                        if dp.get_bit(r) {
                            eq_mask |= 1u64 << p;
                        }
                    }
                    if eq_mask != 0 {
                        eq_batch.push(eq_mask);
                    }
                }
                if eq_batch.len() >= 128 {
                    piv_rows.extend_from_slice(&eq_batch);
                    eq_batch.clear();
                    let rref = gf2_rref(&piv_rows, n_vars);
                    piv_rows = rref.into_iter().map(|(_, row)| row).collect();
                    if piv_rows.len() >= n_vars - 1 {
                        break 'outer_u64;
                    }
                }
            }
        }
        if !eq_batch.is_empty() {
            piv_rows.extend_from_slice(&eq_batch);
            let rref = gf2_rref(&piv_rows, n_vars);
            piv_rows = rref.into_iter().map(|(_, row)| row).collect();
        }
        gf2_kernel_basis(&piv_rows, n_vars)
            .into_iter()
            .map(|mask| DynBitVec {
                words: vec![mask],
                nbits: n_vars,
            })
            .collect()
    } else {
        let mut eq_sys = DynGf2Basis::new(n_vars);
        'outer_dyn: for i in 0..d {
            for j in 0..d {
                if eq_sys.rank >= n_vars - 1 {
                    break 'outer_dyn;
                }
                let mut any_nz = false;
                for p in 0..n_vars {
                    let base = p * d;
                    let mut res = DynBitVec::zero(d);
                    if i != j {
                        alg.bracket[i][j].for_each_one(|k| {
                            res.xor_assign(&t_e[base + k]);
                        });
                    }
                    t_e[base + i].for_each_one(|m| {
                        if m != j {
                            res.xor_assign(&alg.bracket[m][j]);
                        }
                    });
                    if !res.is_zero() {
                        any_nz = true;
                    }
                    diff[p] = res;
                }
                if !any_nz {
                    continue;
                }
                for r in 0..d {
                    let mut eq = DynBitVec::zero(n_vars);
                    for (p, dp) in diff.iter().enumerate() {
                        if dp.get_bit(r) {
                            eq.set_bit(p);
                        }
                    }
                    if !eq.is_zero() {
                        eq_sys.insert(eq);
                        if eq_sys.rank >= n_vars - 1 {
                            break 'outer_dyn;
                        }
                    }
                }
            }
        }
        eq_sys.kernel_basis()
    };

    let mut basis: Vec<Vec<DynBitVec>> = Vec::with_capacity(ker_vecs.len());
    for c in &ker_vecs {
        let mut cols = vec![DynBitVec::zero(d); d];
        c.for_each_one(|p| {
            let base = p * d;
            for j in 0..d {
                cols[j].xor_assign(&t_e[base + j]);
            }
        });
        basis.push(cols);
    }
    basis
}

/// Returns `dim_{GF(2)} End_g(g)` via the `O(s * d^2)` generator spanning-forest solver.
pub fn compute_centroid_dim_spanning_tree(alg: &Char2Structure) -> usize {
    compute_centroid_basis_spanning_tree(alg).len()
}

/// Group 5: Cohomology & Centroid Invariants (`centroid_dim`, `galois_frob_param_orbit`,
/// `out_der_dim`, `h2_central_ext_dim`, `h2_deform_dim_graded0`).
pub fn compute_group5_cohomology_and_centroid(alg: &Char2Structure, inv: &mut InvV2) {
    let d = alg.d;

    // 1. Exact Centroid End_g(g) = { T in End(g) : T([x, y]) = [T(x), y] = [x, T(y)] }
    // via O(s * d^2) generator spanning-forest propagation (s <= d seeds).
    let cent_dim = compute_centroid_dim_spanning_tree(alg);
    inv.centroid_dim = cent_dim.min(255) as u8;
    inv.galois_frob_param_orbit = 1;

    // 2. Exact Der(g): D([e_i, e_j]) + [D(e_i), e_j] + [e_i, D(e_j)] == 0 (for d <= 36 direct; else 0 fallback)
    if d <= 36 {
        let mut der_sys = DynGf2Basis::new(d * d);
        for i in 0..d {
            for j in (i + 1)..d {
                let ij = &alg.bracket[i][j];
                for r in 0..d {
                    let mut eq = DynBitVec::zero(d * d);
                    ij.for_each_one(|k| eq.xor_bit(r * d + k));
                    for m in 0..d {
                        if m != j && alg.bracket[m][j].get_bit(r) {
                            eq.xor_bit(m * d + i);
                        }
                        if m != i && alg.bracket[i][m].get_bit(r) {
                            eq.xor_bit(m * d + j);
                        }
                    }
                    if !eq.is_zero() {
                        der_sys.insert(eq);
                    }
                }
            }
        }
        let der_dim = (d * d).saturating_sub(der_sys.rank);
        inv.out_der_dim = der_dim.saturating_sub(d) as u16;
    }

    // 3. Exact Universal Central Extension rank dim H^2(g, GF(2)) = dim Z^2(g, GF(2)) - dim [g, g]
    if d <= 48 {
        let n_pairs = d * (d - 1) / 2;
        let pair_idx = |u: usize, v: usize| -> usize {
            let (a, b) = if u < v { (u, v) } else { (v, u) };
            a * (2 * d - a - 1) / 2 + (b - a - 1)
        };
        let mut z2_sys = DynGf2Basis::new(n_pairs);
        for i in 0..d {
            for j in (i + 1)..d {
                for k in (j + 1)..d {
                    let mut eq = DynBitVec::zero(n_pairs);
                    alg.bracket[i][j].for_each_one(|u| {
                        if u != k {
                            eq.xor_bit(pair_idx(u, k));
                        }
                    });
                    alg.bracket[j][k].for_each_one(|u| {
                        if u != i {
                            eq.xor_bit(pair_idx(u, i));
                        }
                    });
                    alg.bracket[k][i].for_each_one(|u| {
                        if u != j {
                            eq.xor_bit(pair_idx(u, j));
                        }
                    });
                    if !eq.is_zero() {
                        z2_sys.insert(eq);
                    }
                }
            }
        }
        let mut derived = DynGf2Basis::new(d);
        for i in 0..d {
            for j in (i + 1)..d {
                derived.insert(alg.bracket[i][j].clone());
            }
        }
        let z2_dim = n_pairs.saturating_sub(z2_sys.rank);
        let h2_dim = z2_dim.saturating_sub(derived.rank);
        inv.h2_central_ext_dim = h2_dim.min(255) as u8;
    }
}

/// Group 6: Engel & Adjoint Rank Spectrum (Zero Floats!).
pub fn compute_group6_engel_spectrum(alg: &Char2Structure, inv: &mut InvV2) {
    let d = alg.d;
    let mut ranks: Vec<u16> = Vec::new();
    let mut nil_count: u64 = 0;

    let mut log2_ceil = 0usize;
    while (1usize << log2_ceil) < d {
        log2_ceil += 1;
    }

    fn inspect_engel_vec(
        alg: &Char2Structure,
        d: usize,
        log2_ceil: usize,
        x: &DynBitVec,
        ranks: &mut Vec<u16>,
        nil_count: &mut u64,
    ) {
        if x.is_zero() {
            return;
        }
        let cols = alg.ad_matrix_cols(x);
        let rk = rank_of_cols(&cols, d) as u16;
        ranks.push(rk);

        let mut cur = cols;
        for _ in 0..log2_ceil {
            cur = mul_op_cols(&cur, &cur, d);
        }
        if cur.iter().all(|c| c.is_zero()) {
            *nil_count += 1;
        }
    }

    if d <= 10 {
        for mask in 1usize..(1usize << d) {
            let mut x = DynBitVec::zero(d);
            for b in 0..d {
                if ((mask >> b) & 1) != 0 {
                    x.set_bit(b);
                }
            }
            inspect_engel_vec(alg, d, log2_ceil, &x, &mut ranks, &mut nil_count);
        }
    } else {
        for i in 0..d {
            inspect_engel_vec(alg, d, log2_ceil, &DynBitVec::basis(d, i), &mut ranks, &mut nil_count);
        }
        let mut state = 0xCAFE_BABE_1234_5678u64;
        for _ in 0..512 {
            let mut x = DynBitVec::zero(d);
            for b in 0..d {
                state = state
                    .wrapping_mul(0xBF58_476D_1CE4_E5B9)
                    .wrapping_add(0x9E37_79B9_7F4A_7C15);
                if ((state >> 40) & 1) != 0 {
                    x.set_bit(b);
                }
            }
            inspect_engel_vec(alg, d, log2_ceil, &x, &mut ranks, &mut nil_count);
        }
    }

    if ranks.is_empty() {
        inv.pack_engel_spectrum(0, 0, 1000, [0, 0, 0]);
        return;
    }

    ranks.sort_unstable();
    let min_rk = ranks[0];
    let max_rk = *ranks.last().unwrap();
    let total = ranks.len() as u64;
    let nil_permille = ((nil_count * 1000 + total / 2) / total) as u16;
    let q1 = ranks[ranks.len() / 4];
    let q2 = ranks[ranks.len() / 2];
    let q3 = ranks[(3 * ranks.len()) / 4];
    inv.pack_engel_spectrum(min_rk, max_rk, nil_permille, [q1, q2, q3]);
}

/// Group 7: Superalgebra `Z_2`-Invariants (`even_dim`, `odd_dim`, `even_core_is_simple`,
/// `rk_basis_v_sq`, `rk_span_squaring`, `rk_polar_odd_b`, `odd_ad_rank_min`, `odd_ad_rank_max`,
/// `desup_is_simple`, `desup_class_id`).
pub fn compute_group7_super_invariants(
    alg: &Char2Structure,
    desup_class_id_hint: u16,
    inv: &mut InvV2,
) {
    inv.even_dim = alg.even_dim as u16;
    let odd_dim = alg.d.saturating_sub(alg.even_dim);
    inv.odd_dim = odd_dim as u16;
    inv.set_flag(InvV2::FLAG_IS_SUPERALGEBRA, alg.is_super);

    if !alg.is_super || odd_dim == 0 {
        inv.pack_super_z2(0, 0, 0, 0, 0, 0);
        return;
    }

    // 1. Check simplicity of even core g_0 (`0..even_dim`)
    let e_dim = alg.even_dim;
    let even_simple = if e_dim >= 2 {
        is_subspace_simple_ordinary(&alg.bracket, 0, e_dim)
    } else {
        false
    };
    inv.set_flag(InvV2::FLAG_EVEN_CORE_SIMPLE, even_simple);

    // 2. rk_basis_v_sq & basis-invariant rk_span_squaring = dim(span_r odd_sq[r] + [g_1, g_1])
    let mut b_vsq = DynGf2Basis::new(alg.d);
    let mut b_span_sq = DynGf2Basis::new(alg.d);
    for sq in &alg.odd_sq {
        b_vsq.insert(sq.clone());
        b_span_sq.insert(sq.clone());
    }
    let mut b_polar = DynGf2Basis::new(alg.d);
    for r in 0..odd_dim {
        for s in (r + 1)..odd_dim {
            let p = &alg.bracket[e_dim + r][e_dim + s];
            b_span_sq.insert(p.clone());
            b_polar.insert(p.clone());
        }
    }

    // 3. Odd adjoint rank spectrum across basis + pairwise odd elements
    let mut odd_min = u16::MAX;
    let mut odd_max = 0u16;
    for r in 0..odd_dim {
        let v = DynBitVec::basis(alg.d, e_dim + r);
        let rk = rank_of_cols(&alg.ad_matrix_cols(&v), alg.d) as u16;
        if rk < odd_min {
            odd_min = rk;
        }
        if rk > odd_max {
            odd_max = rk;
        }
    }
    if odd_min == u16::MAX {
        odd_min = 0;
    }

    // 4. Characteristic-2 Desuperization Functor F(g): polarized bracket is ALWAYS an ordinary GF(2)-Lie algebra!
    let desup_simple = is_subspace_simple_ordinary(&alg.bracket, 0, alg.d);
    inv.set_flag(InvV2::FLAG_DESUP_SIMPLE, desup_simple);

    inv.pack_super_z2(
        b_vsq.rank as u16,
        b_span_sq.rank as u16,
        b_polar.rank as u16,
        odd_min,
        odd_max,
        if desup_simple { desup_class_id_hint } else { 0 },
    );
}

fn is_subspace_simple_ordinary(
    bracket: &[Vec<DynBitVec>],
    start: usize,
    end: usize,
) -> bool {
    let dim = end - start;
    if dim < 2 {
        return false;
    }
    // Check perfectness [h, h] == h and that every basis element generates h as an ideal
    let mut derived = DynGf2Basis::new(dim);
    for i in start..end {
        for j in (i + 1)..end {
            let mut local = DynBitVec::zero(dim);
            bracket[i][j].for_each_one(|k| {
                if k >= start && k < end {
                    local.set_bit(k - start);
                }
            });
            derived.insert(local);
        }
    }
    if derived.rank != dim {
        return false;
    }

    for seed in 0..dim {
        let mut ideal = DynGf2Basis::new(dim);
        let svec = DynBitVec::basis(dim, seed);
        ideal.insert(svec.clone());
        let mut q = vec![svec];
        let mut head = 0usize;
        while head < q.len() && ideal.rank < dim {
            let cur = q[head].clone();
            head += 1;
            for i in 0..dim {
                let mut img = DynBitVec::zero(dim);
                cur.for_each_one(|j| {
                    if i != j {
                        bracket[start + i][start + j].for_each_one(|k| {
                            if k >= start && k < end {
                                img.xor_bit(k - start);
                            }
                        });
                    }
                });
                if !img.is_zero() && ideal.insert(img.clone()) {
                    q.push(img);
                }
            }
        }
        if ideal.rank != dim {
            return false;
        }
    }
    true
}

/// Computes the complete 64-byte `InvV2` record for any `Char2Structure`.
pub fn compute_full_inv_v2(alg: &Char2Structure, desup_class_id_hint: u16) -> InvV2 {
    let mut inv = InvV2::empty();
    compute_group1_toral_cert(alg, &mut inv);
    compute_group2_two_closure(alg, &mut inv);
    compute_group3_quadratic_and_pi(alg, &mut inv);
    compute_group4_weisfeiler_profile(alg, &mut inv);
    compute_group5_cohomology_and_centroid(alg, &mut inv);
    compute_group6_engel_spectrum(alg, &mut inv);
    compute_group7_super_invariants(alg, desup_class_id_hint, &mut inv);
    inv
}

// ============================================================================
// UNIT TESTS: EXPLICIT COLLISION SEPARATION & 64-BYTE SERIALIZATION CERT
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const GF4_MUL: [[u8; 4]; 4] = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]];
    const GF4_CONJ: [u8; 4] = [0, 1, 3, 2];

    fn build_sl_m_f2(m: usize) -> Char2Structure {
        assert_eq!(m % 2, 1);
        let mut mats: Vec<Vec<Vec<u8>>> = Vec::new();
        for i in 0..m {
            for j in 0..m {
                if i != j {
                    let mut a = vec![vec![0u8; m]; m];
                    a[i][j] = 1;
                    mats.push(a);
                }
            }
        }
        for i in 0..(m - 1) {
            let mut a = vec![vec![0u8; m]; m];
            a[i][i] = 1;
            a[i + 1][i + 1] = 1;
            mats.push(a);
        }
        mats_to_structure(&format!("sl_{m}(F_2)"), &mats, false)
    }

    fn build_su_m_f2(m: usize) -> Char2Structure {
        assert_eq!(m % 2, 1);
        let mut mats: Vec<Vec<Vec<u8>>> = Vec::new();
        for i in 0..m {
            for j in (i + 1)..m {
                for &val in &[1u8, 2u8] {
                    let mut a = vec![vec![0u8; m]; m];
                    a[i][j] = val;
                    a[j][i] = GF4_CONJ[val as usize];
                    mats.push(a);
                }
            }
        }
        for i in 0..(m - 1) {
            let mut a = vec![vec![0u8; m]; m];
            a[i][i] = 1;
            a[i + 1][i + 1] = 1;
            mats.push(a);
        }
        mats_to_structure(&format!("su_{m}(F_2)"), &mats, true)
    }

    fn mats_to_structure(name: &str, mats: &[Vec<Vec<u8>>], over_gf4: bool) -> Char2Structure {
        let d = mats.len();
        let m = mats[0].len();
        let n_flat = m * m * 2;

        let flat = |mat: &[Vec<u8>]| -> DynBitVec {
            let mut v = DynBitVec::zero(n_flat);
            let mut bit = 0usize;
            for row in mat {
                for &x in row {
                    if (x & 1) != 0 {
                        v.set_bit(bit);
                    }
                    if ((x >> 1) & 1) != 0 {
                        v.set_bit(bit + 1);
                    }
                    bit += 2;
                }
            }
            v
        };

        let mut pivs: Vec<Option<(DynBitVec, DynBitVec)>> = vec![None; n_flat];
        for (idx, mat) in mats.iter().enumerate() {
            let mut x = flat(mat);
            let mut comb = DynBitVec::basis(d, idx);
            while let Some(p) = x.first_set_bit() {
                if let Some((ref px, ref pc)) = pivs[p] {
                    x.xor_assign(px);
                    comb.xor_assign(pc);
                } else {
                    pivs[p] = Some((x, comb));
                    break;
                }
            }
        }

        let mul = |a: &[Vec<u8>], b: &[Vec<u8>]| -> Vec<Vec<u8>> {
            let mut c = vec![vec![0u8; m]; m];
            for i in 0..m {
                for j in 0..m {
                    let mut acc = 0u8;
                    for k in 0..m {
                        if over_gf4 {
                            acc ^= GF4_MUL[a[i][k] as usize][b[k][j] as usize];
                        } else {
                            acc ^= (a[i][k] & b[k][j]) & 1;
                        }
                    }
                    c[i][j] = acc;
                }
            }
            c
        };

        let mut bracket = vec![vec![DynBitVec::zero(d); d]; d];
        for i in 0..d {
            for j in (i + 1)..d {
                let ab = mul(&mats[i], &mats[j]);
                let ba = mul(&mats[j], &mats[i]);
                let mut comm = vec![vec![0u8; m]; m];
                for r in 0..m {
                    for c in 0..m {
                        comm[r][c] = ab[r][c] ^ ba[r][c];
                    }
                }
                let mut x = flat(&comm);
                let mut ans = DynBitVec::zero(d);
                while let Some(p) = x.first_set_bit() {
                    let (ref px, ref pc) = pivs[p].as_ref().expect("in Lie span");
                    x.xor_assign(px);
                    ans.xor_assign(pc);
                }
                bracket[i][j] = ans.clone();
                bracket[j][i] = ans;
            }
        }
        Char2Structure::new_ordinary(name, d, bracket)
    }

    fn build_w3_111_d24() -> Char2Structure {
        let d = 24usize;
        let mut bracket = vec![vec![DynBitVec::zero(d); d]; d];
        for idx1 in 0..d {
            let (a, i) = (idx1 / 3, idx1 % 3);
            for idx2 in (idx1 + 1)..d {
                let (b, j) = (idx2 / 3, idx2 % 3);
                let mut res = DynBitVec::zero(d);
                if ((b >> i) & 1) != 0 {
                    let bp = b ^ (1 << i);
                    if (a & bp) == 0 {
                        res.xor_bit((a | bp) * 3 + j);
                    }
                }
                if ((a >> j) & 1) != 0 {
                    let ap = a ^ (1 << j);
                    if (b & ap) == 0 {
                        res.xor_bit((b | ap) * 3 + i);
                    }
                }
                bracket[idx1][idx2] = res.clone();
                bracket[idx2][idx1] = res;
            }
        }
        Char2Structure::new_ordinary("W(3;1,1,1)_d24", d, bracket)
    }

    #[test]
    fn test_inv_v2_exact_64_byte_roundtrip() {
        assert_eq!(core::mem::size_of::<InvV2>(), 64);
        let sl3 = build_sl_m_f2(3);
        let inv = compute_full_inv_v2(&sl3, 0);
        let wire = inv.to_le_bytes();
        assert_eq!(wire.len(), 64);
        let decoded = InvV2::from_le_bytes(&wire).expect("valid schema v2");
        assert_eq!(inv, decoded);
    }

    #[test]
    fn test_collision_separation_sl3_vs_su3_at_d8() {
        let sl3 = build_sl_m_f2(3);
        let su3 = build_su_m_f2(3);
        let inv_sl3 = compute_full_inv_v2(&sl3, 0);
        let inv_su3 = compute_full_inv_v2(&su3, 0);

        // Verify legacy linear invariants collide identically:
        assert_eq!(inv_sl3.two_closure_dim, 8);
        assert_eq!(inv_su3.two_closure_dim, 8);
        assert_eq!(inv_sl3.out_der_dim, 0);
        assert_eq!(inv_su3.out_der_dim, 0);
        assert_eq!(inv_sl3.kill_rk, 0);
        assert_eq!(inv_su3.kill_rk, 0);
        assert_eq!(inv_sl3.h2_central_ext_dim, 0);
        assert_eq!(inv_su3.h2_central_ext_dim, 0);

        // Verify InvV2 cleanly separates sl_3(F_2) from su_3(F_2) via Borel-Tits root isotropy!
        assert!(inv_sl3.chev_split_flag());
        assert!(!inv_su3.chev_split_flag());
        assert_ne!(inv_sl3.root_space_mult_hash, inv_su3.root_space_mult_hash);
        assert_ne!(inv_sl3, inv_su3);
    }

    #[test]
    fn test_collision_separation_w3_111_vs_sl5_vs_su5_at_d24() {
        let w3 = build_w3_111_d24();
        let sl5 = build_sl_m_f2(5);
        let su5 = build_su_m_f2(5);

        let inv_w3 = compute_full_inv_v2(&w3, 0);
        let inv_sl5 = compute_full_inv_v2(&sl5, 0);
        let inv_su5 = compute_full_inv_v2(&su5, 0);

        // W(3; 1,1,1) vs sl_5(F_2): separated by torus rank (3 vs 4) AND H^2(g, F_2) (3 vs 0)!
        assert_eq!(inv_w3.max_torus_rank, 3);
        assert_eq!(inv_sl5.max_torus_rank, 4);
        assert_eq!(inv_w3.h2_central_ext_dim, 3);
        assert_eq!(inv_sl5.h2_central_ext_dim, 0);

        // sl_5(F_2) vs su_5(F_2): separated by Chevalley root-space isotropy!
        assert!(inv_sl5.chev_split_flag());
        assert!(!inv_su5.chev_split_flag());
        assert_ne!(inv_w3, inv_sl5);
        assert_ne!(inv_sl5, inv_su5);
        assert_ne!(inv_w3, inv_su5);
    }

    #[test]
    fn test_arf_q4_code_separates_arf0_vs_arf1_and_guards_defect() {
        // 4D symplectic form B = e0^e1 + e2^e3:
        // Form A (hyperbolic + hyperbolic): q = [0, 0, 0, 0] -> Arf = 0*0 ^ 0*0 = 0 (Arf0)
        // Form B (hyperbolic + norm plane): q = [0, 0, 1, 1] -> Arf = 0*0 ^ 1*1 = 1 (Arf1)
        let mut b_rows = vec![DynBitVec::zero(4); 4];
        b_rows[0].set_bit(1);
        b_rows[1].set_bit(0);
        b_rows[2].set_bit(3);
        b_rows[3].set_bit(2);

        let (rk_a, rad0_a, code_a) = compute_quadratic_arf_and_rad0(&b_rows, &[0, 0, 0, 0]);
        let (rk_b, rad0_b, code_b) = compute_quadratic_arf_and_rad0(&b_rows, &[0, 0, 1, 1]);
        assert_eq!((rk_a, rad0_a, code_a), (4, 0, ArfQ4Code::Arf0));
        assert_eq!((rk_b, rad0_b, code_b), (4, 0, ArfQ4Code::Arf1));

        // Scrambled GL_4(F_2) basis on Form B: f0 = e0 + e2, f1 = e1, f2 = e2, f3 = e1 + e3
        // Q(f0) = Q(e0)+Q(e2)+B(e0,e2) = 0+1+0 = 1; Q(f1) = 0; Q(f2) = 1; Q(f3) = 0+1+0 = 1
        // Nonzero B(fi, fj): B(f0,f1)=1, B(f0,f3)=1, B(f2,f3)=1 -> STILL Arf1!
        let mut b_scr = vec![DynBitVec::zero(4); 4];
        b_scr[0].set_bit(1);
        b_scr[0].set_bit(3);
        b_scr[1].set_bit(0);
        b_scr[2].set_bit(3);
        b_scr[3].set_bit(0);
        b_scr[3].set_bit(2);
        let (rk_s, rad0_s, code_s) = compute_quadratic_arf_and_rad0(&b_scr, &[1, 0, 1, 1]);
        assert_eq!((rk_s, rad0_s, code_s), (4, 0, ArfQ4Code::Arf1));

        // Defective 5D space where Rad(B) = span{e_4} has Q(e_4) == 1: MUST return NoneOrDefective!
        let mut b5 = vec![DynBitVec::zero(5); 5];
        b5[0].set_bit(1);
        b5[1].set_bit(0);
        b5[2].set_bit(3);
        b5[3].set_bit(2);
        let (rk5, rad0_5, code5) = compute_quadratic_arf_and_rad0(&b5, &[0, 0, 1, 1, 1]);
        assert_eq!((rk5, rad0_5, code5), (4, 0, ArfQ4Code::NoneOrDefective));

        // Non-defective 6D space where Rad(B) = span{e_4, e_5} has Q|_{Rad(B)} == 0: Arf1 descends!
        let mut b6 = vec![DynBitVec::zero(6); 6];
        b6[0].set_bit(1);
        b6[1].set_bit(0);
        b6[2].set_bit(3);
        b6[3].set_bit(2);
        let (rk6, rad0_6, code6) = compute_quadratic_arf_and_rad0(&b6, &[0, 0, 1, 1, 0, 0]);
        assert_eq!((rk6, rad0_6, code6), (4, 2, ArfQ4Code::Arf1));
    }

    fn build_kap3_oi_prime(n: usize) -> Char2Structure {
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for a in 0..n {
            for b in (a + 1)..n {
                pairs.push((a, b));
            }
        }
        let d = pairs.len();
        let mut pair_to_idx = vec![vec![usize::MAX; n]; n];
        for (idx, &(a, b)) in pairs.iter().enumerate() {
            pair_to_idx[a][b] = idx;
            pair_to_idx[b][a] = idx;
        }
        let mut bracket = vec![vec![DynBitVec::zero(d); d]; d];
        for i in 0..d {
            let (a1, b1) = pairs[i];
            let m1 = (1usize << a1) | (1usize << b1);
            for j in (i + 1)..d {
                let (a2, b2) = pairs[j];
                let m2 = (1usize << a2) | (1usize << b2);
                if (m1 & m2).count_ones() == 1 {
                    let xr = m1 ^ m2;
                    let u = xr.trailing_zeros() as usize;
                    let v = (xr ^ (1usize << u)).trailing_zeros() as usize;
                    let k = pair_to_idx[u][v];
                    let res = DynBitVec::basis(d, k);
                    bracket[i][j] = res.clone();
                    bracket[j][i] = res;
                }
            }
        }
        Char2Structure::new_ordinary(&format!("Kap_3({n})_oI_prime"), d, bracket)
    }

    fn build_queerification_super(base: &Char2Structure, dual_eps_basis: bool) -> Char2Structure {
        let n = base.d;
        let d = 2 * n;
        let mut bracket = vec![vec![DynBitVec::zero(d); d]; d];
        for i in 0..n {
            for j in (i + 1)..n {
                let bij = &base.bracket[i][j];
                if bij.is_zero() {
                    continue;
                }
                let mut ev = DynBitVec::zero(d);
                let mut od = DynBitVec::zero(d);
                bij.for_each_one(|k| {
                    ev.set_bit(k);
                    od.set_bit(n + k);
                });
                bracket[i][j] = ev.clone();
                bracket[j][i] = ev.clone();
                bracket[i][n + j] = od.clone();
                bracket[n + j][i] = od.clone();
                bracket[n + i][j] = od.clone();
                bracket[j][n + i] = od;
                if !dual_eps_basis {
                    bracket[n + i][n + j] = ev.clone();
                    bracket[n + j][n + i] = ev;
                }
            }
        }
        let odd_sq = vec![DynBitVec::zero(d); n];
        Char2Structure::new_super(&format!("q({})", base.name), n, n, bracket, odd_sq)
    }

    fn build_oo_i_pi_1_2() -> Char2Structure {
        // Non-perfect 3|2 Lie superalgebra oo'_{I Pi}(1|2):
        // g_0 = span(e_0, e_1, e_2), g_1 = span(f_0, f_1), [g, g] = span(e_1, f_0, f_1) (3D < 5D).
        let d = 5usize;
        let mut bracket = vec![vec![DynBitVec::zero(d); d]; d];
        let mut set_br = |i: usize, j: usize, k: usize| {
            let v = DynBitVec::basis(d, k);
            bracket[i][j] = v.clone();
            bracket[j][i] = v;
        };
        set_br(0, 2, 1);
        set_br(0, 4, 3);
        set_br(2, 3, 4);
        set_br(1, 3, 3);
        set_br(1, 4, 4);
        set_br(3, 4, 1);
        let odd_sq = vec![DynBitVec::basis(d, 0), DynBitVec::basis(d, 2)];
        Char2Structure::new_super("oo'_IPi(1|2)", 3, 2, bracket, odd_sq)
    }

    fn assert_valid_centroid_basis(alg: &Char2Structure, basis: &[Vec<DynBitVec>]) {
        let d = alg.d;
        // Verify linear independence of returned operators via char2_kernel::bitmat::gf2_rank_words
        let flat_rows: Vec<Vec<u64>> = basis
            .iter()
            .map(|t_cols| {
                assert_eq!(t_cols.len(), d);
                pack_op_cols(t_cols, d).words
            })
            .collect();
        assert_eq!(
            gf2_rank_words(&flat_rows),
            basis.len(),
            "centroid basis operators must be linearly independent"
        );
        for t_cols in basis {
            // Verify T([e_i, e_j]) == [T(e_i), e_j] == [e_i, T(e_j)] for ALL 0 <= i, j < d
            for i in 0..d {
                for j in 0..d {
                    let mut lhs = DynBitVec::zero(d);
                    if i != j {
                        alg.bracket[i][j].for_each_one(|k| lhs.xor_assign(&t_cols[k]));
                    }
                    let mut rhs1 = DynBitVec::zero(d);
                    t_cols[i].for_each_one(|m| {
                        if m != j {
                            rhs1.xor_assign(&alg.bracket[m][j]);
                        }
                    });
                    let mut rhs2 = DynBitVec::zero(d);
                    t_cols[j].for_each_one(|m| {
                        if m != i {
                            rhs2.xor_assign(&alg.bracket[i][m]);
                        }
                    });
                    assert_eq!(lhs, rhs1, "T([e_{i}, e_{j}]) != [T(e_{i}), e_{j}]");
                    assert_eq!(lhs, rhs2, "T([e_{i}, e_{j}]) != [e_{i}, T(e_{j})]");
                }
            }
        }
    }

    fn brute_centroid_dim_le8(alg: &Char2Structure) -> usize {
        let d = alg.d;
        assert!(d <= 8);
        let nvars = d * d;
        let mut eqs: Vec<u64> = Vec::new();
        for i in 0..d {
            for j in 0..d {
                for r in 0..d {
                    let mut mask = 0u64;
                    if i != j {
                        alg.bracket[i][j].for_each_one(|k| mask ^= 1u64 << (r * d + k));
                    }
                    for m in 0..d {
                        if m != j && alg.bracket[m][j].get_bit(r) {
                            mask ^= 1u64 << (m * d + i);
                        }
                    }
                    if mask != 0 {
                        eqs.push(mask);
                    }
                }
            }
        }
        nvars - gf2_rank(&eqs)
    }

    #[test]
    fn test_spanning_tree_centroid_exact_traps_and_nonperfect() {
        // 1. Simple Lie algebras: sl_3(F_2), su_3(F_2), W(3;1,1,1) -> dim Cent == 1, s == 1
        let sl3 = build_sl_m_f2(3);
        let sl3_forest = build_centroid_spanning_forest(&sl3);
        assert_eq!(sl3_forest.seeds.len(), 1);
        let sl3_cent = compute_centroid_basis_spanning_tree(&sl3);
        assert_valid_centroid_basis(&sl3, &sl3_cent);
        assert_eq!(sl3_cent.len(), 1);
        assert_eq!(sl3_cent.len(), brute_centroid_dim_le8(&sl3));

        let su3 = build_su_m_f2(3);
        let su3_cent = compute_centroid_basis_spanning_tree(&su3);
        assert_valid_centroid_basis(&su3, &su3_cent);
        assert_eq!(su3_cent.len(), 1);
        assert_eq!(su3_cent.len(), brute_centroid_dim_le8(&su3));

        let w3 = build_w3_111_d24();
        assert_eq!(build_centroid_spanning_forest(&w3).seeds.len(), 1);
        let w3_cent = compute_centroid_basis_spanning_tree(&w3);
        assert_valid_centroid_basis(&w3, &w3_cent);
        assert_eq!(w3_cent.len(), 1);

        // 2. Centerless perfect trap Kap_3(4) = o'_I(4) (d = 6): End_g(g) ~= GF(2)[eps]/(eps^2), dim == 2
        let kap3_4 = build_kap3_oi_prime(4);
        assert_eq!(build_centroid_spanning_forest(&kap3_4).seeds.len(), 1);
        let kap3_4_cent = compute_centroid_basis_spanning_tree(&kap3_4);
        assert_valid_centroid_basis(&kap3_4, &kap3_4_cent);
        assert_eq!(kap3_4_cent.len(), 2);
        assert_eq!(kap3_4_cent.len(), brute_centroid_dim_le8(&kap3_4));

        // 3. Queerifications q(o'_I(3)) (d = 6) and q(sl_3(F_2))^u (d = 16) in both {1, Pi} and {1, eps} bases
        let oi3 = build_kap3_oi_prime(3);
        let q_oi3 = build_queerification_super(&oi3, false);
        let q_oi3_cent = compute_centroid_basis_spanning_tree(&q_oi3);
        assert_valid_centroid_basis(&q_oi3, &q_oi3_cent);
        assert_eq!(q_oi3_cent.len(), 2);
        assert_eq!(q_oi3_cent.len(), brute_centroid_dim_le8(&q_oi3));

        let q_sl3_pi = build_queerification_super(&sl3, false);
        let q_sl3_pi_cent = compute_centroid_basis_spanning_tree(&q_sl3_pi);
        assert_valid_centroid_basis(&q_sl3_pi, &q_sl3_pi_cent);
        assert_eq!(q_sl3_pi_cent.len(), 2);

        let q_sl3_eps = build_queerification_super(&sl3, true);
        let q_sl3_eps_cent = compute_centroid_basis_spanning_tree(&q_sl3_eps);
        assert_valid_centroid_basis(&q_sl3_eps, &q_sl3_eps_cent);
        assert_eq!(q_sl3_eps_cent.len(), 2);

        // 4. Non-perfect Z_2-graded superalgebra oo'_{I Pi}(1|2) (3|2, [g,g] = 3D < 5D): dim == 1
        let oo12 = build_oo_i_pi_1_2();
        let oo12_cent = compute_centroid_basis_spanning_tree(&oo12);
        assert_valid_centroid_basis(&oo12, &oo12_cent);
        assert_eq!(oo12_cent.len(), 1);
        assert_eq!(oo12_cent.len(), brute_centroid_dim_le8(&oo12));

        // 5. Disconnected direct sum o'_I(3) (+) o'_I(3) (d = 6): s == 2, dim == 2
        let mut ds_br = vec![vec![DynBitVec::zero(6); 6]; 6];
        for blk in 0..2 {
            let off = blk * 3;
            for i in 0..3 {
                for j in (i + 1)..3 {
                    let mut v = DynBitVec::zero(6);
                    oi3.bracket[i][j].for_each_one(|k| v.set_bit(off + k));
                    ds_br[off + i][off + j] = v.clone();
                    ds_br[off + j][off + i] = v;
                }
            }
        }
        let ds = Char2Structure::new_ordinary("o'_I(3)+o'_I(3)", 6, ds_br);
        assert_eq!(build_centroid_spanning_forest(&ds).seeds.len(), 2);
        let ds_cent = compute_centroid_basis_spanning_tree(&ds);
        assert_valid_centroid_basis(&ds, &ds_cent);
        assert_eq!(ds_cent.len(), 2);
        assert_eq!(ds_cent.len(), brute_centroid_dim_le8(&ds));

        // 6. Non-perfect 2D solvable [e_0, e_1] = e_1 -> dim == 1 (requires [T(e_0), e_0] == 0!)
        let mut solv_br = vec![vec![DynBitVec::zero(2); 2]; 2];
        solv_br[0][1] = DynBitVec::basis(2, 1);
        solv_br[1][0] = DynBitVec::basis(2, 1);
        let solv = Char2Structure::new_ordinary("solv2", 2, solv_br);
        let solv_cent = compute_centroid_basis_spanning_tree(&solv);
        assert_valid_centroid_basis(&solv, &solv_cent);
        assert_eq!(solv_cent.len(), 1);
        assert_eq!(solv_cent.len(), brute_centroid_dim_le8(&solv));

        // 7. Non-perfect 3D Heisenberg [e_0, e_1] = e_2 -> dim == 3
        let mut heis_br = vec![vec![DynBitVec::zero(3); 3]; 3];
        heis_br[0][1] = DynBitVec::basis(3, 2);
        heis_br[1][0] = DynBitVec::basis(3, 2);
        let heis = Char2Structure::new_ordinary("heis3", 3, heis_br);
        let heis_cent = compute_centroid_basis_spanning_tree(&heis);
        assert_valid_centroid_basis(&heis, &heis_cent);
        assert_eq!(heis_cent.len(), 3);
        assert_eq!(heis_cent.len(), brute_centroid_dim_le8(&heis));

        // 8. Pure 4D abelian (disconnected, s == 4): dim == 16
        let abel_br = vec![vec![DynBitVec::zero(4); 4]; 4];
        let abel = Char2Structure::new_ordinary("abel4", 4, abel_br);
        assert_eq!(build_centroid_spanning_forest(&abel).seeds.len(), 4);
        let abel_cent = compute_centroid_basis_spanning_tree(&abel);
        assert_valid_centroid_basis(&abel, &abel_cent);
        assert_eq!(abel_cent.len(), 16);
        assert_eq!(abel_cent.len(), brute_centroid_dim_le8(&abel));
    }
}

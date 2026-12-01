#![deny(warnings)]
#![allow(dead_code)]
//! Workstream 6: Characteristic-2 Lie Algebra DNA Marker (`C2DNA`)
//!
//! Mathematically grounded, strictly basis-invariant, zero-float, pure-`std`
//! 7-bit ASCII identification, fingerprinting, and exon-alignment engine for
//! characteristic-2 Lie algebras (`C2L`) and `Z_2`-graded Lie superalgebras (`C2S`).
//!
//! Architectural Guarantees:
//! 1. Zero basis dependence: Every bit of `dna_sequence_64`, `dna_packed_128`,
//!    `dna_hash64`, and `dna_accession` is a pure function of basis-invariant
//!    structural dimensions, operator-rank cascades, bilinear/quadratic radical
//!    invariants, and toral root-space geometry over `GF(2)`.
//! 2. Zero floating-point arithmetic: All ratios, octiles, quartiles, and
//!    alignment scores use exact 64-bit integer arithmetic (`0` `f32`/`f64`).
//! 3. Compact 2-bit nucleotide encoding (`00='A', 01='C', 10='G', 11='T'`):
//!    8 functional exons x 8 bases (16 bits) = 64 bases = 128 bits = 16 bytes.

use std::fmt;

/// Kingdom / Phylum classification for characteristic-2 algebraic structures.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LieKingdom {
    /// Ordinary characteristic-2 Lie algebra (`C2L`, odd sector `d_1 == 0`).
    OrdinaryLie,
    /// `Z_2`-graded characteristic-2 Lie superalgebra (`C2S`, `d = d_0 + d_1`, `d_1 > 0`).
    SuperLie,
}

impl LieKingdom {
    pub fn prefix_code(self) -> &'static str {
        match self {
            LieKingdom::OrdinaryLie => "C2L",
            LieKingdom::SuperLie => "C2S",
        }
    }

    pub fn code_byte(self) -> u8 {
        match self {
            LieKingdom::OrdinaryLie => 0,
            LieKingdom::SuperLie => 1,
        }
    }

    pub fn from_code_byte(code: u8) -> Result<Self, DnaError> {
        match code {
            0 => Ok(LieKingdom::OrdinaryLie),
            1 => Ok(LieKingdom::SuperLie),
            _ => Err(DnaError::InvalidBinaryCode("kingdom", code as u32)),
        }
    }
}

/// Twelve canonical characteristic-2 structural mechanism loci (`M01`..`M12`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MechanismLocus {
    /// `M01`: Classical Chevalley / Steinberg (`psl_m`, `psu_m`, `sp_2n`, `f4`, `e6`, `e7`, `e8`).
    M01ClassicalChevalleySteinberg,
    /// `M02`: Cartan-type vectorial (`W`, `S`, `H`, `K` divided-power families).
    M02CartanVectorial,
    /// `M03`: Melikyan / Skryabin / Brown / Frank characteristic-2 exceptional families.
    M03ExceptionalMelikyanBrown,
    /// `M04`: Kaplansky / Kawasumi / Block / Ree-generalized form-group algebras (`Kap_1`, `Kap_2`, `Block`).
    M04KaplanskyKawasumiBlock,
    /// `M05`: Undeformed alternating / orthogonal / symplectic form cores (`Alt_H`, `O_I'`).
    M05AlternatingFormCore,
    /// `M06`: Indigenous BGLLS desuperized & characteristic-2 simple algebras (`gs(2)`, `svect`, `vas`, `vle`, `kas`, `sle`, `kle`, `mb`, `wk(4)`).
    M06BgllsIndigenousDesup,
    /// `M07`: Carry-diagonalized deformations (`CarryDiag` over `Alt_H` / Kummer multi-planes).
    M07CarryDiagDeformation,
    /// `M08`: Unipotent-Jordan / Type-III filtered algebras (`TypeIII_UnipJordan`).
    M08TypeIiiUnipotentJordan,
    /// `M09`: Galois twist / Weil restriction / outer descent (`R_{F_{2^r}/F_2}`, Stage 15B / 17B Galois).
    M09WeilGaloisDescent,
    /// `M10`: Indigenous characteristic-2 `Z_2`-graded simple Lie superalgebras (`C2S`).
    M10IndigenousSuperalgebra,
    /// `M11`: Non-simple extension, semidirect product, central extension, or solvable/nilpotent ideal structure.
    M11NonSimpleExtension,
    /// `M12`: De-novo / empirical unclassified simple characteristic-2 structure.
    M12DeNovoEmpirical,
}

impl MechanismLocus {
    pub fn index_1based(self) -> u8 {
        match self {
            MechanismLocus::M01ClassicalChevalleySteinberg => 1,
            MechanismLocus::M02CartanVectorial => 2,
            MechanismLocus::M03ExceptionalMelikyanBrown => 3,
            MechanismLocus::M04KaplanskyKawasumiBlock => 4,
            MechanismLocus::M05AlternatingFormCore => 5,
            MechanismLocus::M06BgllsIndigenousDesup => 6,
            MechanismLocus::M07CarryDiagDeformation => 7,
            MechanismLocus::M08TypeIiiUnipotentJordan => 8,
            MechanismLocus::M09WeilGaloisDescent => 9,
            MechanismLocus::M10IndigenousSuperalgebra => 10,
            MechanismLocus::M11NonSimpleExtension => 11,
            MechanismLocus::M12DeNovoEmpirical => 12,
        }
    }

    pub fn from_index_1based(idx: u8) -> Result<Self, DnaError> {
        match idx {
            1 => Ok(MechanismLocus::M01ClassicalChevalleySteinberg),
            2 => Ok(MechanismLocus::M02CartanVectorial),
            3 => Ok(MechanismLocus::M03ExceptionalMelikyanBrown),
            4 => Ok(MechanismLocus::M04KaplanskyKawasumiBlock),
            5 => Ok(MechanismLocus::M05AlternatingFormCore),
            6 => Ok(MechanismLocus::M06BgllsIndigenousDesup),
            7 => Ok(MechanismLocus::M07CarryDiagDeformation),
            8 => Ok(MechanismLocus::M08TypeIiiUnipotentJordan),
            9 => Ok(MechanismLocus::M09WeilGaloisDescent),
            10 => Ok(MechanismLocus::M10IndigenousSuperalgebra),
            11 => Ok(MechanismLocus::M11NonSimpleExtension),
            12 => Ok(MechanismLocus::M12DeNovoEmpirical),
            _ => Err(DnaError::InvalidBinaryCode("mechanism_locus", idx as u32)),
        }
    }

    pub fn short_tag(self) -> &'static str {
        match self {
            MechanismLocus::M01ClassicalChevalleySteinberg => "M01",
            MechanismLocus::M02CartanVectorial => "M02",
            MechanismLocus::M03ExceptionalMelikyanBrown => "M03",
            MechanismLocus::M04KaplanskyKawasumiBlock => "M04",
            MechanismLocus::M05AlternatingFormCore => "M05",
            MechanismLocus::M06BgllsIndigenousDesup => "M06",
            MechanismLocus::M07CarryDiagDeformation => "M07",
            MechanismLocus::M08TypeIiiUnipotentJordan => "M08",
            MechanismLocus::M09WeilGaloisDescent => "M09",
            MechanismLocus::M10IndigenousSuperalgebra => "M10",
            MechanismLocus::M11NonSimpleExtension => "M11",
            MechanismLocus::M12DeNovoEmpirical => "M12",
        }
    }

    pub fn description(self) -> &'static str {
        match self {
            MechanismLocus::M01ClassicalChevalleySteinberg => "Classical Chevalley / Steinberg",
            MechanismLocus::M02CartanVectorial => "Cartan-Type Vectorial",
            MechanismLocus::M03ExceptionalMelikyanBrown => "Melikyan / Skryabin / Brown",
            MechanismLocus::M04KaplanskyKawasumiBlock => "Kaplansky / Kawasumi / Block",
            MechanismLocus::M05AlternatingFormCore => "Alternating / Orthogonal Form Core",
            MechanismLocus::M06BgllsIndigenousDesup => "BGLLS Indigenous Desuperized",
            MechanismLocus::M07CarryDiagDeformation => "CarryDiag Semilinear Deformation",
            MechanismLocus::M08TypeIiiUnipotentJordan => "Type-III Unipotent-Jordan",
            MechanismLocus::M09WeilGaloisDescent => "Weil Restriction / Galois Descent",
            MechanismLocus::M10IndigenousSuperalgebra => "Indigenous Z_2 Lie Superalgebra",
            MechanismLocus::M11NonSimpleExtension => "Non-Simple / Extension Algebra",
            MechanismLocus::M12DeNovoEmpirical => "De-Novo Empirical Discovery",
        }
    }
}

/// Galois / Steinberg / Weil outer twist state encoded in Exon 2 (`bits 7..4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SteinbergTwist {
    /// `0000` (`AA`): Untwisted / split rational form (`psl_m`, split Chevalley, base Cartan).
    Split,
    /// `0001` (`AC`): Order-2 outer Steinberg twist (`^2 A_n = psu_m`, `^2 D_n`, `^2 E_6`).
    OuterSteinberg2,
    /// `0010` (`AG`): Order-3 trialitarian Steinberg twist (`^3 D_4`).
    Triality3,
    /// `0011` (`AT`): Characteristic-2 Ree / Suzuki endomorphism twist (`^2 B_2`, `^2 F_4`).
    ReeSuzuki,
    /// `0100` (`CA`): Pure scalar Weil restriction `R_{F_{2^r}/F_2}(g_0)`.
    WeilRestriction,
    /// `0101` (`CC`): Twisted Galois-Weil outer descent (`psu_m(F_{2^r})`, Stage 15B orbits).
    TwistedWeilDescent,
    /// `0110` (`CG`): Intrinsic odd-squaring desuperization twist (`F(g)` of `C2S`).
    IndigenousDesup,
}

impl SteinbergTwist {
    pub fn nibble(self) -> u16 {
        match self {
            SteinbergTwist::Split => 0b0000,
            SteinbergTwist::OuterSteinberg2 => 0b0001,
            SteinbergTwist::Triality3 => 0b0010,
            SteinbergTwist::ReeSuzuki => 0b0011,
            SteinbergTwist::WeilRestriction => 0b0100,
            SteinbergTwist::TwistedWeilDescent => 0b0101,
            SteinbergTwist::IndigenousDesup => 0b0110,
        }
    }

    pub fn from_nibble(v: u8) -> Result<Self, DnaError> {
        match v {
            0 => Ok(SteinbergTwist::Split),
            1 => Ok(SteinbergTwist::OuterSteinberg2),
            2 => Ok(SteinbergTwist::Triality3),
            3 => Ok(SteinbergTwist::ReeSuzuki),
            4 => Ok(SteinbergTwist::WeilRestriction),
            5 => Ok(SteinbergTwist::TwistedWeilDescent),
            6 => Ok(SteinbergTwist::IndigenousDesup),
            _ => Err(DnaError::InvalidBinaryCode("steinberg_twist", v as u32)),
        }
    }
}

/// Canonical quadratic Arf state encoded in Exon 6 (`bits 1..0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArfState {
    /// `00` (`A`): Zero / degenerate canonical degree-2 quadratic form (`minor2_rk == 0`).
    UndefinedZero,
    /// `01` (`C`): Non-degenerate split hyperbolic quadratic core (`Arf(Q) == 0`).
    HyperbolicArf0,
    /// `10` (`G`): Non-degenerate anisotropic-core elliptic form (`Arf(Q) == 1`).
    EllipticArf1,
    /// `11` (`T`): Defective radical quadratic core (`Q(rad B) != 0`, i.e., `!q2_rad0`).
    DefectiveRadical,
}

impl ArfState {
    pub fn two_bits(self) -> u16 {
        match self {
            ArfState::UndefinedZero => 0b00,
            ArfState::HyperbolicArf0 => 0b01,
            ArfState::EllipticArf1 => 0b10,
            ArfState::DefectiveRadical => 0b11,
        }
    }

    pub fn from_two_bits(v: u8) -> Result<Self, DnaError> {
        match v {
            0 => Ok(ArfState::UndefinedZero),
            1 => Ok(ArfState::HyperbolicArf0),
            2 => Ok(ArfState::EllipticArf1),
            3 => Ok(ArfState::DefectiveRadical),
            _ => Err(DnaError::InvalidBinaryCode("arf_state", v as u32)),
        }
    }
}

/// Borel-Tits root-space splitness state encoded in Exon 7 (`bits 15..14`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BorelTitsState {
    /// `00` (`A`): Non-Chevalley / vectorial / indigenous non-classical spectrum.
    NonClassical,
    /// `01` (`C`): Anisotropic / twisted Borel-Tits root system (`chev_split == false`, e.g., `psu_m`).
    AnisotropicTwisted,
    /// `10` (`G`): Quasi-split / mixed nilpotent and anisotropic root spaces.
    QuasiSplit,
    /// `11` (`T`): Split Chevalley Borel-Tits root system (`chev_split == true`, e.g., `psl_m`).
    ChevalleySplit,
}

impl BorelTitsState {
    pub fn two_bits(self) -> u16 {
        match self {
            BorelTitsState::NonClassical => 0b00,
            BorelTitsState::AnisotropicTwisted => 0b01,
            BorelTitsState::QuasiSplit => 0b10,
            BorelTitsState::ChevalleySplit => 0b11,
        }
    }

    pub fn from_two_bits(v: u8) -> Result<Self, DnaError> {
        match v {
            0 => Ok(BorelTitsState::NonClassical),
            1 => Ok(BorelTitsState::AnisotropicTwisted),
            2 => Ok(BorelTitsState::QuasiSplit),
            3 => Ok(BorelTitsState::ChevalleySplit),
            _ => Err(DnaError::InvalidBinaryCode("borel_tits_state", v as u32)),
        }
    }
}

/// Error variants for `C2DNA` encoding, packing, and query operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DnaError {
    ZeroDimension,
    InvalidSuperGrading { d: u32, d0: u32, d1: u32 },
    InvalidBaseByte { index: usize, byte: u8 },
    InvalidAccessionFormat(String),
    InvalidBinaryCode(&'static str, u32),
}

impl fmt::Display for DnaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DnaError::ZeroDimension => write!(f, "dimension d must be >= 1"),
            DnaError::InvalidSuperGrading { d, d0, d1 } => write!(
                f,
                "invalid Z_2 super-grading: d={} != d0({}) + d1({})",
                d, d0, d1
            ),
            DnaError::InvalidBaseByte { index, byte } => write!(
                f,
                "invalid nucleotide byte 0x{:02X} at base index {}",
                byte, index
            ),
            DnaError::InvalidAccessionFormat(msg) => {
                write!(f, "invalid C2DNA accession string: {}", msg)
            }
            DnaError::InvalidBinaryCode(field, val) => {
                write!(f, "invalid binary code {} for field {}", val, field)
            }
        }
    }
}

/// Complete, strictly basis-invariant structural profile input to `encode_lie_dna`.
///
/// Every field represents an isomorphism invariant of the Lie algebra or
/// `Z_2`-graded Lie superalgebra over `GF(2)` (never basis ordering or labels).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LieInvariantProfile {
    /// Ordinary (`C2L`) vs `Z_2`-graded superalgebra (`C2S`).
    pub kingdom: LieKingdom,
    /// Total vector-space dimension `d >= 1` over `GF(2)`.
    pub d: u32,
    /// Even-sector dimension `d_0` (`d_0 == d` for ordinary Lie algebras).
    pub d0: u32,
    /// Odd-sector dimension `d_1` (`d_1 == 0` for ordinary Lie algebras, `d_0 + d_1 == d`).
    pub d1: u32,
    /// Simplicity flag (`true` iff `center_dim == 0`, `derived_dim == d`, and no proper spun ideal).
    pub is_simple: bool,
    /// Dimension of center `Z(g)`.
    pub center_dim: u32,
    /// Dimension of derived subalgebra `[g, g]`.
    pub derived_dim: u32,
    /// Centroid ploidy `r = dim_{GF(2)} Gamma(g)`.
    pub centroid_dim: u32,
    /// Frobenius / Galois orbit cardinality (`1` for `GF(2)`-rational base structures).
    pub galois_orbit_order: u32,
    /// Split vs outer Steinberg / Weil / desuperization twist tag.
    pub steinberg_twist: SteinbergTwist,
    /// Optional mechanism override; if `None`, inferred deterministically from invariants.
    pub mechanism_hint: Option<MechanismLocus>,
    /// Full derivation algebra dimension `dim Der(g)`.
    pub der_dim: u32,
    /// `[2]`-closure (restricted p-envelope) dimension `dim g_{[2]}` inside `Der(g)`.
    pub cl2_dim: u32,
    /// 8-step Frobenius semilinear squaring cascade `frob8` (image/operator rank profile).
    pub frob8: [u32; 8],
    /// 8-entry Weisfeiler maximal-subalgebra filtration profile `wp8`.
    pub wp8: [u32; 8],
    ///Rank of symmetric/alternating Killing trace form `Tr(ad x ad y)` over `GF(2)`.
    pub kill_rk: u32,
    /// Rank of polarized degree-2 characteristic polynomial quadratic form `Q_2`.
    pub minor2_rk: u32,
    /// `true` iff `Q_2` vanishes identically on `rad(B_2)`.
    pub q2_rad0: bool,
    /// Rank of polarized degree-4 characteristic polynomial invariant `Q_4`.
    pub e4_rk: u32,
    /// Canonical quadratic Arf state `Arf(Q)`.
    pub arf_state: ArfState,
    /// Borel-Tits root-space splitness tag (`chev_split`).
    pub borel_tits: BorelTitsState,
    /// Maximal `GF(2)`-split toral rank (`0..=d`).
    pub toral_rank: u32,
    /// Generic minimal positive adjoint nullity / Engel corank (`0..=d`).
    pub engel_min_corank: u32,
    /// 8-step lower central / derived / Engel series dimension profile `series8`.
    pub series8: [u32; 8],
}

impl LieInvariantProfile {
    /// Validates internal dimension consistency before DNA synthesis.
    pub fn validate(&self) -> Result<(), DnaError> {
        if self.d == 0 {
            return Err(DnaError::ZeroDimension);
        }
        match self.kingdom {
            LieKingdom::OrdinaryLie => {
                if self.d0 != self.d || self.d1 != 0 {
                    return Err(DnaError::InvalidSuperGrading {
                        d: self.d,
                        d0: self.d0,
                        d1: self.d1,
                    });
                }
            }
            LieKingdom::SuperLie => {
                if self.d1 == 0 || self.d0.saturating_add(self.d1) != self.d {
                    return Err(DnaError::InvalidSuperGrading {
                        d: self.d,
                        d0: self.d0,
                        d1: self.d1,
                    });
                }
            }
        }
        Ok(())
    }

    /// Deterministically resolves the Mechanism Locus `M01`..`M12` from purely
    /// basis-invariant structural properties when `mechanism_hint` is `None`.
    pub fn resolved_mechanism_locus(&self) -> MechanismLocus {
        if let Some(m) = self.mechanism_hint {
            return m;
        }
        if !self.is_simple || self.center_dim > 0 || self.derived_dim < self.d {
            return MechanismLocus::M11NonSimpleExtension;
        }
        if self.kingdom == LieKingdom::SuperLie {
            return MechanismLocus::M10IndigenousSuperalgebra;
        }
        if self.centroid_dim > 1
            && (self.steinberg_twist == SteinbergTwist::WeilRestriction
                || self.steinberg_twist == SteinbergTwist::TwistedWeilDescent)
        {
            return MechanismLocus::M09WeilGaloisDescent;
        }
        if self.steinberg_twist == SteinbergTwist::IndigenousDesup {
            return MechanismLocus::M06BgllsIndigenousDesup;
        }
        let is_restricted = self.cl2_dim == self.d;
        let out_der = self.der_dim.saturating_sub(self.d);
        let wp_depth = self.wp8.iter().filter(|&&v| v > 0).count();
        let frob_drops = self.frob8[0] > self.frob8[7];

        // CarryDiag deformations exhibit non-constant Frobenius semilinear drops with multi-layer filtration.
        if frob_drops && wp_depth >= 2 {
            return MechanismLocus::M07CarryDiagDeformation;
        }
        // Non-restricted simple algebras with Weisfeiler filtration or odd-squaring excess:
        if !is_restricted {
            if wp_depth >= 2 && out_der <= 8 {
                return MechanismLocus::M06BgllsIndigenousDesup;
            }
            if wp_depth >= 3 {
                return MechanismLocus::M02CartanVectorial;
            }
            if (self.d + 1).is_power_of_two() {
                return MechanismLocus::M08TypeIiiUnipotentJordan;
            }
            return MechanismLocus::M03ExceptionalMelikyanBrown;
        }
        // Restricted simple algebras (`2Cl == d`):
        if self.arf_state == ArfState::HyperbolicArf0 || self.arf_state == ArfState::EllipticArf1 {
            return MechanismLocus::M05AlternatingFormCore;
        }
        if (self.d + 2).is_power_of_two() && out_der > 0 && self.e4_rk == 0 {
            return MechanismLocus::M04KaplanskyKawasumiBlock;
        }
        if self.borel_tits == BorelTitsState::ChevalleySplit
            || self.borel_tits == BorelTitsState::AnisotropicTwisted
            || self.borel_tits == BorelTitsState::QuasiSplit
        {
            return MechanismLocus::M01ClassicalChevalleySteinberg;
        }
        MechanismLocus::M12DeNovoEmpirical
    }
}

/// Encoded Characteristic-2 Lie Algebra DNA Marker (`C2DNA`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LieDnaMarker {
    /// Kingdom (`C2L` vs `C2S`).
    pub kingdom: LieKingdom,
    /// Total dimension `d`.
    pub d: u32,
    /// Even dimension `d_0`.
    pub d0: u32,
    /// Odd dimension `d_1`.
    pub d1: u32,
    /// Centroid ploidy `r = dim Gamma(g)`.
    pub centroid_dim: u32,
    /// Resolved mechanism locus `M01`..`M12`.
    pub mechanism: MechanismLocus,
    /// Full derivation dimension `dim Der(g)`.
    pub der_dim: u32,
    /// `[2]`-closure dimension `dim g_{[2]}`.
    pub cl2_dim: u32,
    /// Outer derivation envelope delta `OutDer = Der - d`.
    pub out_der_delta: u32,
    /// `[2]`-closure envelope excess `2Cl - d`.
    pub cl2_excess_delta: u32,
    /// Eight 16-bit functional exon words (`Exon 1`..`Exon 8`).
    pub exon_words: [u16; 8],
    /// Unpacked 64-base ASCII sequence (`'A' | 'C' | 'G' | 'T'`).
    pub dna_sequence_64: [u8; 64],
    /// Compact 2-bits/base binary sequence (`16` bytes = `128` bits).
    pub dna_packed_128: [u8; 16],
    /// Full 64-bit FNV-1a + SplitMix64 basis-invariant isomorphism hash.
    pub dna_hash64: u64,
    /// Human-scannable canonical accession tag (`C2L-D0014-G1-M06-T020.017-ACGT...-<HEX8>`).
    pub dna_accession: String,
}

impl LieDnaMarker {
    /// Returns the 64-base codon sequence as an `&str` (guaranteed pure 7-bit ASCII).
    pub fn sequence_str(&self) -> &str {
        // Safe without `unsafe`: verified ASCII nucleotides in `'A'|'C'|'G'|'T'`.
        std::str::from_utf8(&self.dna_sequence_64).unwrap_or("")
    }

    /// Returns `(Der - d, 2Cl - d)` envelope deltas.
    pub fn envelope_deltas(&self) -> (u32, u32) {
        (self.out_der_delta, self.cl2_excess_delta)
    }

    /// Returns the 8-base slice (`&str`) for 1-indexed `exon_idx` in `1..=8`.
    pub fn exon_str(&self, exon_idx_1based: usize) -> &str {
        if !(1..=8).contains(&exon_idx_1based) {
            return "";
        }
        let start = (exon_idx_1based - 1) * 8;
        std::str::from_utf8(&self.dna_sequence_64[start..start + 8]).unwrap_or("")
    }

    /// Formats the 64-base sequence with `.` exon boundaries (`8 x 8` bases) for CLI display.
    pub fn formatted_exons(&self) -> String {
        let mut out = String::with_capacity(71);
        for e in 1..=8 {
            if e > 1 {
                out.push('.');
            }
            out.push_str(self.exon_str(e));
        }
        out
    }

    /// Compact summary tag (`C2L-D0014-G1-M06-T020.017-<EXON1>-<HEX8>`) for narrow CLI tables.
    pub fn short_accession(&self) -> String {
        let hex8 = fold_hash64_to_u32(self.dna_hash64);
        let dim_part = format_dimension_locus(self.kingdom, self.d, self.d0, self.d1);
        format!(
            "{}-{}-G{}-{}-T{:03}.{:03}-{}-{:08X}",
            self.kingdom.prefix_code(),
            dim_part,
            self.centroid_dim,
            self.mechanism.short_tag(),
            self.der_dim,
            self.cl2_dim,
            self.exon_str(1),
            hex8
        )
    }

    /// Exports a standard bioinformatics FASTA record for sequence alignment / Web Studio export.
    pub fn to_fasta_record(&self, algebra_name: &str) -> String {
        format!(
            ">{} | name={} | deltas=({}, {})\n{}\n",
            self.dna_accession,
            sanitize_ascii_token(algebra_name),
            self.out_der_delta,
            self.cl2_excess_delta,
            self.sequence_str()
        )
    }

    /// Fast wildcard query matcher against `dna_accession`, `short_accession`, and exon-dotted tags
    /// (e.g., `matches_dna_query("C2L-D0014-*")` or `matches_dna_query("C2S-D0030(14|16)-*")`).
    pub fn matches_dna_query(&self, pattern: &str) -> bool {
        let pat = pattern.trim();
        if pat.is_empty() {
            return true;
        }
        if wildcard_glob_match_ascii(pat.as_bytes(), self.dna_accession.as_bytes()) {
            return true;
        }
        let short = self.short_accession();
        if wildcard_glob_match_ascii(pat.as_bytes(), short.as_bytes()) {
            return true;
        }
        let hex8 = fold_hash64_to_u32(self.dna_hash64);
        let dim_part = format_dimension_locus(self.kingdom, self.d, self.d0, self.d1);
        let delta_tag = format!(
            "{}-{}-G{}-{}-D{:03}.{:03}-{}-{:08X}",
            self.kingdom.prefix_code(),
            dim_part,
            self.centroid_dim,
            self.mechanism.short_tag(),
            self.out_der_delta,
            self.cl2_excess_delta,
            self.sequence_str(),
            hex8
        );
        wildcard_glob_match_ascii(pat.as_bytes(), delta_tag.as_bytes())
    }

    /// Matches a nucleotide codon motif against `dna_sequence_64` (`matches_codon_motif("ATG***...")`).
    ///
    /// Supported syntax:
    /// - Exact nucleotides: `A`, `C`, `G`, `T` (case-insensitive)
    /// - Single-base wildcards: `*`, `?`, `N`
    /// - IUPAC ambiguity codes: `R` (`A|G`), `Y` (`C|T`), `S` (`G|C`), `W` (`A|T`),
    ///   `K` (`G|T`), `M` (`A|C`), `B` (`C|G|T`), `D` (`A|G|T`), `H` (`A|C|T`), `V` (`A|C|G`)
    /// - Trailing `"..."`: prefix anchor (matches remaining bases up to 64 unconditionally)
    /// - Visual separators `-`, `.`, `_`, ` `, `|` inside motifs are ignored.
    /// - Prefix `[E2]`..`[E8]` (optional): anchors the motif at the start of Exon 2..8!
    pub fn matches_codon_motif(&self, raw_motif: &str) -> bool {
        let mut s = raw_motif.trim();
        if s.is_empty() {
            return true;
        }
        let mut start_pos: usize = 0;
        if s.len() >= 4 && s.as_bytes()[0] == b'[' && (s.as_bytes()[1] == b'E' || s.as_bytes()[1] == b'e') && s.as_bytes()[3] == b']' {
            let d_ch = s.as_bytes()[2];
            if (b'1'..=b'8').contains(&d_ch) {
                start_pos = ((d_ch - b'1') as usize) * 8;
                s = &s[4..];
            }
        }
        let has_ellipsis = s.ends_with("...");
        if has_ellipsis {
            s = &s[..s.len() - 3];
        }
        let mut cleaned: Vec<u8> = Vec::with_capacity(64);
        for &b in s.as_bytes() {
            if b == b'-' || b == b'.' || b == b'_' || b == b' ' || b == b'|' {
                continue;
            }
            cleaned.push(b.to_ascii_uppercase());
        }
        if cleaned.is_empty() {
            return true;
        }
        if start_pos + cleaned.len() > 64 {
            return false;
        }
        if !has_ellipsis && start_pos == 0 && cleaned.len() < 64 {
            // If shorter than 64 without trailing "...", check anchored prefix first,
            // and if motif contains no '*' check sliding codon-aligned (step 2 or 1) window?
            // Wait: keep strictly deterministic: anchored prefix match if length <= 64
            // when trailing '...' is omitted ONLY if length == 64; otherwise slide across 0..=64-len!
            let max_offset = 64 - cleaned.len();
            for offset in 0..=max_offset {
                if slice_matches_iupac(&cleaned, &self.dna_sequence_64[offset..offset + cleaned.len()]) {
                    return true;
                }
            }
            return false;
        }
        slice_matches_iupac(
            &cleaned,
            &self.dna_sequence_64[start_pos..start_pos + cleaned.len()],
        )
    }
}

/// Canonical names of the 8 functional `C2DNA` exons (`1..=8`).
pub const EXON_FUNCTIONAL_NAMES: [&str; 8] = [
    "Exon 1: Dimension & Parity Motif",
    "Exon 2: Centroid & Galois/Steinberg Twist",
    "Exon 3: Derivation & [2]-Closure Envelope",
    "Exon 4: Frobenius Semilinear Cascade (frob8)",
    "Exon 5: Weisfeiler Filtration Motif (wp8)",
    "Exon 6: Subalgebra & Polynomial Identity (Kill/Minor2/E4/Arf)",
    "Exon 7: Borel-Tits Toral & Adjoint Spectrum",
    "Exon 8: Canonical Polymorphic Checksum Allele",
];

/// Single-nucleotide polymorphism (SNP) mutation entry between two `LieDnaMarker` sequences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseMutation {
    /// 0-indexed base position (`0..64`).
    pub base_index: u8,
    /// 1-indexed functional exon (`1..=8`).
    pub exon_1based: u8,
    /// 0-indexed 2-base codon inside the exon (`0..4`).
    pub codon_in_exon: u8,
    /// Nucleotide in reference marker `a` (`'A'|'C'|'G'|'T'`).
    pub ref_base: char,
    /// Nucleotide in query marker `b` (`'A'|'C'|'G'|'T'`).
    pub alt_base: char,
    /// Human-readable locus description of the mutated sub-feature.
    pub locus_label: &'static str,
}

/// Complete exon-by-exon bioinformatics alignment report between two `LieDnaMarker`s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DnaAlignmentReport {
    /// Exact integer matching bases across all 8 exons (`0..=64`).
    pub similarity_score_64: u8,
    /// Exact integer matching bases across the 7 structural coding exons Exons 1..7 (`0..=56`).
    pub structural_score_56: u8,
    /// Exact base identity count (`0..=8`) per exon (`index 0..7` = Exon 1..8).
    pub exon_scores: [u8; 8],
    /// 1-indexed exons (`1..=8`) with at least one base mutation (`exon_scores[e] < 8`).
    pub mutated_exons: Vec<u8>,
    /// 1-indexed structural exons (`1..=7`) with at least one base mutation.
    pub mutated_structural_exons: Vec<u8>,
    /// 1-indexed structural exons (`1..=7`) that are `8/8` conserved.
    pub conserved_structural_exons: Vec<u8>,
    /// `true` iff both `dna_packed_128` AND `dna_hash64` match identically.
    pub exact_isomorphism_allele_match: bool,
    /// Pinpointed single-nucleotide mutations across `0..64`.
    pub mutations: Vec<BaseMutation>,
    /// Pure 7-bit ASCII BLAST-style alignment bar (`|` match, `.` mutation, grouped by exon).
    pub ascii_alignment_bar: String,
}

impl DnaAlignmentReport {
    /// Renders a multi-line pure 7-bit ASCII BLAST alignment block for CLI & audit logs.
    pub fn render_ascii_blast(&self, a: &LieDnaMarker, b: &LieDnaMarker) -> String {
        let mut out = String::with_capacity(512);
        out.push_str(&format!("Ref: {}\n", a.dna_accession));
        out.push_str(&format!("Qry: {}\n", b.dna_accession));
        out.push_str(&format!("SeqA: {}\n", a.formatted_exons()));
        out.push_str(&format!("      {}\n", self.ascii_alignment_bar));
        out.push_str(&format!("SeqB: {}\n", b.formatted_exons()));
        out.push_str(&format!(
            "Score: {}/64 total bases ({}/56 coding bases across Exons 1..7) | Exact Allele Match: {}\n",
            self.similarity_score_64, self.structural_score_56, self.exact_isomorphism_allele_match
        ));
        out.push_str(&format!(
            "Conserved Structural Exons: {:?} | Mutated Structural Exons: {:?}\n",
            self.conserved_structural_exons, self.mutated_structural_exons
        ));
        for m in &self.mutations {
            if m.exon_1based <= 7 {
                out.push_str(&format!(
                    "  SNP pos {:02} (Exon {}, codon {}): {} -> {} [{}]\n",
                    m.base_index, m.exon_1based, m.codon_in_exon, m.ref_base, m.alt_base, m.locus_label
                ));
            }
        }
        out
    }
}

/// Converts a 2-bit code (`0..=3`) to its canonical ASCII nucleotide byte (`00='A', 01='C', 10='G', 11='T'`).
#[inline]
pub fn two_bits_to_base(bits: u8) -> u8 {
    match bits & 0b11 {
        0b00 => b'A',
        0b01 => b'C',
        0b10 => b'G',
        _ => b'T',
    }
}

/// Converts an ASCII nucleotide byte (`'A'|'C'|'G'|'T'`, case-insensitive) to its 2-bit integer (`0..=3`).
#[inline]
pub fn base_to_two_bits(index: usize, base: u8) -> Result<u8, DnaError> {
    match base {
        b'A' | b'a' => Ok(0b00),
        b'C' | b'c' => Ok(0b01),
        b'G' | b'g' => Ok(0b10),
        b'T' | b't' => Ok(0b11),
        _ => Err(DnaError::InvalidBaseByte { index, byte: base }),
    }
}

/// Packs a 64-base ASCII sequence (`[u8; 64]`) into 16 compact bytes (`[u8; 16]`, 2 bits/base, MSB-first).
pub fn pack_dna_sequence_64(seq: &[u8; 64]) -> Result<[u8; 16], DnaError> {
    let mut packed = [0u8; 16];
    for byte_idx in 0..16 {
        let b0 = base_to_two_bits(byte_idx * 4, seq[byte_idx * 4])?;
        let b1 = base_to_two_bits(byte_idx * 4 + 1, seq[byte_idx * 4 + 1])?;
        let b2 = base_to_two_bits(byte_idx * 4 + 2, seq[byte_idx * 4 + 2])?;
        let b3 = base_to_two_bits(byte_idx * 4 + 3, seq[byte_idx * 4 + 3])?;
        packed[byte_idx] = (b0 << 6) | (b1 << 4) | (b2 << 2) | b3;
    }
    Ok(packed)
}

/// Unpacks 16 compact bytes (`[u8; 16]`) into the 64-base ASCII sequence (`[u8; 64]`).
pub fn unpack_dna_packed_128(packed: &[u8; 16]) -> [u8; 64] {
    let mut seq = [b'A'; 64];
    for byte_idx in 0..16 {
        let v = packed[byte_idx];
        seq[byte_idx * 4] = two_bits_to_base((v >> 6) & 0b11);
        seq[byte_idx * 4 + 1] = two_bits_to_base((v >> 4) & 0b11);
        seq[byte_idx * 4 + 2] = two_bits_to_base((v >> 2) & 0b11);
        seq[byte_idx * 4 + 3] = two_bits_to_base(v & 0b11);
    }
    seq
}

/// Encodes a basis-invariant `LieInvariantProfile` into its canonical `LieDnaMarker`.
pub fn encode_lie_dna(profile: &LieInvariantProfile) -> Result<LieDnaMarker, DnaError> {
    profile.validate()?;

    let d = profile.d;
    let mechanism = profile.resolved_mechanism_locus();
    let out_der_delta = profile.der_dim.saturating_sub(d);
    let cl2_excess_delta = profile.cl2_dim.saturating_sub(d);

    let exon1 = encode_exon1_dimension_parity(profile);
    let exon2 = encode_exon2_centroid_galois(profile);
    let exon3 = encode_exon3_envelope(d, profile.der_dim, profile.cl2_dim);
    let exon4 = encode_exon4_frob8(d, &profile.frob8);
    let exon5 = encode_exon5_wp8(d, profile.centroid_dim, &profile.wp8);
    let exon6 = encode_exon6_polynomial_identities(
        d,
        profile.kill_rk,
        profile.minor2_rk,
        profile.q2_rad0,
        profile.e4_rk,
        profile.arf_state,
    );
    let exon7 = encode_exon7_toral_spectrum(
        d,
        profile.borel_tits,
        profile.toral_rank,
        profile.engel_min_corank,
        &profile.series8,
    );

    let pre_exons = [exon1, exon2, exon3, exon4, exon5, exon6, exon7];
    let (dna_hash64, exon8) = compute_canonical_invariant_hashes(profile, mechanism, &pre_exons);
    let exon_words = [exon1, exon2, exon3, exon4, exon5, exon6, exon7, exon8];

    let mut dna_packed_128 = [0u8; 16];
    for (idx, &w) in exon_words.iter().enumerate() {
        dna_packed_128[2 * idx] = (w >> 8) as u8;
        dna_packed_128[2 * idx + 1] = (w & 0xFF) as u8;
    }
    let dna_sequence_64 = unpack_dna_packed_128(&dna_packed_128);
    let seq_str = std::str::from_utf8(&dna_sequence_64).unwrap_or("");
    let dim_part = format_dimension_locus(profile.kingdom, d, profile.d0, profile.d1);
    let hex8 = fold_hash64_to_u32(dna_hash64);

    let dna_accession = format!(
        "{}-{}-G{}-{}-T{:03}.{:03}-{}-{:08X}",
        profile.kingdom.prefix_code(),
        dim_part,
        profile.centroid_dim,
        mechanism.short_tag(),
        profile.der_dim,
        profile.cl2_dim,
        seq_str,
        hex8
    );

    Ok(LieDnaMarker {
        kingdom: profile.kingdom,
        d,
        d0: profile.d0,
        d1: profile.d1,
        centroid_dim: profile.centroid_dim,
        mechanism,
        der_dim: profile.der_dim,
        cl2_dim: profile.cl2_dim,
        out_der_delta,
        cl2_excess_delta,
        exon_words,
        dna_sequence_64,
        dna_packed_128,
        dna_hash64,
        dna_accession,
    })
}

/// Computes an exact exon-by-exon bioinformatics alignment between two `LieDnaMarker`s.
pub fn dna_exon_alignment(a: &LieDnaMarker, b: &LieDnaMarker) -> DnaAlignmentReport {
    let mut exon_scores = [0u8; 8];
    let mut similarity_score_64: u8 = 0;
    let mut structural_score_56: u8 = 0;
    let mut mutated_exons = Vec::new();
    let mut mutated_structural_exons = Vec::new();
    let mut conserved_structural_exons = Vec::new();
    let mut mutations = Vec::new();
    let mut ascii_alignment_bar = String::with_capacity(71);

    for exon_idx in 0..8usize {
        if exon_idx > 0 {
            ascii_alignment_bar.push(' ');
        }
        let mut ex_matches: u8 = 0;
        for pos_in_exon in 0..8usize {
            let base_pos = exon_idx * 8 + pos_in_exon;
            let ba = a.dna_sequence_64[base_pos];
            let bb = b.dna_sequence_64[base_pos];
            if ba == bb {
                ex_matches += 1;
                ascii_alignment_bar.push('|');
            } else {
                ascii_alignment_bar.push('.');
                mutations.push(BaseMutation {
                    base_index: base_pos as u8,
                    exon_1based: (exon_idx + 1) as u8,
                    codon_in_exon: (pos_in_exon / 2) as u8,
                    ref_base: ba as char,
                    alt_base: bb as char,
                    locus_label: pinpoint_sub_exon_locus(exon_idx + 1, pos_in_exon),
                });
            }
        }
        exon_scores[exon_idx] = ex_matches;
        similarity_score_64 += ex_matches;
        let exon_1b = (exon_idx + 1) as u8;
        if exon_idx < 7 {
            structural_score_56 += ex_matches;
            if ex_matches == 8 {
                conserved_structural_exons.push(exon_1b);
            } else {
                mutated_structural_exons.push(exon_1b);
            }
        }
        if ex_matches < 8 {
            mutated_exons.push(exon_1b);
        }
    }

    let exact_isomorphism_allele_match =
        a.dna_packed_128 == b.dna_packed_128 && a.dna_hash64 == b.dna_hash64;

    DnaAlignmentReport {
        similarity_score_64,
        structural_score_56,
        exon_scores,
        mutated_exons,
        mutated_structural_exons,
        conserved_structural_exons,
        exact_isomorphism_allele_match,
        mutations,
        ascii_alignment_bar,
    }
}

/// Standalone convenience wrapper for wildcard accession query matching.
pub fn matches_dna_query(marker: &LieDnaMarker, query: &str) -> bool {
    marker.matches_dna_query(query)
}

/// Standalone convenience wrapper for codon motif matching.
pub fn matches_codon_motif(marker: &LieDnaMarker, motif: &str) -> bool {
    marker.matches_codon_motif(motif)
}

// ============================================================================
// Internal Deterministic Integer Encoders for Exons 1..8 (Zero Floats!)
// ============================================================================

#[inline]
fn integer_ratio_scaled(numer: u32, denom: u32, max_scale: u64) -> u16 {
    if denom == 0 {
        return 0;
    }
    let clamped = numer.min(denom) as u64;
    ((clamped * max_scale) / (denom as u64)).min(max_scale) as u16
}

#[inline]
fn compress_delta_7bit(delta: u32) -> u16 {
    if delta < 64 {
        delta as u16
    } else {
        let high = ((delta - 64).min(4032)) >> 6;
        (64 + high).min(127) as u16
    }
}

/// Exon 1 (`bits 15..0`): Dimension & Parity Motif
/// - `bits 15..12`: `floor(log2(d))` clamped to `0..15`
/// - `bits 11..9` : `d mod 8`
/// - `bit  8`     : `1` iff `d+1` or `d+2` is a power of two (Mersenne / Chevalley-core parity)
/// - `bits 7..6`  : `(popcount(d+1).min(4) - 1)` in `0..=3`
/// - `bits 5..4`  : `(popcount(d+2).min(4) - 1)` in `0..=3`
/// - `bits 3..0`  : `0000` for ordinary `C2L`; `(1 << 3) | ((7 * d_1) / d)` for super `C2S`
fn encode_exon1_dimension_parity(p: &LieInvariantProfile) -> u16 {
    let d = p.d.max(1);
    let log2_scale = (31u32.saturating_sub(d.leading_zeros())).min(15) as u16;
    let mod8 = (d & 7) as u16;
    let d_plus_1 = (d as u64) + 1;
    let d_plus_2 = (d as u64) + 2;
    let mersenne_core = u16::from(d_plus_1.is_power_of_two() || d_plus_2.is_power_of_two());
    let pop1 = (d_plus_1.count_ones().clamp(1, 4) - 1) as u16;
    let pop2 = (d_plus_2.count_ones().clamp(1, 4) - 1) as u16;
    let super_nibble = match p.kingdom {
        LieKingdom::OrdinaryLie => 0u16,
        LieKingdom::SuperLie => 0b1000u16 | integer_ratio_scaled(p.d1, d, 7),
    };
    (log2_scale << 12)
        | (mod8 << 9)
        | (mersenne_core << 8)
        | (pop1 << 6)
        | (pop2 << 4)
        | super_nibble
}

/// Exon 2 (`bits 15..0`): Centroid & Galois / Steinberg Twist Codons
/// - `bits 15..12`: centroid dimension `r = dim Gamma(g)` clamped to `0..15`
/// - `bits 11..8` : Frobenius / Galois orbit order clamped to `0..15`
/// - `bits 7..4`  : `SteinbergTwist` codon (`0000` Split, `0001` OuterSteinberg2, ...)
/// - `bits 3..0`  : `(is_centerless << 3) | (is_perfect << 2) | (r_parity_code)`
fn encode_exon2_centroid_galois(p: &LieInvariantProfile) -> u16 {
    let r = p.centroid_dim.min(15) as u16;
    let orb = p.galois_orbit_order.min(15) as u16;
    let twist = p.steinberg_twist.nibble();
    let centerless = u16::from(p.center_dim == 0);
    let perfect = u16::from(p.derived_dim == p.d);
    let r_code = match p.centroid_dim {
        0 | 1 => 0u16,
        x if x.is_power_of_two() => 1u16,
        x if x % 2 == 1 => 2u16,
        _ => 3u16,
    };
    let tail = (centerless << 3) | (perfect << 2) | r_code;
    (r << 12) | (orb << 8) | (twist << 4) | tail
}

/// Exon 3 (`bits 15..0`): Derivation & Cohomology Envelope
/// - `bit 15`    : `is_restricted` (`2Cl == d`)
/// - `bit 14`    : `inner_derivations_only` (`Der == d`)
/// - `bits 13..7`: compressed exact `OutDer = Der - d` (`0..127`, lossless for `0..=63`)
/// - `bits 6..0` : compressed exact `2Cl - d` (`0..127`, lossless for `0..=63`)
fn encode_exon3_envelope(d: u32, der_dim: u32, cl2_dim: u32) -> u16 {
    let out_der = der_dim.saturating_sub(d);
    let cl2_excess = cl2_dim.saturating_sub(d);
    let restricted = u16::from(cl2_dim == d);
    let strictly_inner = u16::from(out_der == 0);
    (restricted << 15)
        | (strictly_inner << 14)
        | (compress_delta_7bit(out_der) << 7)
        | compress_delta_7bit(cl2_excess)
}

/// Exon 4 (`bits 15..0`): Frobenius Semilinear Cascade (`frob8`)
/// - `bits 15..13`: stabilization step `0..=7` (first index `s` with `frob8[s] == frob8[7]`)
/// - `bit 12`     : terminal p-nilpotency flag (`1` iff `frob8[7] == 0`)
/// - `bits 11..9` : normalized step-0 octile `(7 * frob8[0]) / d`
/// - `bits 8..6`  : normalized step-1 octile `(7 * frob8[1]) / d`
/// - `bits 5..3`  : normalized step-2 octile `(7 * frob8[2]) / d`
/// - `bits 2..0`  : normalized terminal step-7 octile `(7 * frob8[7]) / d`
fn encode_exon4_frob8(d: u32, frob8: &[u32; 8]) -> u16 {
    let term = frob8[7];
    let mut stab: u16 = 7;
    for (idx, &v) in frob8.iter().enumerate() {
        if v == term {
            stab = idx as u16;
            break;
        }
    }
    let term_zero = u16::from(term == 0);
    let o0 = integer_ratio_scaled(frob8[0], d, 7);
    let o1 = integer_ratio_scaled(frob8[1], d, 7);
    let o2 = integer_ratio_scaled(frob8[2], d, 7);
    let o7 = integer_ratio_scaled(frob8[7], d, 7);
    (stab << 13) | (term_zero << 12) | (o0 << 9) | (o1 << 6) | (o2 << 3) | o7
}

/// Exon 5 (`bits 15..0`): Weisfeiler Filtration (`wp8`) Motif
/// - `bits 15..13`: Weisfeiler filtration depth `(nonzero_count - 1)` in `0..=7`
/// - `bit 12`     : contact-top flag (`1` iff depth >= 2 and deepest nonzero layer == 1 or centroid_dim)
/// - `bits 11..8` : primary frame contraction ratio `(15 * wp8[0]) / d`
/// - `bits 7..4`  : first Weisfeiler layer ratio `(15 * wp8[1]) / d`
/// - `bits 3..0`  : deep filtration tail ratio `(15 * sum(wp8[2..8])) / d`
fn encode_exon5_wp8(d: u32, centroid_dim: u32, wp8: &[u32; 8]) -> u16 {
    let mut nz_count: usize = 0;
    let mut last_nz: u32 = 0;
    for &v in wp8.iter() {
        if v > 0 {
            nz_count += 1;
            last_nz = v;
        }
    }
    let depth_code = nz_count.saturating_sub(1).min(7) as u16;
    let c_target = centroid_dim.max(1);
    let contact_flag = u16::from(nz_count >= 2 && (last_nz == 1 || last_nz == c_target));
    let r0 = integer_ratio_scaled(wp8[0], d, 15);
    let r1 = integer_ratio_scaled(wp8[1], d, 15);
    let mut tail_sum: u32 = 0;
    for &v in &wp8[2..] {
        tail_sum = tail_sum.saturating_add(v);
    }
    let r_tail = integer_ratio_scaled(tail_sum, d, 15);
    (depth_code << 13) | (contact_flag << 12) | (r0 << 8) | (r1 << 4) | r_tail
}

/// Exon 6 (`bits 15..0`): Subalgebra & Polynomial Identity Exon
/// - `bit 15`     : `kill_rk > 0`
/// - `bits 14..12`: Killing rank octile `(7 * kill_rk) / d`
/// - `bit 11`     : `minor2_rk > 0`
/// - `bits 10..8` : Minor-2 rank octile `(7 * minor2_rk) / d`
/// - `bit 7`      : `q2_rad0` (`1` iff `Q_2` vanishes on `rad(B_2)`)
/// - `bits 6..5`  : Radical corank code of `minor2_rk`
/// - `bit 4`      : `e4_rk > 0`
/// - `bits 3..2`  : Degree-4 invariant rank quartile `(3 * e4_rk) / d`
/// - `bits 1..0`  : `ArfState` (`00=Undef`, `01=Arf0`, `10=Arf1`, `11=Defective`)
fn encode_exon6_polynomial_identities(
    d: u32,
    kill_rk: u32,
    minor2_rk: u32,
    q2_rad0: bool,
    e4_rk: u32,
    arf_state: ArfState,
) -> u16 {
    let kill_nz = u16::from(kill_rk > 0);
    let kill_oct = integer_ratio_scaled(kill_rk, d, 7);
    let m2_nz = u16::from(minor2_rk > 0);
    let m2_oct = integer_ratio_scaled(minor2_rk, d, 7);
    let q2_clean = u16::from(q2_rad0);
    let rad_dim = d.saturating_sub(minor2_rk);
    let rad_code: u16 = if rad_dim == 0 {
        0
    } else if rad_dim == 1 {
        1
    } else if rad_dim == d {
        3
    } else {
        2
    };
    let e4_nz = u16::from(e4_rk > 0);
    let e4_quart = integer_ratio_scaled(e4_rk, d, 3);
    let arf_bits = arf_state.two_bits();
    (kill_nz << 15)
        | (kill_oct << 12)
        | (m2_nz << 11)
        | (m2_oct << 8)
        | (q2_clean << 7)
        | (rad_code << 5)
        | (e4_nz << 4)
        | (e4_quart << 2)
        | arf_bits
}

/// Exon 7 (`bits 15..0`): Toral & Adjoint Spectrum Exon
/// - `bits 15..14`: `BorelTitsState` (`chev_split` 2-bit state)
/// - `bits 13..9` : `GF(2)`-split toral rank clamped to `0..=31`
/// - `bits 8..5`  : minimal positive Engel / Cartan nullity ratio `(15 * engel_min_corank) / d`
/// - `bit 4`      : perfect / non-nilpotent lower-central series flag (`series8[7] == d`)
/// - `bits 3..0`  : normalized `series8` contraction signature
fn encode_exon7_toral_spectrum(
    d: u32,
    borel_tits: BorelTitsState,
    toral_rank: u32,
    engel_min_corank: u32,
    series8: &[u32; 8],
) -> u16 {
    let bt_bits = borel_tits.two_bits();
    let trk = toral_rank.min(31) as u16;
    let eng = integer_ratio_scaled(engel_min_corank, d, 15);
    let perfect_lc = u16::from(series8[7] == d);
    let s_mid = integer_ratio_scaled(series8[3], d, 3);
    let s_end = integer_ratio_scaled(series8[7], d, 3);
    let series_nibble = ((s_mid << 2) | s_end) & 0x0F;
    (bt_bits << 14) | (trk << 9) | (eng << 5) | (perfect_lc << 4) | series_nibble
}

/// Exon 8 (`bits 15..0`) + `dna_hash64`:
/// Deterministic 64-bit FNV-1a + SplitMix64 avalanche + 16-bit CCITT polynomial CRC (`0x1021`)
/// computed strictly over the canonical basis-invariant tuple.
fn compute_canonical_invariant_hashes(
    p: &LieInvariantProfile,
    mechanism: MechanismLocus,
    pre_exons: &[u16; 7],
) -> (u64, u16) {
    struct InvariantHashState {
        fnv: u64,
        crc16: u16,
    }
    impl InvariantHashState {
        fn feed_byte(&mut self, b: u8) {
            self.fnv ^= b as u64;
            self.fnv = self.fnv.wrapping_mul(0x00000100000001b3);
            self.crc16 ^= (b as u16) << 8;
            for _ in 0..8 {
                if (self.crc16 & 0x8000) != 0 {
                    self.crc16 = (self.crc16 << 1) ^ 0x1021;
                } else {
                    self.crc16 <<= 1;
                }
            }
        }
        fn feed_u32(&mut self, v: u32) {
            for &b in &v.to_le_bytes() {
                self.feed_byte(b);
            }
        }
    }

    let mut st = InvariantHashState {
        fnv: 0xcbf29ce484222325,
        crc16: 0xFFFF,
    };

    // Domain separation header: "C2DNA_V2"
    for &b in b"C2DNA_V2" {
        st.feed_byte(b);
    }
    st.feed_byte(p.kingdom.code_byte());
    st.feed_byte(u8::from(p.is_simple));
    st.feed_byte(mechanism.index_1based());
    st.feed_byte(p.steinberg_twist.nibble() as u8);
    st.feed_byte(p.arf_state.two_bits() as u8);
    st.feed_byte(p.borel_tits.two_bits() as u8);
    st.feed_byte(u8::from(p.q2_rad0));

    st.feed_u32(p.d);
    st.feed_u32(p.d0);
    st.feed_u32(p.d1);
    st.feed_u32(p.center_dim);
    st.feed_u32(p.derived_dim);
    st.feed_u32(p.centroid_dim);
    st.feed_u32(p.galois_orbit_order);
    st.feed_u32(p.der_dim);
    st.feed_u32(p.cl2_dim);
    st.feed_u32(p.kill_rk);
    st.feed_u32(p.minor2_rk);
    st.feed_u32(p.e4_rk);
    st.feed_u32(p.toral_rank);
    st.feed_u32(p.engel_min_corank);

    for &v in &p.frob8 {
        st.feed_u32(v);
    }
    for &v in &p.wp8 {
        st.feed_u32(v);
    }
    for &v in &p.series8 {
        st.feed_u32(v);
    }
    for &ew in pre_exons {
        let bytes = ew.to_be_bytes();
        st.feed_byte(bytes[0]);
        st.feed_byte(bytes[1]);
    }

    // SplitMix64 bijective finalizer for avalanche across all 64 bits
    let mut mixed = st.fnv;
    mixed ^= mixed >> 30;
    mixed = mixed.wrapping_mul(0xbf58476d1ce4e5b9);
    mixed ^= mixed >> 27;
    mixed = mixed.wrapping_mul(0x94d049bb133111eb);
    mixed ^= mixed >> 31;

    let folded16 = ((mixed >> 48) as u16)
        ^ ((mixed >> 32) as u16)
        ^ ((mixed >> 16) as u16)
        ^ (mixed as u16);
    let exon8 = st.crc16 ^ folded16;
    (mixed, exon8)
}

#[inline]
pub fn fold_hash64_to_u32(h: u64) -> u32 {
    ((h >> 32) as u32) ^ (h as u32)
}

fn format_dimension_locus(kingdom: LieKingdom, d: u32, d0: u32, d1: u32) -> String {
    match kingdom {
        LieKingdom::OrdinaryLie => format!("D{:04}", d),
        LieKingdom::SuperLie => format!("D{:04}({}|{})", d, d0, d1),
    }
}

fn sanitize_ascii_token(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if (0x21..=0x7E).contains(&b) && b != b'|' {
            out.push(b as char);
        } else {
            out.push('_');
        }
    }
    out
}

fn pinpoint_sub_exon_locus(exon_1based: usize, pos_in_exon: usize) -> &'static str {
    match (exon_1based, pos_in_exon) {
        (1, 0..=1) => "Exon 1: Binary Scale log2(d)",
        (1, 2..=3) => "Exon 1: d mod 8 & Mersenne/Even-Core Parity",
        (1, 4..=5) => "Exon 1: Popcount(d+1, d+2) Motif",
        (1, _) => "Exon 1: Super (d_0|d_1) Grading Ratio",
        (2, 0..=1) => "Exon 2: Centroid Ploidy dim Gamma(g)",
        (2, 2..=3) => "Exon 2: Frobenius / Galois Orbit Order",
        (2, 4..=5) => "Exon 2: Steinberg / Weil Outer Twist Codon",
        (2, _) => "Exon 2: Centrality & Centroid Parity",
        (3, 0) => "Exon 3: Restrictedness (2Cl == d) & Inner-Der Flag",
        (3, 1..=3) => "Exon 3: Outer Derivation Delta (Der - d)",
        (3, _) => "Exon 3: [2]-Closure Excess (2Cl - d)",
        (4, 0..=1) => "Exon 4: Frobenius Stabilization Depth & Nilpotency",
        (4, _) => "Exon 4: Normalized frob8 Step-Drop Cascade",
        (5, 0..=1) => "Exon 5: Weisfeiler Depth & Contact-Top Flag",
        (5, _) => "Exon 5: Weisfeiler wp8 Contraction Ratios",
        (6, 0..=1) => "Exon 6: Killing Form Rank",
        (6, 2..=4) => "Exon 6: Minor-2 Rank & q2_rad0 Radical Cleanliness",
        (6, 5..=6) => "Exon 6: Degree-4 Characteristic Invariant e4_rk",
        (6, _) => "Exon 6: Canonical Quadratic Arf(Q) Codon",
        (7, 0) => "Exon 7: Borel-Tits chev_split Codon",
        (7, 1..=3) => "Exon 7: GF(2)-Split Toral Rank",
        (7, 4..=5) => "Exon 7: Minimal Engel / Cartan Corank",
        (7, _) => "Exon 7: Lower Central series8 Signature",
        _ => "Exon 8: Polymorphic CRC16/FNV64 Allele Checksum",
    }
}

/// Linear-time (`O(P * T)` worst-case, zero recursion stack overflow) ASCII wildcard globbing
/// supporting `*` (0 or more ASCII bytes) and `?` (any 1 ASCII byte), case-insensitive.
pub fn wildcard_glob_match_ascii(pat: &[u8], text: &[u8]) -> bool {
    let mut p_idx: usize = 0;
    let mut t_idx: usize = 0;
    let mut star_idx: Option<usize> = None;
    let mut match_t_idx: usize = 0;

    while t_idx < text.len() {
        if p_idx < pat.len()
            && (pat[p_idx] == b'?'
                || pat[p_idx].to_ascii_uppercase() == text[t_idx].to_ascii_uppercase())
        {
            p_idx += 1;
            t_idx += 1;
        } else if p_idx < pat.len() && pat[p_idx] == b'*' {
            star_idx = Some(p_idx);
            p_idx += 1;
            match_t_idx = t_idx;
        } else if let Some(s_pos) = star_idx {
            p_idx = s_pos + 1;
            match_t_idx += 1;
            t_idx = match_t_idx;
        } else {
            return false;
        }
    }
    while p_idx < pat.len() && pat[p_idx] == b'*' {
        p_idx += 1;
    }
    p_idx == pat.len()
}

#[inline]
fn iupac_symbol_matches_base(sym: u8, base: u8) -> bool {
    match sym {
        b'A' => base == b'A',
        b'C' => base == b'C',
        b'G' => base == b'G',
        b'T' | b'U' => base == b'T',
        b'*' | b'?' | b'N' => true,
        b'R' => base == b'A' || base == b'G',
        b'Y' => base == b'C' || base == b'T',
        b'S' => base == b'G' || base == b'C',
        b'W' => base == b'A' || base == b'T',
        b'K' => base == b'G' || base == b'T',
        b'M' => base == b'A' || base == b'C',
        b'B' => base != b'A',
        b'D' => base != b'C',
        b'H' => base != b'G',
        b'V' => base != b'T',
        _ => false,
    }
}

fn slice_matches_iupac(motif_upper: &[u8], target_bases: &[u8]) -> bool {
    if motif_upper.len() != target_bases.len() {
        return false;
    }
    for (i, &sym) in motif_upper.iter().enumerate() {
        if !iupac_symbol_matches_base(sym, target_bases[i]) {
            return false;
        }
    }
    true
}

// ============================================================================
// Canonical Reference Profiles for Benchmark Characteristic-2 Algebras
// ============================================================================

/// Canonical Stage 17B invariant profile for Shen's `gs(2) = F(svect_{1+u}(3))^(1)` (`BGLLS-BASE-041`, `d = 14`).
pub fn canonical_profile_shen_gs2_d14() -> LieInvariantProfile {
    LieInvariantProfile {
        kingdom: LieKingdom::OrdinaryLie,
        d: 14,
        d0: 14,
        d1: 0,
        is_simple: true,
        center_dim: 0,
        derived_dim: 14,
        centroid_dim: 1,
        galois_orbit_order: 1,
        steinberg_twist: SteinbergTwist::IndigenousDesup,
        mechanism_hint: None,
        der_dim: 20,
        cl2_dim: 17,
        frob8: [14, 14, 14, 14, 14, 14, 14, 14],
        wp8: [8, 6, 0, 0, 0, 0, 0, 0],
        kill_rk: 0,
        minor2_rk: 0,
        q2_rad0: true,
        e4_rk: 0,
        arf_state: ArfState::UndefinedZero,
        borel_tits: BorelTitsState::NonClassical,
        toral_rank: 2,
        engel_min_corank: 2,
        series8: [14; 8],
    }
}

/// Canonical invariant profile for Kaplansky `Kap_1(4) = H(4; 1)^(2)` (`d = 14`).
pub fn canonical_profile_kap1_4_d14() -> LieInvariantProfile {
    LieInvariantProfile {
        kingdom: LieKingdom::OrdinaryLie,
        d: 14,
        d0: 14,
        d1: 0,
        is_simple: true,
        center_dim: 0,
        derived_dim: 14,
        centroid_dim: 1,
        galois_orbit_order: 1,
        steinberg_twist: SteinbergTwist::Split,
        mechanism_hint: None,
        der_dim: 21,
        cl2_dim: 14,
        frob8: [14, 14, 14, 14, 14, 14, 14, 14],
        wp8: [14, 0, 0, 0, 0, 0, 0, 0],
        kill_rk: 0,
        minor2_rk: 0,
        q2_rad0: true,
        e4_rk: 0,
        arf_state: ArfState::UndefinedZero,
        borel_tits: BorelTitsState::ChevalleySplit,
        toral_rank: 2,
        engel_min_corank: 2,
        series8: [14; 8],
    }
}

/// Canonical invariant profile for split Chevalley `psl_5(GF(2))` (`d = 24`).
pub fn canonical_profile_psl5_d24() -> LieInvariantProfile {
    LieInvariantProfile {
        kingdom: LieKingdom::OrdinaryLie,
        d: 24,
        d0: 24,
        d1: 0,
        is_simple: true,
        center_dim: 0,
        derived_dim: 24,
        centroid_dim: 1,
        galois_orbit_order: 1,
        steinberg_twist: SteinbergTwist::Split,
        mechanism_hint: None,
        der_dim: 24,
        cl2_dim: 24,
        frob8: [24, 24, 24, 24, 24, 24, 24, 24],
        wp8: [24, 0, 0, 0, 0, 0, 0, 0],
        kill_rk: 0,
        minor2_rk: 0,
        q2_rad0: true,
        e4_rk: 24,
        arf_state: ArfState::UndefinedZero,
        borel_tits: BorelTitsState::ChevalleySplit,
        toral_rank: 4,
        engel_min_corank: 4,
        series8: [24; 8],
    }
}

/// Canonical invariant profile for Steinberg unitary `psu_5(GF(2))` (`d = 24`).
pub fn canonical_profile_psu5_d24() -> LieInvariantProfile {
    LieInvariantProfile {
        kingdom: LieKingdom::OrdinaryLie,
        d: 24,
        d0: 24,
        d1: 0,
        is_simple: true,
        center_dim: 0,
        derived_dim: 24,
        centroid_dim: 1,
        galois_orbit_order: 1,
        steinberg_twist: SteinbergTwist::OuterSteinberg2,
        mechanism_hint: None,
        der_dim: 24,
        cl2_dim: 24,
        frob8: [24, 24, 24, 24, 24, 24, 24, 24],
        wp8: [24, 0, 0, 0, 0, 0, 0, 0],
        kill_rk: 0,
        minor2_rk: 0,
        q2_rad0: true,
        e4_rk: 24,
        arf_state: ArfState::UndefinedZero,
        borel_tits: BorelTitsState::AnisotropicTwisted,
        toral_rank: 2,
        engel_min_corank: 4,
        series8: [24; 8],
    }
}

/// Canonical invariant profile pair `(Alt_H undeformed parent, CarryDiag deformation)` at `d = 63`
/// demonstrating Exons 1..3 conservation and Exons 4..5 mutation.
pub fn canonical_profile_pair_alth_vs_carrydiag_d63() -> (LieInvariantProfile, LieInvariantProfile) {
    let alt_h = LieInvariantProfile {
        kingdom: LieKingdom::OrdinaryLie,
        d: 63,
        d0: 63,
        d1: 0,
        is_simple: true,
        center_dim: 0,
        derived_dim: 63,
        centroid_dim: 1,
        galois_orbit_order: 1,
        steinberg_twist: SteinbergTwist::Split,
        mechanism_hint: Some(MechanismLocus::M05AlternatingFormCore),
        der_dim: 69,
        cl2_dim: 69,
        frob8: [63, 63, 63, 63, 63, 63, 63, 63],
        wp8: [63, 0, 0, 0, 0, 0, 0, 0],
        kill_rk: 0,
        minor2_rk: 62,
        q2_rad0: true,
        e4_rk: 0,
        arf_state: ArfState::HyperbolicArf0,
        borel_tits: BorelTitsState::NonClassical,
        toral_rank: 6,
        engel_min_corank: 7,
        series8: [63; 8],
    };
    let mut carry_diag = alt_h.clone();
    carry_diag.mechanism_hint = None; // Automatically infers M07CarryDiagDeformation!
    carry_diag.frob8 = [56, 48, 36, 31, 31, 31, 31, 31];
    carry_diag.wp8 = [31, 16, 16, 0, 0, 0, 0, 0];
    (alt_h, carry_diag)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_2bit_pack_unpack_roundtrip_and_invalid_bytes() {
        let mut seq = [b'A'; 64];
        let alphabet = [b'A', b'C', b'G', b'T'];
        for i in 0..64 {
            seq[i] = alphabet[(i * 3 + 1) & 3];
        }
        let packed = pack_dna_sequence_64(&seq).expect("valid ACGT sequence must pack");
        let unpacked = unpack_dna_packed_128(&packed);
        assert_eq!(seq, unpacked);

        let mut bad = seq;
        bad[37] = b'X';
        assert_eq!(
            pack_dna_sequence_64(&bad),
            Err(DnaError::InvalidBaseByte {
                index: 37,
                byte: b'X'
            })
        );
    }

    #[test]
    fn test_shen_gs2_vs_kap1_4_dna_separation_and_accession_format() {
        let gs2 = encode_lie_dna(&canonical_profile_shen_gs2_d14()).expect("gs(2) DNA");
        let kap = encode_lie_dna(&canonical_profile_kap1_4_d14()).expect("Kap_1(4) DNA");

        // Verify exact canonical prefix for Shen's gs(2) (`BGLLS-BASE-041`):
        assert!(
            gs2.dna_accession.starts_with("C2L-D0014-G1-M06-T020.017-"),
            "unexpected gs(2) accession: {}",
            gs2.dna_accession
        );
        assert_eq!(gs2.envelope_deltas(), (6, 3));
        assert!(
            kap.dna_accession.starts_with("C2L-D0014-G1-M04-T021.014-"),
            "unexpected Kap_1(4) accession: {}",
            kap.dna_accession
        );
        assert_eq!(kap.envelope_deltas(), (7, 0));

        // Pure 7-bit ASCII check on accessions, formatted exons, short tags, and FASTA
        assert!(gs2.dna_accession.is_ascii());
        assert!(gs2.formatted_exons().is_ascii());
        assert!(gs2.short_accession().is_ascii());
        assert!(gs2.to_fasta_record("BGLLS-BASE-041_gs(2)").is_ascii());

        // Same dimension D0014 -> Exon 1 matches 8/8, while Exon 2, 3, 5, 7, 8 sharply separate them!
        let align = dna_exon_alignment(&gs2, &kap);
        assert!(!align.exact_isomorphism_allele_match);
        assert_ne!(gs2.dna_hash64, kap.dna_hash64);
        assert_ne!(gs2.dna_packed_128, kap.dna_packed_128);
        assert_eq!(align.exon_scores[0], 8, "Exon 1 (D0014 parity) must match");
        assert!(align.mutated_structural_exons.contains(&3), "Exon 3 must separate Der/2Cl");
        assert!(align.mutated_structural_exons.contains(&5), "Exon 5 must separate wp8");
    }

    #[test]
    fn test_psl5_vs_psu5_steinberg_codon_and_toral_exon_diff() {
        let psl5 = encode_lie_dna(&canonical_profile_psl5_d24()).expect("psl_5 DNA");
        let psu5 = encode_lie_dna(&canonical_profile_psu5_d24()).expect("psu_5 DNA");

        assert!(psl5.dna_accession.starts_with("C2L-D0024-G1-M01-T024.024-"));
        assert!(psu5.dna_accession.starts_with("C2L-D0024-G1-M01-T024.024-"));

        let report = dna_exon_alignment(&psl5, &psu5);
        // Exons 1, 3, 4, 5, 6 MUST be 8/8 conserved; ONLY Exon 2 & Exon 7 mutate among structural exons!
        assert_eq!(
            report.conserved_structural_exons,
            vec![1, 3, 4, 5, 6],
            "psl_5 and psu_5 must share Exons 1, 3, 4, 5, 6 identically"
        );
        assert_eq!(
            report.mutated_structural_exons,
            vec![2, 7],
            "psl_5 and psu_5 must differ strictly at Exon 2 (Steinberg) and Exon 7 (Toral)"
        );
        // Inside Exon 2, verify it is literally a single-base point mutation at the Steinberg codon!
        assert_eq!(
            report.exon_scores[1], 7,
            "Exon 2 must have 7/8 matching bases (single SNP at Steinberg codon)"
        );
        let exon2_snps: Vec<&BaseMutation> = report
            .mutations
            .iter()
            .filter(|m| m.exon_1based == 2)
            .collect();
        assert_eq!(exon2_snps.len(), 1);
        assert_eq!(exon2_snps[0].codon_in_exon, 2); // bits 7..4 = codon index 2 in Exon 2
        assert_eq!(exon2_snps[0].ref_base, 'A');
        assert_eq!(exon2_snps[0].alt_base, 'C');
        assert!(report.render_ascii_blast(&psl5, &psu5).is_ascii());
    }

    #[test]
    fn test_carrydiag_vs_alth_parent_exons_1_to_3_conserved_and_4_to_5_mutated() {
        let (alt_h, carry_diag) = canonical_profile_pair_alth_vs_carrydiag_d63();
        let dna_alt = encode_lie_dna(&alt_h).expect("Alt_H DNA");
        let dna_cd = encode_lie_dna(&carry_diag).expect("CarryDiag DNA");

        assert_eq!(dna_alt.mechanism, MechanismLocus::M05AlternatingFormCore);
        assert_eq!(dna_cd.mechanism, MechanismLocus::M07CarryDiagDeformation);

        let align = dna_exon_alignment(&dna_alt, &dna_cd);
        assert_eq!(align.exon_scores[0], 8, "Exon 1 conserved");
        assert_eq!(align.exon_scores[1], 8, "Exon 2 conserved");
        assert_eq!(align.exon_scores[2], 8, "Exon 3 conserved");
        assert_eq!(align.mutated_structural_exons, vec![4, 5]);
        assert_eq!(align.conserved_structural_exons, vec![1, 2, 3, 6, 7]);
    }

    #[test]
    fn test_superalgebra_accession_and_wildcard_motif_search() {
        let sup_profile = LieInvariantProfile {
            kingdom: LieKingdom::SuperLie,
            d: 30,
            d0: 14,
            d1: 16,
            is_simple: true,
            center_dim: 0,
            derived_dim: 30,
            centroid_dim: 1,
            galois_orbit_order: 1,
            steinberg_twist: SteinbergTwist::Split,
            mechanism_hint: None,
            der_dim: 32,
            cl2_dim: 30,
            frob8: [30; 8],
            wp8: [14, 16, 0, 0, 0, 0, 0, 0],
            kill_rk: 14,
            minor2_rk: 14,
            q2_rad0: false,
            e4_rk: 0,
            arf_state: ArfState::DefectiveRadical,
            borel_tits: BorelTitsState::NonClassical,
            toral_rank: 2,
            engel_min_corank: 2,
            series8: [30; 8],
        };
        let marker = encode_lie_dna(&sup_profile).expect("super DNA");
        assert!(
            marker
                .dna_accession
                .starts_with("C2S-D0030(14|16)-G1-M10-T032.030-"),
            "unexpected super accession: {}",
            marker.dna_accession
        );
        assert!(matches_dna_query(&marker, "C2S-D0030(14|16)-*"));
        assert!(matches_dna_query(&marker, "C2S-*-M10-*"));
        assert!(!matches_dna_query(&marker, "C2L-D0030-*"));

        let first3 = &marker.sequence_str()[0..3];
        let motif_query = format!("{}***...", first3);
        assert!(matches_codon_motif(&marker, &motif_query));
        let exon2_prefix = &marker.exon_str(2)[0..4];
        assert!(matches_codon_motif(&marker, &format!("[E2]{}****...", exon2_prefix)));

        // Exercise validation & round-trip enum decode paths
        assert_eq!(
            LieKingdom::from_code_byte(LieKingdom::SuperLie.code_byte()),
            Ok(LieKingdom::SuperLie)
        );
        for idx in 1..=12u8 {
            let m = MechanismLocus::from_index_1based(idx).expect("valid locus");
            assert!(!m.description().is_empty());
            assert_eq!(m.index_1based(), idx);
        }
        for nib in 0..=6u8 {
            let st = SteinbergTwist::from_nibble(nib).expect("valid twist");
            assert_eq!(st.nibble() as u8, nib);
        }
        for ab in 0..=3u8 {
            let ar = ArfState::from_two_bits(ab).expect("valid arf");
            assert_eq!(ar.two_bits() as u8, ab);
            let bt = BorelTitsState::from_two_bits(ab).expect("valid bt");
            assert_eq!(bt.two_bits() as u8, ab);
        }
        assert_eq!(EXON_FUNCTIONAL_NAMES.len(), 8);
    }
}

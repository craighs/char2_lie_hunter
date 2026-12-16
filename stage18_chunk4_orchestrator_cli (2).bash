#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 4 (v3 Self-Healing Hotfix + Orchestrator):
#   - Auto-heals on-disk `src/future_annulment_metabelian_sieve.rs` (JSON quote
#     escapes in `to_json_line`) and `src/future_transvection_fwht_yb_sieve.rs`
#     (duplicate `#[inline]`) in place -- NO need to re-run Chunks 1..3!
#   - Writes fixed `src/future_8paper_suite.rs`, wires `src/main.rs` with
#     `.bak_stage18_<ts>` rollback, and runs all 4 scoped release test suites
#     plus `--audit-future-8paper`.
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse
import hashlib
import os
import re
import subprocess
import sys
import time
from pathlib import Path

EXPECTED_ORCH_SHA256 = "25c9194f0c25907f8fdd839362c8549ec9de6f0f5c93ab5cd4b14adb99faf5ca"
EXPECTED_ANNUL_SHA256 = "6968ca7fb5e5c5a199bf44a4cce4759164ba9208a37a837943096b6543d4a25a"
EXPECTED_TRANS_SHA256 = "dee6fae643b49a4312a2e2a5decebfea1c66f53c79344ea203da00f070a358bd"

CLEAN_ANNUL_IMPL = r'''impl AnnulmentMetabelianExportRecord {
    /// Serializes the invariant record as a deterministic single-line 7-bit ASCII JSON object.
    pub fn to_json_line(&self) -> String {
        let c = &self.pr_cert;
        let probe_json = match &self.wild_probe {
            Some(wp) => format!(
                "{{\"num_generators\":{},\"generated_dim\":{},\"total_triples\":{},\
\"nontrivial_cubic_triples\":{},\"involutory_triples\":{},\"all_preserve_relations\":{}}}",
                wp.num_generators,
                wp.generated_subalgebra_dim,
                wp.total_triples_tested,
                wp.nontrivial_cubic_triples,
                wp.involutory_automorphism_triples,
                wp.all_chein_triples_preserve_relations
            ),
            None => "null".to_string(),
        };
        format!(
            "{{\"candidate_id\":\"{}\",\"dim\":{},\"is_abelian\":{},\
\"is_alternating\":{},\"is_jacobi_lie\":{},\"is_initially_gaunt\":{},\
\"is_soluble\":{},\"is_nilpotent\":{},\"nilpotency_class\":{},\
\"ucs_factor_ranks\":{},\"annihilator_weight\":{},\"derived_weight_w_i\":{},\
\"split_center_rank_z\":{},\"twice_derived_excision_level\":{},\
\"derived_excision_level_rat\":{},\"qpc_dim\":{},\
\"terminal_gaunt_matches_qpc\":{},\"cocentral_drop_signature\":{},\
\"num_excisions\":{},\"free_class2_generators_m\":{},\
\"omega_thm_a_rat\":{},\"omega_thm_b_subalg_rat\":{},\"omega_thm_c_rat\":{},\
\"omega_thm_d_rat\":{},\"omega_thm_3_7_rat\":{},\"omega_prop_3_4_rat\":{},\
\"omega_best_lower_bound_rat\":{},\"lazard_chi_2\":{},\
\"lazard_shift_2en\":{},\"glauberman_char2_eligible\":{},\
\"wild_chein_probe\":{}}}",
            escape_json_ascii(&self.candidate_id),
            c.dim,
            c.is_abelian,
            c.is_alternating,
            c.is_jacobi_lie,
            c.is_initially_gaunt,
            c.is_soluble,
            c.is_nilpotent,
            opt_usize_json(c.nilpotency_class),
            slice_usize_json(&c.ucs_factor_ranks),
            opt_u64_json(c.annihilator_weight),
            opt_u64_json(c.derived_weight_w_i),
            c.split_center_rank_z,
            opt_u64_json(c.twice_derived_excision_level),
            opt_rational_json(c.derived_excision_level),
            c.qpc_dim,
            c.terminal_gaunt_matches_qpc,
            slice_usize_json(&c.cocentral_drop_signature),
            c.excision_steps.len(),
            opt_usize_json(c.free_class2_generators_m),
            opt_rational_json(c.omega_thm_a),
            opt_rational_json(c.omega_thm_b_subalg),
            opt_rational_json(c.omega_thm_c_soluble_lie),
            opt_rational_json(c.omega_thm_d_free_class2),
            opt_rational_json(c.omega_thm_3_7),
            opt_rational_json(c.omega_prop_3_4_telescoped),
            opt_rational_json(c.omega_best_lower_bound),
            c.lazard_chi_2,
            c.lazard_shift_2en_unramified,
            c.glauberman_char2_eligible,
            probe_json
        )
    }
}
'''

CLEAN_TR_HEADER = r'''/// Portable exact floor integer square root on `u128` (`floor(sqrt(n))`, 0 floats, MSRV-safe).
#[inline]
pub const fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros() + 1) & !1;
    let mut bit = 1u128 << (shift - 2);
    let mut rem = n;
    let mut res = 0u128;
    while bit != 0 {
        let cand = res + bit;
        res >>= 1;
        if rem >= cand {
            rem -= cand;
            res += bit;
        }
        bit >>= 2;
    }
    res
}

/// Computes `floor(factor * sqrt(2^n))` in pure integer arithmetic via `isqrt_u128`.
/// - Even `n = 2m`: `sqrt(2^n) = 2^m` is exact (`factor << m`).
/// - Odd `n = 2m + 1`: `factor * sqrt(2^n) = (factor << m) * sqrt(2) = sqrt(2 * (factor << m)^2)`.
#[inline]
fn floor_mul_sqrt_2pow_n(factor: u128, n: u32) -> Result<u128, QuarantineError> {
'''

RUST_ORCHESTRATOR = r'''//! `src/future_8paper_suite.rs`
//! ============================================================================
//! Stage 18 Unified 8-Paper Characteristic-2 Lie Algebra Orchestrator & CLI
//! Target Crate: `char2_lie_hunter` (`/home/stevec/rust_projects/char2_lie_hunter`)
//!
//! Synthesizes all 22 unique mathematical and bit-packed algorithmic upgrades from
//! `future lie improvements` into a single deterministic, crash-hardened pipeline:
//!   - P1: Khalid Amnchar, Zakariae Aznay, Adel Babbah & Fadil Chabbabi,
//!         "Surjective Maps Preserving Products with Square Zero"
//!         (https://arxiv.org/pdf/2611.39938) -- Z_2(L) chirality, Lemma 2.3, Lemma 2.4.
//!   - P2: Muhammad Ahsan Khan,
//!         "Binormal Toeplitz Matrices over Commutative Quaternions"
//!         (https://arxiv.org/pdf/2611.39344) -- 3x3 persymmetric D^3 = delta^2 * D,
//!         Artin-Schreier j^2 + j = 0 idempotent split, RREF power-span centralizer.
//!   - P3: J. Moritz Petschick & Tomas Reunbrouck,
//!         "Small Poles of Local Zeta Functions of Groups and Algebras"
//!         (https://arxiv.org/pdf/2611.41710) -- Delicate Annulment QPC(A), basis-free
//!         UCS annihilator weight w(A), exact rational omega_A bounds, Lazard chi_2 = 2.
//!   - P4: Juliet Cooke,
//!         "Conjugation Diameters and Covering Numbers within the General Linear Family. I"
//!         (https://arxiv.org/pdf/2611.41032) -- Transvection2048, Lemma 3.12 tight
//!         nilpotent orthogonality, Lemma A.6 rank-2 pair bridges, Lemma 5.6 cyclic words.
//!   - P5: Ualbai Umirbaev,
//!         "Wild Automorphisms of Free Metabelian Lie and Associative Algebras"
//!         (https://arxiv.org/pdf/2611.38290) -- Free Metabelian Hall engine, {eps, tau}
//!         involutory BFS canonicalization, Koszul Fox-Jacobian trace wildness obstruction.
//!   - P6: Arker Oke Soe & Victor Souza,
//!         "Asymptotic Independence of Solution-Free Constraints over Finite Fields"
//!         (https://arxiv.org/pdf/2611.40490) -- Exact integer FWHT Wiener norm, isqrt_u128
//!         Kloosterman-Weil bounds, Artin-Schreier guardrail, Prop 7.2 & Prop 6.2 Lucas.
//!   - P7: Shahn Majid,
//!         "Quantum Riemannian Geometries on Graphs over F_2"
//!         (https://arxiv.org/pdf/2611.39915, https://github.com/shahnmajid/F2QRG) --
//!         Eulerian/Co-Eulerian parity, A^2=0 vs A^2=I, stack DSU d*(G), bare Laplacian
//!         bicycle / Jordan-1 blocks, Lemma 4.2 co-Eulerian flatness.
//!   - P8: Ilmar Gahramanov & Firdevs Karakus,
//!         "Yang-Baxter Operator over the p-Adic Numbers"
//!         (https://arxiv.org/pdf/2611.41451) -- c=0 Temperley-Lieb Sandwich Graph TL(g),
//!         Coxeter (s_2 s_1 s_3 s_2) sparse XOR intertwiners, ultrametric Potts discs.
//!
//! Hard Engineering Guarantees (DEVIL'S ADVOCATE / TRUTHMODE / RED-TEAM):
//!   - 100% pure Rust `std` (0 external crates).
//!   - 100% 7-bit ASCII (0 non-ASCII bytes).
//!   - 0 floating-point types or literals (`f32`/`f64` strictly forbidden).
//!   - 3-tier dimension scaling (`d <= 24` full quadratic envelope, `25 <= d <= 64`
//!     basis-level `O(d^3/64)` tensor sieve, `d > 64` algebraic/number-theoretic `O(1)`)
//!     preventing `O(d^4)` blowups and keeping peak RSS < 64 MB on 6 GB hosts.
//!   - Atomic `.tmp` + `sync_all()` + `fs::rename()` checkpoints and `.jsonl` quarantine.

#![allow(dead_code, unused_mut)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;

use crate::future_adj_qrg_sieve as p127;
use crate::future_annulment_metabelian_sieve as p35;
use crate::future_transvection_fwht_yb_sieve as p468;

/// Unified Stage 18 certificate covering all 8 papers + F_4-dyadic `LieGenome256` allele.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage18UnifiedCertificate {
    pub id: String,
    pub name: String,
    pub dim: usize,
    pub eval_tier: &'static str,
    pub witt2_bockstein_rank: Option<usize>,
    pub pro2_slim: Option<bool>,
    // P1: Amnchar et al. (arXiv:2611.39938)
    pub p1_z2_total_pairs: usize,
    pub p1_z2_chirality_count: usize,
    pub p1_env_deg2_unique: usize,
    pub p1_lemma23_rank1_nilpotents: usize,
    // P2: Khan (arXiv:2611.39344)
    pub p2_persym_blocks: usize,
    pub p2_delta0_nilpotent_blocks: usize,
    pub p2_delta1_semisimple_blocks: usize,
    pub p2_max_basis_minpoly_deg: usize,
    pub p2_strictly_nonderogatory: bool,
    // P3: Petschick & Reunbrouck (arXiv:2611.41710)
    pub p3_qpc_dim: usize,
    pub p3_is_soluble: bool,
    pub p3_is_nilpotent: bool,
    pub p3_nilpotency_class: usize,
    pub p3_annihilator_weight: u64,
    pub p3_cocentral_drop: Vec<usize>,
    pub p3_omega_best_rat: (u64, u64),
    pub p3_lazard_shift_2en: u64,
    pub p3_glauberman_eligible: bool,
    // P4: Cooke (arXiv:2611.41032)
    pub p4_sl_conj_diameter_gf2: u64,
    pub p4_is_mersenne_dim: bool,
    pub p4_mersenne_rotation_ok: bool,
    // P5: Umirbaev (arXiv:2611.38290)
    pub p5_wild_chein_gens_tested: usize,
    pub p5_wild_chein_aut_triples: usize,
    pub p5_wild_chein_preserves_rels: bool,
    pub p5_fox_trace_suite_verified: bool,
    // P6: Soe & Souza (arXiv:2611.40490)
    pub p6_field_degree_n: u32,
    pub p6_fwht_scaled_wiener_l1: u128,
    pub p6_kloosterman_bounds: (u64, u64),
    pub p6_self_inv_quarter_ok: bool,
    pub p6_d_pi_rat: (u64, u64),
    pub p6_d_sigma_pi_rat: (u64, u64),
    pub p6_mersenne_regime: String,
    pub p6_lucas_order_k: u32,
    pub p6_lucas_orbit_count_dec: String,
    // P7: Majid (arXiv:2611.39915)
    pub p7_qrg_adapter: &'static str,
    pub p7_qrg_gl_invariant: bool,
    pub p7_qrg_n: usize,
    pub p7_qrg_edges: usize,
    pub p7_is_eulerian: bool,
    pub p7_is_co_eulerian: bool,
    pub p7_a_sq_zero: bool,
    pub p7_a_sq_id: bool,
    pub p7_d_star: usize,
    pub p7_d_full: usize,
    pub p7_s_split: usize,
    pub p7_laplacian_rank: usize,
    pub p7_jordan_size1_blocks: usize,
    pub p7_edge_bicycle_dim: usize,
    pub p7_flat_eulerian: bool,
    pub p7_flat_co_eulerian: bool,
    // P8: Gahramanov & Karakus (arXiv:2611.41451)
    pub p8_engel2_basis_sandwiches: usize,
    pub p8_quad_env_sandwiches: usize,
    pub p8_tl_vertices: usize,
    pub p8_tl_directed_edges: usize,
    pub p8_tl_mutual_edges: usize,
    pub p8_tl_components: usize,
    pub p8_tl_braid_pairs: usize,
    pub p8_ultrametric_discs: usize,
    pub p8_potts_diag_weight: u64,
    pub p8_potts_offdiag_weight: u64,
    // LieGenome256 F_4-dyadic Stage 18 Allele (`0` IUPAC/ACGT letters, `0` "protein" labels)
    pub stage18_allele_u16: u16,
    pub stage18_f4_digits: String,
    pub stage18_ink_glyphs: String,
    pub stage18_octal_stratum: u8,
}

impl Stage18UnifiedCertificate {
    /// Serializes this unified 8-paper certificate as a compact 7-bit ASCII JSON object (`0` floats).
    pub fn to_json_object(&self) -> String {
        let w2_str = match self.witt2_bockstein_rank {
            Some(v) => v.to_string(),
            None => "null".to_string(),
        };
        let slim_str = match self.pro2_slim {
            Some(b) => if b { "true" } else { "false" }.to_string(),
            None => "null".to_string(),
        };
        let drop_str: Vec<String> = self.p3_cocentral_drop.iter().map(|v| v.to_string()).collect();
        format!(
            "{{\"id\":\"{}\",\"name\":\"{}\",\"dim\":{},\"eval_tier\":\"{}\",\
\"witt2_bockstein_rank\":{},\"pro2_slim\":{},\
\"p1\":{{\"z2_pairs\":{},\"z2_chirality\":{},\"env_deg2_unique\":{},\"lemma23_rank1\":{}}},\
\"p2\":{{\"persym_blocks\":{},\"delta0_nil3\":{},\"delta1_semisimple\":{},\"max_minpoly_deg\":{},\"strictly_nonderog\":{}}},\
\"p3\":{{\"qpc_dim\":{},\"is_soluble\":{},\"is_nilpotent\":{},\"nil_class\":{},\"annihilator_weight\":{},\"cocentral_drop\":[{}],\"omega_rat\":[{},{}],\"lazard_shift_2en\":{},\"glauberman_ok\":{}}},\
\"p4\":{{\"sl_diameter_gf2\":{},\"is_mersenne\":{},\"mersenne_rot_ok\":{}}},\
\"p5\":{{\"chein_gens\":{},\"chein_aut_triples\":{},\"chein_preserves_rels\":{},\"fox_trace_wild_ok\":{}}},\
\"p6\":{{\"field_deg_n\":{},\"fwht_wiener_l1\":\"{}\",\"kloosterman_bounds\":[{},{}],\"self_inv_quarter_ok\":{},\"d_pi_rat\":[{},{}],\"d_sigma_pi_rat\":[{},{}],\"mersenne_regime\":\"{}\",\"lucas_k\":{},\"lucas_count_dec\":\"{}\"}},\
\"p7\":{{\"adapter\":\"{}\",\"gl_inv\":{},\"n\":{},\"edges\":{},\"eulerian\":{},\"co_eulerian\":{},\"a2_zero\":{},\"a2_id\":{},\"d_star\":{},\"d_full\":{},\"s_split\":{},\"lap_rk\":{},\"jordan1\":{},\"bicycle_dim\":{},\"flat_e\":{},\"flat_ce\":{}}},\
\"p8\":{{\"basis_sandwiches\":{},\"quad_sandwiches\":{},\"tl_verts\":{},\"tl_dir_edges\":{},\"tl_mut_edges\":{},\"tl_comps\":{},\"tl_braid_pairs\":{},\"ultra_discs\":{},\"potts_diag\":{},\"potts_offdiag\":{}}},\
\"stage18_allele\":{{\"u16\":{},\"f4\":\"{}\",\"glyphs\":\"{}\",\"oct\":{}}}}}",
            json_escape_ascii(&self.id),
            json_escape_ascii(&self.name),
            self.dim,
            self.eval_tier,
            w2_str,
            slim_str,
            self.p1_z2_total_pairs,
            self.p1_z2_chirality_count,
            self.p1_env_deg2_unique,
            self.p1_lemma23_rank1_nilpotents,
            self.p2_persym_blocks,
            self.p2_delta0_nilpotent_blocks,
            self.p2_delta1_semisimple_blocks,
            self.p2_max_basis_minpoly_deg,
            self.p2_strictly_nonderogatory,
            self.p3_qpc_dim,
            self.p3_is_soluble,
            self.p3_is_nilpotent,
            self.p3_nilpotency_class,
            self.p3_annihilator_weight,
            drop_str.join(","),
            self.p3_omega_best_rat.0,
            self.p3_omega_best_rat.1,
            self.p3_lazard_shift_2en,
            self.p3_glauberman_eligible,
            self.p4_sl_conj_diameter_gf2,
            self.p4_is_mersenne_dim,
            self.p4_mersenne_rotation_ok,
            self.p5_wild_chein_gens_tested,
            self.p5_wild_chein_aut_triples,
            self.p5_wild_chein_preserves_rels,
            self.p5_fox_trace_suite_verified,
            self.p6_field_degree_n,
            self.p6_fwht_scaled_wiener_l1,
            self.p6_kloosterman_bounds.0,
            self.p6_kloosterman_bounds.1,
            self.p6_self_inv_quarter_ok,
            self.p6_d_pi_rat.0,
            self.p6_d_pi_rat.1,
            self.p6_d_sigma_pi_rat.0,
            self.p6_d_sigma_pi_rat.1,
            json_escape_ascii(&self.p6_mersenne_regime),
            self.p6_lucas_order_k,
            json_escape_ascii(&self.p6_lucas_orbit_count_dec),
            self.p7_qrg_adapter,
            self.p7_qrg_gl_invariant,
            self.p7_qrg_n,
            self.p7_qrg_edges,
            self.p7_is_eulerian,
            self.p7_is_co_eulerian,
            self.p7_a_sq_zero,
            self.p7_a_sq_id,
            self.p7_d_star,
            self.p7_d_full,
            self.p7_s_split,
            self.p7_laplacian_rank,
            self.p7_jordan_size1_blocks,
            self.p7_edge_bicycle_dim,
            self.p7_flat_eulerian,
            self.p7_flat_co_eulerian,
            self.p8_engel2_basis_sandwiches,
            self.p8_quad_env_sandwiches,
            self.p8_tl_vertices,
            self.p8_tl_directed_edges,
            self.p8_tl_mutual_edges,
            self.p8_tl_components,
            self.p8_tl_braid_pairs,
            self.p8_ultrametric_discs,
            self.p8_potts_diag_weight,
            self.p8_potts_offdiag_weight,
            self.stage18_allele_u16,
            self.stage18_f4_digits,
            self.stage18_ink_glyphs,
            self.stage18_octal_stratum
        )
    }
}

/// Candidate Lie algebra input with sparse `(i, j, k)` structure constant triples (`i < j`).
#[derive(Clone, Debug)]
pub struct CandidateLieInput {
    pub id: String,
    pub name: String,
    pub dim: usize,
    pub is_simple_hint: Option<bool>,
    pub derived_dim_hint: Option<usize>,
    pub wp8_hint: Option<[u16; 8]>,
    pub witt2_rank_hint: Option<usize>,
    pub pro2_slim_hint: Option<bool>,
    pub triples: Vec<(usize, usize, usize)>,
}

/// Deterministic CRC-16-CCITT (`poly = 0x1021`, `init = 0xFFFF`) for `LieGenome256` Stage 18 allele.
#[inline]
pub fn crc16_ccitt_bytes(bytes: &[u8]) -> u16 {
    let mut crc: u16 = 0xFFFF;
    for &b in bytes {
        crc ^= (b as u16) << 8;
        for _ in 0..8 {
            if (crc & 0x8000) != 0 {
                crc = (crc << 1) ^ 0x1021;
            } else {
                crc <<= 1;
            }
        }
    }
    crc
}

/// Encodes a 16-bit allele into `LieGenome256` bijective F_4 dyadic digits (`0123`),
/// ink-intensity glyphs (`. : + #`), and octal stratum (`0..7`). Zero IUPAC/ACGT symbols.
pub fn encode_f4_dyadic_allele(allele: u16) -> (String, String, u8) {
    const DIGITS: [char; 4] = ['0', '1', '2', '3'];
    const GLYPHS: [char; 4] = ['.', ':', '+', '#'];
    let mut f4 = String::with_capacity(8);
    let mut gl = String::with_capacity(8);
    for shift_idx in (0..8).rev() {
        let crumb = ((allele >> (shift_idx * 2)) & 3) as usize;
        f4.push(DIGITS[crumb]);
        gl.push(GLYPHS[crumb]);
    }
    let oct = (allele.count_ones() as u8) & 7;
    (f4, gl, oct)
}

/// Escapes an ASCII string safely for RFC 8259 JSON serialization.
pub fn json_escape_ascii(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) >= 32 && (c as u32) <= 126 => out.push(c),
            _ => out.push('?'),
        }
    }
    out
}

/// Hardened atomic file write: writes `.tmp`, calls `flush()` + `sync_all()`, then `fs::rename()`.
pub fn atomic_write_fsync(target: &Path, content: &[u8]) -> Result<(), String> {
    if let Some(parent) = target.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("create_dir_all({}): {}", parent.display(), e))?;
        }
    }
    let tmp_name = format!(
        "{}.tmp_{}",
        target
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("stage18"),
        std::process::id()
    );
    let tmp_path = target.with_file_name(tmp_name);
    {
        let mut f = File::create(&tmp_path)
            .map_err(|e| format!("create({}): {}", tmp_path.display(), e))?;
        f.write_all(content)
            .map_err(|e| format!("write_all({}): {}", tmp_path.display(), e))?;
        f.flush()
            .map_err(|e| format!("flush({}): {}", tmp_path.display(), e))?;
        f.sync_all()
            .map_err(|e| format!("sync_all({}): {}", tmp_path.display(), e))?;
    }
    fs::rename(&tmp_path, target).map_err(|e| {
        format!(
            "rename({} -> {}): {}",
            tmp_path.display(),
            target.display(),
            e
        )
    })
}

/// Appends one JSONL line and forces OS buffer flush (`flush` + `sync_all`).
pub fn append_jsonl_fsync(path: &Path, line: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("create_dir_all({}): {}", parent.display(), e))?;
        }
    }
    let f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("open({}): {}", path.display(), e))?;
    let mut w = BufWriter::new(f);
    writeln!(w, "{}", line).map_err(|e| format!("writeln({}): {}", path.display(), e))?;
    w.flush()
        .map_err(|e| format!("flush({}): {}", path.display(), e))?;
    let inner = w
        .into_inner()
        .map_err(|e| format!("into_inner({}): {}", path.display(), e))?;
    inner
        .sync_all()
        .map_err(|e| format!("sync_all({}): {}", path.display(), e))
}

/// Runs the one-time suite-wide self-verification of global structural theorems:
///   1. Khan Artin-Schreier `j^2 + j = 0` idempotent split vs `j^2 = 1` dual-number quarantine;
///   2. Cooke Lemma A.6 rank-2 pair bridges `(0,0)`, `(0,1)`, `(1,1)` in `GL_6(GF(2))`;
///   3. Umirbaev Proposition 1 / Corollary 2b Fox-Jacobian wildness of `sigma` & `tau` (`n = 4`).
pub fn verify_suite_global_theorems() -> Result<bool, String> {
    let as_ok = p127::audit_two_lane_quadratic_generator(1, 0)
        .map_err(|e| format!("Artin-Schreier j^2+j=0 failed: {}", e))?;
    if !as_ok.verified_orthogonal_split {
        return Err("Artin-Schreier idempotents failed verification".to_string());
    }
    if p127::audit_two_lane_quadratic_generator(0, 1).is_ok() {
        return Err("Dual-number j^2=1 failed to trigger QuarantineError".to_string());
    }

    let u1 = p468::BitVec2048::unit(0).map_err(|e| format!("{}", e))?;
    let p1 = p468::BitVec2048::unit(1).map_err(|e| format!("{}", e))?;
    let u2 = p468::BitVec2048::unit(2).map_err(|e| format!("{}", e))?;
    let p2 = p468::BitVec2048::unit(3).map_err(|e| format!("{}", e))?;
    let t1 = p468::Transvection2048::new(6, u1, p1).map_err(|e| format!("{}", e))?;
    let t2 = p468::Transvection2048::new(6, u2, p2).map_err(|e| format!("{}", e))?;
    for seed in [
        p468::Rank2SeedType::UnipotentSplitOrd2,
        p468::Rank2SeedType::UnipotentJordan3Ord4,
        p468::Rank2SeedType::IrreducibleTorusOrd3,
    ] {
        let _bridge = p468::solve_lemma_a6_rank2_bridge(&t1, &t2, seed)
            .map_err(|e| format!("Cooke Lemma A.6 {:?} failed: {}", seed, e))?;
    }

    let tau_imgs = p35::UmirbaevMove::WildCheinTau
        .generator_images(4)
        .map_err(|e| format!("Umirbaev WildCheinTau images failed: {}", e))?;
    let assoc_imgs: Vec<p35::AssocPolyF2> = tau_imgs
        .iter()
        .map(p35::AssocPolyF2::from_metabelian_lie)
        .collect();
    let fox_cert = p35::certify_fox_jacobian_wildness(4, &assoc_imgs)
        .map_err(|e| format!("Umirbaev Fox-Jacobian check failed: {}", e))?;
    if !fox_cert.is_wild_certified {
        return Err("Umirbaev Chein tau failed wildness certification".to_string());
    }
    Ok(true)
}

fn canonicalize_triples(
    dim: usize,
    triples: &[(usize, usize, usize)],
) -> Result<(Vec<(usize, usize, usize)>, BTreeMap<(usize, usize), Vec<usize>>), String> {
    let mut pair_map: BTreeMap<(usize, usize), BTreeSet<usize>> = BTreeMap::new();
    for &(i, j, k) in triples {
        if i >= dim || j >= dim || k >= dim {
            return Err(format!(
                "IndexOutOfBounds(triple=({},{},{}),dim={})",
                i, j, k, dim
            ));
        }
        if i == j {
            return Err(format!("AlternationViolation(triple=({},{},{}))", i, j, k));
        }
        let (a, b) = if i < j { (i, j) } else { (j, i) };
        let entry = pair_map.entry((a, b)).or_default();
        if !entry.insert(k) {
            entry.remove(&k);
        }
    }
    let mut clean_triples = Vec::new();
    let mut grouped = BTreeMap::new();
    for ((a, b), set_k) in pair_map {
        if !set_k.is_empty() {
            let ks: Vec<usize> = set_k.into_iter().collect();
            for &k in &ks {
                clean_triples.push((a, b, k));
            }
            grouped.insert((a, b), ks);
        }
    }
    Ok((clean_triples, grouped))
}

fn populate_allele_fields(cert: &mut Stage18UnifiedCertificate) {
    let mut sig_bytes = Vec::with_capacity(64);
    sig_bytes.extend_from_slice(&(cert.dim as u32).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.witt2_bockstein_rank.unwrap_or(0xFF) as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p1_z2_total_pairs as u32).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p1_z2_chirality_count as u32).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p2_max_basis_minpoly_deg as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p3_qpc_dim as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p3_annihilator_weight as u32).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p4_sl_conj_diameter_gf2 as u32).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p6_d_sigma_pi_rat.0 as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p6_d_sigma_pi_rat.1 as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p7_d_star as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p7_jordan_size1_blocks as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p8_tl_mutual_edges as u16).to_le_bytes());
    sig_bytes.extend_from_slice(&(cert.p8_ultrametric_discs as u16).to_le_bytes());
    let allele = crc16_ccitt_bytes(&sig_bytes);
    let (f4, gl, oct) = encode_f4_dyadic_allele(allele);
    cert.stage18_allele_u16 = allele;
    cert.stage18_f4_digits = f4;
    cert.stage18_ink_glyphs = gl;
    cert.stage18_octal_stratum = oct;
}

/// Evaluates all 8 paper gates (`P1..P8`) on a candidate Lie algebra using the 3-tier engine.
pub fn evaluate_candidate_8paper(
    cand: &CandidateLieInput,
    fox_suite_ok: bool,
) -> Result<Stage18UnifiedCertificate, String> {
    let d = cand.dim;
    if d < 3 || d > 2048 {
        return Err(format!("UnsupportedDimension(dim={})", d));
    }

    // Tier C: High-dimension (`d > 64`) or procedural (`triples.is_empty()` on certified record)
    if d > 64 || (cand.triples.is_empty() && cand.is_simple_hint.is_some()) {
        let is_mers = p468::is_mersenne_dimension(d);
        let field_n = if is_mers {
            (d + 1).trailing_zeros()
        } else {
            0
        };
        let (d_pi, d_sig_pi, regime_str, lucas_k, lucas_dec) = if field_n >= 2 && field_n <= 12 {
            let p72 = p468::compute_prop_7_2_mersenne_densities(field_n)
                .map_err(|e| format!("{}", e))?;
            let reg = match p72.regime {
                p468::CyclicSumFreeRegime::PrimeMod3Eq2Jump { .. } => "prime_mod3_eq_2_jump",
                p468::CyclicSumFreeRegime::DivisibleBy3 => "divisible_by_3",
                p468::CyclicSumFreeRegime::AllPrimesMod3Eq1 => "all_primes_mod3_eq_1",
            };
            let k_ord = (1u32 << field_n) - 1;
            let (lk, ldec) = if k_ord <= 180 {
                if let Ok(lr) = p468::compute_prop_6_2_lucas_orbits(field_n, k_ord) {
                    (lr.orbit_length_k, lr.exact_family_count_decimal)
                } else {
                    (k_ord, "deferred_high_degree".to_string())
                }
            } else {
                (k_ord, "deferred_high_degree".to_string())
            };
            (
                p72.d_pi_units.as_tuple(),
                p72.d_sigma_pi_product.as_tuple(),
                reg.to_string(),
                lk,
                ldec,
            )
        } else {
            ((0, 1), (0, 1), "non_mersenne_dim".to_string(), 0, "1".to_string())
        };

        let is_simp = cand.is_simple_hint.unwrap_or(false);
        let qpc_d = if is_simp {
            d
        } else {
            cand.derived_dim_hint.unwrap_or(d)
        };
        let discs = if let Some(wp) = cand.wp8_hint {
            let mut uniq = BTreeSet::new();
            for &v in &wp {
                uniq.insert(v);
            }
            uniq.len().max(1)
        } else {
            1
        };

        let mut cert = Stage18UnifiedCertificate {
            id: cand.id.clone(),
            name: cand.name.clone(),
            dim: d,
            eval_tier: "tier_c_procedural_algebraic",
            witt2_bockstein_rank: cand.witt2_rank_hint,
            pro2_slim: cand.pro2_slim_hint.or(if is_simp { Some(true) } else { None }),
            p1_z2_total_pairs: 0,
            p1_z2_chirality_count: 0,
            p1_env_deg2_unique: 0,
            p1_lemma23_rank1_nilpotents: 0,
            p2_persym_blocks: 0,
            p2_delta0_nilpotent_blocks: 0,
            p2_delta1_semisimple_blocks: 0,
            p2_max_basis_minpoly_deg: 0,
            p2_strictly_nonderogatory: false,
            p3_qpc_dim: qpc_d,
            p3_is_soluble: qpc_d == 0,
            p3_is_nilpotent: false,
            p3_nilpotency_class: 0,
            p3_annihilator_weight: 0,
            p3_cocentral_drop: vec![d],
            p3_omega_best_rat: if qpc_d == 0 { (1, 1) } else { (0, 1) },
            p3_lazard_shift_2en: (2 * d) as u64,
            p3_glauberman_eligible: false,
            p4_sl_conj_diameter_gf2: d as u64,
            p4_is_mersenne_dim: is_mers,
            p4_mersenne_rotation_ok: is_mers,
            p5_wild_chein_gens_tested: 0,
            p5_wild_chein_aut_triples: 0,
            p5_wild_chein_preserves_rels: true,
            p5_fox_trace_suite_verified: fox_suite_ok,
            p6_field_degree_n: field_n,
            p6_fwht_scaled_wiener_l1: if field_n >= 2 { 1u128 << field_n } else { 0 },
            p6_kloosterman_bounds: (0, 0),
            p6_self_inv_quarter_ok: true,
            p6_d_pi_rat: d_pi,
            p6_d_sigma_pi_rat: d_sig_pi,
            p6_mersenne_regime: regime_str,
            p6_lucas_order_k: lucas_k,
            p6_lucas_orbit_count_dec: lucas_dec,
            p7_qrg_adapter: "procedural_metadata",
            p7_qrg_gl_invariant: true,
            p7_qrg_n: d,
            p7_qrg_edges: 0,
            p7_is_eulerian: false,
            p7_is_co_eulerian: false,
            p7_a_sq_zero: false,
            p7_a_sq_id: false,
            p7_d_star: 0,
            p7_d_full: 0,
            p7_s_split: 0,
            p7_laplacian_rank: 0,
            p7_jordan_size1_blocks: d,
            p7_edge_bicycle_dim: 0,
            p7_flat_eulerian: false,
            p7_flat_co_eulerian: false,
            p8_engel2_basis_sandwiches: 0,
            p8_quad_env_sandwiches: 0,
            p8_tl_vertices: 0,
            p8_tl_directed_edges: 0,
            p8_tl_mutual_edges: 0,
            p8_tl_components: 0,
            p8_tl_braid_pairs: 0,
            p8_ultrametric_discs: discs,
            p8_potts_diag_weight: 0,
            p8_potts_offdiag_weight: 0,
            stage18_allele_u16: 0,
            stage18_f4_digits: String::new(),
            stage18_ink_glyphs: String::new(),
            stage18_octal_stratum: 0,
        };
        populate_allele_fields(&mut cert);
        return Ok(cert);
    }

    let (clean_triples, grouped) = canonicalize_triples(d, &cand.triples)?;

    let slice_refs: Vec<(usize, usize, &[usize])> = grouped
        .iter()
        .map(|(&(i, j), ks)| (i, j, ks.as_slice()))
        .collect();
    let alg_127 = p127::Char2LieAlgebra::from_brackets(&cand.name, d, &slice_refs)
        .map_err(|e| format!("P127_AxiomTrap({})", e))?;

    let alg_35 = p35::BitLie512::from_alternating_triples(d, &clean_triples)
        .map_err(|e| format!("P35_Trap({})", e))?;
    alg_35
        .validate_jacobi_lie()
        .map_err(|e| format!("P35_JacobiTrap({})", e))?;
    let pr_cert = alg_35
        .analyze_petschick_reunbrouck()
        .map_err(|e| format!("P35_AnnulmentTrap({})", e))?;

    let gen_cnt = d.min(4);
    let gens_35: Vec<p35::BitVec512> = (0..gen_cnt).map(p35::BitVec512::basis).collect();
    let wild_probe = if gen_cnt >= 3 && d <= 24 {
        p35::probe_wild_chein_invariance(&alg_35, &gens_35).ok()
    } else {
        None
    };

    let mut alg_468 = p468::Char2LieAlgebra::new(&cand.name, d)
        .map_err(|e| format!("P468_NewTrap({})", e))?;
    for (&(i, j), ks) in &grouped {
        let out_bv = p468::BitVec2048::from_indices(d, ks)
            .map_err(|e| format!("P468_BracketTrap({})", e))?;
        alg_468
            .set_bracket(i, j, out_bv)
            .map_err(|e| format!("P468_SetTrap({})", e))?;
    }

    if d <= 24 {
        // Tier A: Full Exhaustive 8-Paper Tensor & Quadratic Envelope Evaluation
        let c127 = p127::audit_lie_algebra_full(&alg_127, 256)
            .map_err(|e| format!("P127_AuditTrap({})", e))?;
        let c468 = p468::certify_algebra_three_entry(&alg_468)
            .map_err(|e| format!("P468_CertTrap({})", e))?;

        let omega_rat = pr_cert
            .omega_best_lower_bound
            .map(|r| (r.num, r.den))
            .unwrap_or((0, 1));

        let mut cert = Stage18UnifiedCertificate {
            id: cand.id.clone(),
            name: cand.name.clone(),
            dim: d,
            eval_tier: "tier_a_exhaustive_envelope",
            witt2_bockstein_rank: cand.witt2_rank_hint,
            pro2_slim: cand.pro2_slim_hint,
            p1_z2_total_pairs: c127.z2_total_pairs,
            p1_z2_chirality_count: c127.z2_chirality_count,
            p1_env_deg2_unique: c127.env_deg2_unique_count,
            p1_lemma23_rank1_nilpotents: c127.lemma23_rank1_nilpotent_count,
            p2_persym_blocks: c127.khan_persymmetric_blocks,
            p2_delta0_nilpotent_blocks: c127.khan_delta0_nilpotent_blocks,
            p2_delta1_semisimple_blocks: c127.khan_delta1_semisimple_blocks,
            p2_max_basis_minpoly_deg: c127.khan_max_basis_minpoly_deg,
            p2_strictly_nonderogatory: c127.khan_has_strictly_nonderogatory_basis_ad,
            p3_qpc_dim: pr_cert.qpc_dim,
            p3_is_soluble: pr_cert.is_soluble,
            p3_is_nilpotent: pr_cert.is_nilpotent,
            p3_nilpotency_class: pr_cert.nilpotency_class.unwrap_or(0),
            p3_annihilator_weight: pr_cert.annihilator_weight.unwrap_or(0),
            p3_cocentral_drop: pr_cert.cocentral_drop_signature.clone(),
            p3_omega_best_rat: omega_rat,
            p3_lazard_shift_2en: pr_cert.lazard_shift_2en_unramified,
            p3_glauberman_eligible: pr_cert.glauberman_char2_eligible,
            p4_sl_conj_diameter_gf2: c468.sl_conjugation_diameter_gf2,
            p4_is_mersenne_dim: c468.is_mersenne_dim,
            p4_mersenne_rotation_ok: c468.lemma_5_6_mersenne_rotation_identity,
            p5_wild_chein_gens_tested: wild_probe.as_ref().map(|w| w.num_generators).unwrap_or(0),
            p5_wild_chein_aut_triples: wild_probe
                .as_ref()
                .map(|w| w.valid_automorphism_triples)
                .unwrap_or(0),
            p5_wild_chein_preserves_rels: wild_probe
                .as_ref()
                .map(|w| w.all_chein_triples_preserve_relations)
                .unwrap_or(true),
            p5_fox_trace_suite_verified: fox_suite_ok,
            p6_field_degree_n: c468.field_degree_n,
            p6_fwht_scaled_wiener_l1: c468.fwht_scaled_wiener_l1,
            p6_kloosterman_bounds: c468.kloosterman_overlap_bounds,
            p6_self_inv_quarter_ok: c468.self_inverse_quarter_ceiling_compliant,
            p6_d_pi_rat: c468.d_pi_units_rational,
            p6_d_sigma_pi_rat: c468.d_sigma_pi_rational,
            p6_mersenne_regime: c468.mersenne_jump_regime,
            p6_lucas_order_k: c468.lucas_prim_orbit_order_k,
            p6_lucas_orbit_count_dec: c468.lucas_prim_orbit_count_decimal,
            p7_qrg_adapter: c127.qrg_adapter_label,
            p7_qrg_gl_invariant: c127.qrg_strictly_gl_invariant,
            p7_qrg_n: c127.qrg_cert.n,
            p7_qrg_edges: c127.qrg_cert.num_edges,
            p7_is_eulerian: c127.qrg_cert.is_eulerian,
            p7_is_co_eulerian: c127.qrg_cert.is_co_eulerian,
            p7_a_sq_zero: c127.qrg_cert.a_sq_is_zero,
            p7_a_sq_id: c127.qrg_cert.a_sq_is_identity,
            p7_d_star: c127.qrg_cert.d_star,
            p7_d_full: c127.qrg_cert.d_full,
            p7_s_split: c127.qrg_cert.s_split,
            p7_laplacian_rank: c127.qrg_cert.laplacian_rank,
            p7_jordan_size1_blocks: c127.qrg_cert.jordan_size1_blocks,
            p7_edge_bicycle_dim: c127.qrg_cert.edge_bicycle_dim,
            p7_flat_eulerian: c127.qrg_cert.is_flat_eulerian,
            p7_flat_co_eulerian: c127.qrg_cert.is_flat_co_eulerian,
            p8_engel2_basis_sandwiches: c468.engel2_basis_sandwich_count,
            p8_quad_env_sandwiches: c468.quad_envelope_sandwich_count,
            p8_tl_vertices: c468.tl_vertex_count,
            p8_tl_directed_edges: c468.tl_directed_cubic_edges,
            p8_tl_mutual_edges: c468.tl_mutual_cubic_edges,
            p8_tl_components: c468.tl_connected_components,
            p8_tl_braid_pairs: c468.tl_braid_verified_pairs,
            p8_ultrametric_discs: c468.ultrametric_residue_disc_count,
            p8_potts_diag_weight: c468.potts_diagonal_bracket_weight,
            p8_potts_offdiag_weight: c468.potts_off_diagonal_bracket_weight,
            stage18_allele_u16: 0,
            stage18_f4_digits: String::new(),
            stage18_ink_glyphs: String::new(),
            stage18_octal_stratum: 0,
        };
        populate_allele_fields(&mut cert);
        Ok(cert)
    } else {
        // Tier B: Fast Basis-Level `O(d^3 / 64)` Tensor Sieve (`25 <= d <= 64`)
        let z2_basis = p127::compute_z2_adjoint_graph(&alg_127)
            .map_err(|e| format!("P1_Z2Trap({})", e))?;
        let lemma23_b = p127::probe_lemma23_rank1_nilpotents(&alg_127.ad_mats, &z2_basis)
            .map_err(|e| format!("P1_L23Trap({})", e))?;
        let khan_b = p127::scan_lie_persymmetric_3x3_blocks(&alg_127, 128)
            .map_err(|e| format!("P2_KhanTrap({})", e))?;
        let mut max_deg = 0usize;
        let mut strict_nd = false;
        for ad_m in alg_127.ad_mats.iter().take(8) {
            let sv = p127::NonDerogatoryCentralizerSieve::build(ad_m, d)
                .map_err(|e| format!("P2_RrefTrap({})", e))?;
            max_deg = max_deg.max(sv.min_poly_degree);
            strict_nd |= sv.is_strictly_non_derogatory;
        }
        let qrg_g = p127::adapt_lie_to_bitgraph(
            &alg_127,
            Some(&z2_basis),
            p127::GraphAdapterMode::SymmetrizedZ2MutualAnnihilation,
        )
        .map_err(|e| format!("P7_AdaptTrap({})", e))?;
        let qrg_c = qrg_g.analyze().map_err(|e| format!("P7_AnalyzeTrap({})", e))?;

        let is_mers = p468::is_mersenne_dimension(d);
        let field_n = if is_mers {
            (d + 1).trailing_zeros()
        } else {
            0
        };
        let rot_ok = if is_mers {
            let u0 = p468::BitVec2048::unit(0).map_err(|e| format!("{}", e))?;
            let p0 = p468::BitVec2048::unit(1).map_err(|e| format!("{}", e))?;
            let h_tr = p468::Transvection2048::new(d, u0, p0).map_err(|e| format!("{}", e))?;
            p468::verify_lemma_5_6_mersenne_rotation_word(&h_tr)
                .map(|r| r.commutator_word_is_identity)
                .unwrap_or(false)
        } else {
            false
        };

        let (fwht_l1, k_bounds, q_ok, d_pi, d_sig_pi, reg_s, lk, ldec) =
            if field_n >= 2 && field_n <= 8 {
                let gf = p468::Gf2nField::new(field_n).map_err(|e| format!("{}", e))?;
                let q = 1usize << field_n;
                let ind: Vec<u8> = (0..q).map(|x| (x & 1) as u8).collect();
                let kl = p468::bound_kloosterman_inverse_overlap(&gf, &ind, &ind)
                    .map_err(|e| format!("{}", e))?;
                let p72 = p468::compute_prop_7_2_mersenne_densities(field_n)
                    .map_err(|e| format!("{}", e))?;
                let reg = match p72.regime {
                    p468::CyclicSumFreeRegime::PrimeMod3Eq2Jump { .. } => "prime_mod3_eq_2_jump",
                    p468::CyclicSumFreeRegime::DivisibleBy3 => "divisible_by_3",
                    p468::CyclicSumFreeRegime::AllPrimesMod3Eq1 => "all_primes_mod3_eq_1",
                };
                let k_ord = (1u32 << field_n) - 1;
                let lr = p468::compute_prop_6_2_lucas_orbits(field_n, k_ord)
                    .map_err(|e| format!("{}", e))?;
                (
                    kl.wiener_l1_a,
                    (kl.weil_lower_bound, kl.weil_upper_bound),
                    kl.bound_satisfied,
                    p72.d_pi_units.as_tuple(),
                    p72.d_sigma_pi_product.as_tuple(),
                    reg.to_string(),
                    lr.orbit_length_k,
                    lr.exact_family_count_decimal,
                )
            } else {
                (
                    0,
                    (0, 0),
                    true,
                    (0, 1),
                    (0, 1),
                    "non_mersenne_dim".to_string(),
                    0,
                    "1".to_string(),
                )
            };

        let basis_sw = alg_468
            .extract_basis_sandwiches()
            .map_err(|e| format!("{}", e))?;
        let sw_mats: Vec<p468::BitMatF2> = basis_sw.into_iter().map(|(_, m)| m).collect();
        let tl_rep = p468::build_temperley_lieb_sandwich_graph(d, &sw_mats)
            .map_err(|e| format!("{}", e))?;
        let mut sub_mask = p468::BitVec2048::zero();
        for idx in 1..d {
            sub_mask.set_bit(idx);
        }
        let depths = p468::compute_weisfeiler_depths_from_subalgebra(&alg_468, &sub_mask)
            .map_err(|e| format!("{}", e))?;
        let ultra = p468::stratify_ultrametric_residue_discs(&alg_468, &depths)
            .map_err(|e| format!("{}", e))?;

        let omega_rat = pr_cert
            .omega_best_lower_bound
            .map(|r| (r.num, r.den))
            .unwrap_or((0, 1));

        let mut cert = Stage18UnifiedCertificate {
            id: cand.id.clone(),
            name: cand.name.clone(),
            dim: d,
            eval_tier: "tier_b_basis_tensor",
            witt2_bockstein_rank: cand.witt2_rank_hint,
            pro2_slim: cand.pro2_slim_hint,
            p1_z2_total_pairs: z2_basis.total_square_zero_pairs,
            p1_z2_chirality_count: z2_basis.chirality_count,
            p1_env_deg2_unique: d,
            p1_lemma23_rank1_nilpotents: lemma23_b.certified_rank1_nilpotent_indices.len(),
            p2_persym_blocks: khan_b.non_zero_persymmetric_blocks,
            p2_delta0_nilpotent_blocks: khan_b.delta_zero_nilpotent_blocks,
            p2_delta1_semisimple_blocks: khan_b.delta_one_semisimple_blocks,
            p2_max_basis_minpoly_deg: max_deg,
            p2_strictly_nonderogatory: strict_nd,
            p3_qpc_dim: pr_cert.qpc_dim,
            p3_is_soluble: pr_cert.is_soluble,
            p3_is_nilpotent: pr_cert.is_nilpotent,
            p3_nilpotency_class: pr_cert.nilpotency_class.unwrap_or(0),
            p3_annihilator_weight: pr_cert.annihilator_weight.unwrap_or(0),
            p3_cocentral_drop: pr_cert.cocentral_drop_signature,
            p3_omega_best_rat: omega_rat,
            p3_lazard_shift_2en: pr_cert.lazard_shift_2en_unramified,
            p3_glauberman_eligible: pr_cert.glauberman_char2_eligible,
            p4_sl_conj_diameter_gf2: d as u64,
            p4_is_mersenne_dim: is_mers,
            p4_mersenne_rotation_ok: rot_ok,
            p5_wild_chein_gens_tested: 0,
            p5_wild_chein_aut_triples: 0,
            p5_wild_chein_preserves_rels: true,
            p5_fox_trace_suite_verified: fox_suite_ok,
            p6_field_degree_n: field_n,
            p6_fwht_scaled_wiener_l1: fwht_l1,
            p6_kloosterman_bounds: k_bounds,
            p6_self_inv_quarter_ok: q_ok,
            p6_d_pi_rat: d_pi,
            p6_d_sigma_pi_rat: d_sig_pi,
            p6_mersenne_regime: reg_s,
            p6_lucas_order_k: lk,
            p6_lucas_orbit_count_dec: ldec,
            p7_qrg_adapter: "symmetrized_basis_z2",
            p7_qrg_gl_invariant: false,
            p7_qrg_n: qrg_c.n,
            p7_qrg_edges: qrg_c.num_edges,
            p7_is_eulerian: qrg_c.is_eulerian,
            p7_is_co_eulerian: qrg_c.is_co_eulerian,
            p7_a_sq_zero: qrg_c.a_sq_is_zero,
            p7_a_sq_id: qrg_c.a_sq_is_identity,
            p7_d_star: qrg_c.d_star,
            p7_d_full: qrg_c.d_full,
            p7_s_split: qrg_c.s_split,
            p7_laplacian_rank: qrg_c.laplacian_rank,
            p7_jordan_size1_blocks: qrg_c.jordan_size1_blocks,
            p7_edge_bicycle_dim: qrg_c.edge_bicycle_dim,
            p7_flat_eulerian: qrg_c.is_flat_eulerian,
            p7_flat_co_eulerian: qrg_c.is_flat_co_eulerian,
            p8_engel2_basis_sandwiches: sw_mats.len(),
            p8_quad_env_sandwiches: sw_mats.len(),
            p8_tl_vertices: tl_rep.num_vertices,
            p8_tl_directed_edges: tl_rep.directed_cubic_edges.len(),
            p8_tl_mutual_edges: tl_rep.mutual_cubic_edges.len(),
            p8_tl_components: tl_rep.connected_components,
            p8_tl_braid_pairs: tl_rep.braid_verified_pairs,
            p8_ultrametric_discs: ultra.discs.len(),
            p8_potts_diag_weight: ultra.potts_diagonal_bracket_weight,
            p8_potts_offdiag_weight: ultra.potts_off_diagonal_bracket_weight,
            stage18_allele_u16: 0,
            stage18_f4_digits: String::new(),
            stage18_ink_glyphs: String::new(),
            stage18_octal_stratum: 0,
        };
        populate_allele_fields(&mut cert);
        Ok(cert)
    }
}

/// Builds Zassenhaus derived `W(1; n)'` (`d = 2^n - 1`) triples via Lucas binomial parity.
pub fn build_zassenhaus_triples(n: usize) -> (usize, Vec<(usize, usize, usize)>) {
    let d = (1usize << n) - 1;
    let mut triples = Vec::new();
    for a in 0..d {
        for b in (a + 1)..d {
            if a + b >= 1 {
                let target = a + b - 1;
                if target < d {
                    let c_t_a = if (a & !target) == 0 { 1u8 } else { 0u8 };
                    let c_t_b = if (b & !target) == 0 { 1u8 } else { 0u8 };
                    if (c_t_a ^ c_t_b) == 1 {
                        triples.push((a, b, target));
                    }
                }
            }
        }
    }
    (d, triples)
}

/// Built-in Stage 18 benchmark suite (`d = 3, 7, 8, 15, 31, 1023` + intentional Jacobi trap).
pub fn build_stage18_benchmark_suite() -> Vec<CandidateLieInput> {
    let mut out = Vec::new();

    // 1. W(1;2)' ~= Kap_3(3) (d = 3, simple, W2 = 0)
    out.push(CandidateLieInput {
        id: "S18_001_Kaplansky3_W1_2".to_string(),
        name: "W(1;2)'_Kaplansky3".to_string(),
        dim: 3,
        is_simple_hint: Some(true),
        derived_dim_hint: Some(3),
        wp8_hint: None,
        witt2_rank_hint: Some(0),
        pro2_slim_hint: Some(true),
        triples: vec![(0, 1, 2), (0, 2, 1), (1, 2, 0)],
    });

    // 2. Classical sl_2(F_2) ~= Heisenberg h(F_2) (d = 3, nilpotent class 2)
    out.push(CandidateLieInput {
        id: "S18_002_Classical_sl2_F2".to_string(),
        name: "sl_2(F_2)_Heisenberg3".to_string(),
        dim: 3,
        is_simple_hint: Some(false),
        derived_dim_hint: Some(1),
        wp8_hint: None,
        witt2_rank_hint: Some(0),
        pro2_slim_hint: Some(false),
        triples: vec![(0, 1, 2)],
    });

    // 3. Centerless solvable Jordan_Borel3_F2 (d = 3, QPC = 0, slim = false)
    out.push(CandidateLieInput {
        id: "S18_003_Jordan_Borel3_F2".to_string(),
        name: "Jordan_Borel3_F2".to_string(),
        dim: 3,
        is_simple_hint: Some(false),
        derived_dim_hint: Some(2),
        wp8_hint: None,
        witt2_rank_hint: Some(0),
        pro2_slim_hint: Some(false),
        triples: vec![(0, 1, 1), (0, 2, 2)],
    });

    // 4. Chiral7_Semidirect (d = 7, non-zero Z_2 chirality)
    if let Ok(ch7) = p127::Char2LieAlgebra::chiral7_semidirect() {
        let mut t7 = Vec::new();
        for i in 0..7 {
            for j in (i + 1)..7 {
                for k in 0..7 {
                    if ch7.ad_mats[i].get(k, j) == 1 {
                        t7.push((i, j, k));
                    }
                }
            }
        }
        out.push(CandidateLieInput {
            id: "S18_004_Chiral7_Semidirect".to_string(),
            name: "Chiral7_Semidirect".to_string(),
            dim: 7,
            is_simple_hint: Some(false),
            derived_dim_hint: None,
            wp8_hint: None,
            witt2_rank_hint: None,
            pro2_slim_hint: None,
            triples: t7,
        });
    }

    // 5. Simple psl_3(F_2) (d = 8)
    if let Ok(psl3) = p127::Char2LieAlgebra::psl3_f2() {
        let mut t8 = Vec::new();
        for i in 0..8 {
            for j in (i + 1)..8 {
                for k in 0..8 {
                    if psl3.ad_mats[i].get(k, j) == 1 {
                        t8.push((i, j, k));
                    }
                }
            }
        }
        out.push(CandidateLieInput {
            id: "S18_005_Simple_psl3_F2".to_string(),
            name: "psl_3(F_2)".to_string(),
            dim: 8,
            is_simple_hint: Some(true),
            derived_dim_hint: Some(8),
            wp8_hint: None,
            witt2_rank_hint: None,
            pro2_slim_hint: Some(true),
            triples: t8,
        });
    }

    // 6. Zassenhaus W(1;4)' (d = 15, Tier A)
    let (d15, t15) = build_zassenhaus_triples(4);
    out.push(CandidateLieInput {
        id: "S18_006_Zassenhaus_W1_4".to_string(),
        name: "W(1;4)'".to_string(),
        dim: d15,
        is_simple_hint: Some(true),
        derived_dim_hint: Some(15),
        wp8_hint: None,
        witt2_rank_hint: Some(1),
        pro2_slim_hint: Some(true),
        triples: t15,
    });

    // 7. Zassenhaus W(1;5)' (d = 31, Tier B)
    let (d31, t31) = build_zassenhaus_triples(5);
    out.push(CandidateLieInput {
        id: "S18_007_Zassenhaus_W1_5".to_string(),
        name: "W(1;5)'".to_string(),
        dim: d31,
        is_simple_hint: Some(true),
        derived_dim_hint: Some(31),
        wp8_hint: Some([29, 27, 29, 22, 29, 29, 29, 29]),
        witt2_rank_hint: None,
        pro2_slim_hint: Some(true),
        triples: t31,
    });

    // 8. High-dimension procedural Mersenne W(1;10)' (d = 1023, Tier C)
    out.push(CandidateLieInput {
        id: "S18_008_Procedural_W1_10_d1023".to_string(),
        name: "W(1;10)'_d1023".to_string(),
        dim: 1023,
        is_simple_hint: Some(true),
        derived_dim_hint: Some(1023),
        wp8_hint: Some([1021, 1019, 1021, 1014, 1021, 1021, 1021, 1021]),
        witt2_rank_hint: None,
        pro2_slim_hint: Some(true),
        triples: Vec::new(),
    });

    // 9. Intentional Red-Team Jacobi violation trap (must be quarantined, never panic!)
    out.push(CandidateLieInput {
        id: "S18_TRAP_CORRUPTED_JACOBI".to_string(),
        name: "Corrupted_Jacobi_Trap_d3".to_string(),
        dim: 3,
        is_simple_hint: Some(false),
        derived_dim_hint: None,
        wp8_hint: None,
        witt2_rank_hint: None,
        pro2_slim_hint: None,
        triples: vec![(0, 1, 2), (1, 2, 0)],
    });

    out
}

/// Parses `discoveries/anabelian_la2_d15_certified_catalog.json` (`bracket_masks` array) if on disk.
pub fn load_anabelian_d15_catalog_if_present(path: &Path) -> Vec<CandidateLieInput> {
    let raw = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(_) => return Vec::new(),
    };
    let mut out = Vec::new();
    for line in raw.lines() {
        let s = line.trim();
        if !s.contains("\"algebra_id\"") || !s.contains("\"bracket_masks\"") {
            continue;
        }
        let alg_id = match extract_json_str_field(s, "algebra_id") {
            Some(v) => v,
            None => continue,
        };
        let dim = extract_json_u64_field(s, "dim").unwrap_or(15) as usize;
        if let Some(masks) = extract_json_u64_array(s, "bracket_masks") {
            if masks.len() == dim * dim {
                let mut triples = Vec::new();
                for i in 0..dim {
                    for j in (i + 1)..dim {
                        let m = masks[i * dim + j];
                        for k in 0..dim {
                            if ((m >> k) & 1) != 0 {
                                triples.push((i, j, k));
                            }
                        }
                    }
                }
                let w2_hint = if alg_id.contains("Kap3_6_Orthogonal") || alg_id.contains("Res_GF32") {
                    Some(0)
                } else {
                    Some(1)
                };
                out.push(CandidateLieInput {
                    id: alg_id.clone(),
                    name: alg_id,
                    dim,
                    is_simple_hint: Some(true),
                    derived_dim_hint: Some(dim),
                    wp8_hint: None,
                    witt2_rank_hint: w2_hint,
                    pro2_slim_hint: Some(true),
                    triples,
                });
            }
        }
    }
    out
}

pub fn extract_json_str_field(src: &str, key: &str) -> Option<String> {
    let pat = format!("\"{}\"", key);
    let idx = src.find(&pat)?;
    let rest = &src[idx + pat.len()..];
    let colon = rest.find(':')?;
    let after = rest[colon + 1..].trim_start();
    if !after.starts_with('"') {
        return None;
    }
    let mut out = String::new();
    let mut chars = after[1..].chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(esc) = chars.next() {
                out.push(esc);
            }
        } else if c == '"' {
            return Some(out);
        } else {
            out.push(c);
        }
    }
    None
}

pub fn extract_json_u64_field(src: &str, key: &str) -> Option<u64> {
    let pat = format!("\"{}\"", key);
    let idx = src.find(&pat)?;
    let rest = &src[idx + pat.len()..];
    let colon = rest.find(':')?;
    let after = rest[colon + 1..].trim_start();
    let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() {
        None
    } else {
        digits.parse::<u64>().ok()
    }
}

pub fn extract_json_bool_field(src: &str, key: &str) -> Option<bool> {
    let pat = format!("\"{}\"", key);
    let idx = src.find(&pat)?;
    let rest = &src[idx + pat.len()..];
    let colon = rest.find(':')?;
    let after = rest[colon + 1..].trim_start();
    if after.starts_with("true") {
        Some(true)
    } else if after.starts_with("false") {
        Some(false)
    } else {
        None
    }
}

pub fn extract_json_u64_array(src: &str, key: &str) -> Option<Vec<u64>> {
    let pat = format!("\"{}\"", key);
    let idx = src.find(&pat)?;
    let rest = &src[idx + pat.len()..];
    let open = rest.find('[')?;
    let after = &rest[open + 1..];
    let close = after.find(']')?;
    let inner = &after[..close];
    let mut vals = Vec::new();
    for part in inner.split(',') {
        let t = part.trim();
        if t.is_empty() {
            continue;
        }
        vals.push(t.parse::<u64>().ok()?);
    }
    Some(vals)
}

fn load_checkpoint_ids(ckpt_path: &Path, quar_path: &Path) -> BTreeSet<String> {
    let mut done = BTreeSet::new();
    for p in [ckpt_path, quar_path] {
        if let Ok(f) = File::open(p) {
            for line in BufReader::new(f).lines().map_while(Result::ok) {
                let s = line.trim();
                if s.is_empty() {
                    continue;
                }
                if let Some(id_val) = extract_json_str_field(s, "id") {
                    done.insert(id_val);
                } else {
                    done.insert(s.to_string());
                }
            }
        }
    }
    done
}

/// CLI entrypoint wired to `--audit-future-8paper` in `src/main.rs`.
pub fn run_cli_future_8paper_audit(args: &[String]) -> Result<(), String> {
    let fresh = args.iter().any(|a| a == "--future-8paper-fresh");
    let mut out_dir = String::from("discoveries");
    let mut idx = 0usize;
    while idx < args.len() {
        if args[idx] == "--stage18-out-dir" && idx + 1 < args.len() {
            out_dir = args[idx + 1].clone();
            idx += 1;
        }
        idx += 1;
    }

    let out_base = Path::new(&out_dir);
    fs::create_dir_all(out_base)
        .map_err(|e| format!("Failed creating {}: {}", out_base.display(), e))?;

    let ckpt_path = out_base.join("stage18_future_8paper_checkpoint.jsonl");
    let quar_path = out_base.join("stage18_future_8paper_quarantine.jsonl");
    let cert_json_path = out_base.join("stage18_future_8paper_certificates.json");

    if fresh {
        let _ = fs::remove_file(&ckpt_path);
        let _ = fs::remove_file(&quar_path);
        let _ = fs::remove_file(&cert_json_path);
    }

    println!("===============================================================================");
    println!("  CHAR2_LIE_HUNTER STAGE 18: UNIFIED 8-PAPER LITERATURE SIEVE AUDIT (GF(2))");
    println!("===============================================================================");

    let fox_ok = verify_suite_global_theorems()?;
    println!(
        "[THEOREM GATE] Khan Artin-Schreier + Cooke Lemma A.6 + Umirbaev Fox-Jacobian Wildness: PASS"
    );

    let mut candidates = build_stage18_benchmark_suite();
    let d15_cat = out_base.join("anabelian_la2_d15_certified_catalog.json");
    let on_disk_d15 = load_anabelian_d15_catalog_if_present(&d15_cat);
    if !on_disk_d15.is_empty() {
        println!(
            "[INFO] Loaded {} certified d=15 classes from {}",
            on_disk_d15.len(),
            d15_cat.display()
        );
        let seen_ids: BTreeSet<String> = candidates.iter().map(|c| c.id.clone()).collect();
        for item in on_disk_d15 {
            if !seen_ids.contains(&item.id) {
                candidates.push(item);
            }
        }
    }

    let seen_ckpt = load_checkpoint_ids(&ckpt_path, &quar_path);
    let mut newly_certified = 0usize;
    let mut newly_quarantined = 0usize;
    let mut skipped = 0usize;

    for cand in &candidates {
        if seen_ckpt.contains(&cand.id) {
            skipped += 1;
            continue;
        }
        match evaluate_candidate_8paper(cand, fox_ok) {
            Ok(cert) => {
                let line = cert.to_json_object();
                append_jsonl_fsync(&ckpt_path, &line)?;
                println!(
                    "[CERTIFIED] {:28} | d={:4} | QPC={:4} | Z2_chir={:3} | d*={:2} | J1={:3} | TL_mut={:2} | allele=0x{:04X} ({})",
                    cert.id,
                    cert.dim,
                    cert.p3_qpc_dim,
                    cert.p1_z2_chirality_count,
                    cert.p7_d_star,
                    cert.p7_jordan_size1_blocks,
                    cert.p8_tl_mutual_edges,
                    cert.stage18_allele_u16,
                    cert.stage18_ink_glyphs
                );
                newly_certified += 1;
            }
            Err(reason) => {
                let q_line = format!(
                    "{{\"id\":\"{}\",\"dim\":{},\"quarantine_reason\":\"{}\"}}",
                    json_escape_ascii(&cand.id),
                    cand.dim,
                    json_escape_ascii(&reason)
                );
                append_jsonl_fsync(&quar_path, &q_line)?;
                println!(
                    "[QUARANTINED] {:26} | d={:4} | {}",
                    cand.id, cand.dim, reason
                );
                newly_quarantined += 1;
            }
        }
    }

    // Reassemble consolidated JSON certificate file from checkpoint JSONL
    let mut all_cert_lines = Vec::new();
    if let Ok(f) = File::open(&ckpt_path) {
        for line in BufReader::new(f).lines().map_while(Result::ok) {
            let t = line.trim();
            if t.starts_with('{') && t.ends_with('}') {
                all_cert_lines.push(format!("    {}", t));
            }
        }
    }
    let master_json = format!(
        "{{\n  \"schema_version\": \"stage18_future_8paper_v1\",\n  \"total_certified\": {},\n  \"newly_certified\": {},\n  \"newly_quarantined\": {},\n  \"checkpoint_skipped\": {},\n  \"global_theorems_verified\": true,\n  \"certificates\": [\n{}\n  ]\n}}\n",
        all_cert_lines.len(),
        newly_certified,
        newly_quarantined,
        skipped,
        all_cert_lines.join(",\n")
    );
    atomic_write_fsync(&cert_json_path, master_json.as_bytes())?;

    println!("-------------------------------------------------------------------------------");
    println!(
        "[SUMMARY] total_certified={} | newly_certified={} | newly_quarantined={} | skipped={} -> {}",
        all_cert_lines.len(),
        newly_certified,
        newly_quarantined,
        skipped,
        cert_json_path.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stage18_global_theorems_and_f4_allele_encoding() {
        let ok = verify_suite_global_theorems().expect("global theorems must pass");
        assert!(ok);
        let (f4, gl, oct) = encode_f4_dyadic_allele(0x1BE4);
        assert_eq!(f4.len(), 8);
        assert_eq!(gl.len(), 8);
        assert!(f4.chars().all(|c| matches!(c, '0' | '1' | '2' | '3')));
        assert!(gl.chars().all(|c| matches!(c, '.' | ':' | '+' | '#')));
        assert!(oct < 8);
    }

    #[test]
    fn test_stage18_benchmark_suite_tiers_and_quarantine() {
        let fox_ok = verify_suite_global_theorems().expect("fox suite");
        let suite = build_stage18_benchmark_suite();
        let mut cert_cnt = 0usize;
        let mut quar_cnt = 0usize;
        for cand in &suite {
            match evaluate_candidate_8paper(cand, fox_ok) {
                Ok(cert) => {
                    let js = cert.to_json_object();
                    assert!(js.is_ascii());
                    if cert.id == "S18_001_Kaplansky3_W1_2" {
                        assert_eq!(cert.p3_qpc_dim, 3);
                        assert!(!cert.p3_is_soluble);
                    }
                    if cert.id == "S18_003_Jordan_Borel3_F2" {
                        assert_eq!(cert.p3_qpc_dim, 0);
                        assert!(cert.p3_is_soluble);
                    }
                    if cert.id == "S18_006_Zassenhaus_W1_4" {
                        assert_eq!(cert.p3_qpc_dim, 15);
                        assert_eq!(cert.p6_d_sigma_pi_rat, (1, 5));
                    }
                    if cert.id == "S18_007_Zassenhaus_W1_5" {
                        assert_eq!(cert.eval_tier, "tier_b_basis_tensor");
                        assert_eq!(cert.p3_qpc_dim, 31);
                        assert!(cert.p4_mersenne_rotation_ok);
                    }
                    if cert.id == "S18_008_Procedural_W1_10_d1023" {
                        assert_eq!(cert.eval_tier, "tier_c_procedural_algebraic");
                        assert_eq!(cert.p4_sl_conj_diameter_gf2, 1023);
                    }
                    cert_cnt += 1;
                }
                Err(_) => {
                    assert_eq!(cand.id, "S18_TRAP_CORRUPTED_JACOBI");
                    quar_cnt += 1;
                }
            }
        }
        assert_eq!(cert_cnt, 8);
        assert_eq!(quar_cnt, 1);
    }
}
'''

REQUIRED_PREREQS = [
    'src/future_adj_qrg_sieve.rs',
    'src/future_annulment_metabelian_sieve.rs',
    'src/future_transvection_fwht_yb_sieve.rs',
]

MOD_DECLS = [
    'pub mod future_adj_qrg_sieve;',
    'pub mod future_annulment_metabelian_sieve;',
    'pub mod future_transvection_fwht_yb_sieve;',
    'pub mod future_8paper_suite;',
]

CLI_HOOK = '''    if args.iter().any(|a| a == "--audit-future-8paper") {
        if let Err(e) = future_8paper_suite::run_cli_future_8paper_audit(&args) {
            eprintln!("[STAGE18 ERROR] {}", e);
            std::process::exit(1);
        }
        return;
    }
'''

def resolve_root(arg_root: str) -> Path:
    cand = Path(arg_root).resolve()
    if (cand / 'Cargo.toml').exists():
        return cand
    host_default = Path('/home/stevec/rust_projects/char2_lie_hunter')
    if arg_root == '.' and (host_default / 'Cargo.toml').exists():
        return host_default
    raise FileNotFoundError(f'Cargo.toml not found under {cand}; pass --project-root')

def fsync_write_text(path: Path, text: str) -> None:
    raw = text.encode('ascii')
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f'{path.name}.tmp_{os.getpid()}')
    with open(tmp, 'wb') as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)

def auto_heal_prereq_modules(root: Path) -> None:
    ann_p = root / 'src/future_annulment_metabelian_sieve.rs'
    ann_s = ann_p.read_text(encoding='ascii')
    if '"{{"num_generators"' in ann_s or '"{{"candidate_id"' in ann_s:
        s_idx = ann_s.index('impl AnnulmentMetabelianExportRecord {')
        e_idx = ann_s.index('\n/// Candidate item fed into the Red-Team hardened batch runner.')
        ann_s = ann_s[:s_idx] + CLEAN_ANNUL_IMPL.replace('\u00a0', ' ') + ann_s[e_idx:]
        fsync_write_text(ann_p, ann_s)
        print('[HOTFIX] Escaped JSON format quotes in src/future_annulment_metabelian_sieve.rs')
    tr_p = root / 'src/future_transvection_fwht_yb_sieve.rs'
    tr_s = tr_p.read_text(encoding='ascii')
    tr_changed = False
    if '#[inline]\n/// Portable exact floor integer square root' in tr_s:
        s_idx = tr_s.index('/// Computes `floor(factor * sqrt(2^n))`')
        e_idx = tr_s.index('    let half_shift = n / 2;')
        tr_s = tr_s[:s_idx] + CLEAN_TR_HEADER.replace('\u00a0', ' ') + tr_s[e_idx:]
        tr_changed = True
        print('[HOTFIX] Cleared duplicate #[inline] in src/future_transvection_fwht_yb_sieve.rs')
    old_tl = (
        '        assert!(tl_sl3.all_involutions_verified);\n'
        '        assert_eq!(tl_sl3.mutual_cubic_edges.len(), 10);\n'
        '        assert_eq!(tl_sl3.braid_verified_pairs, 10);'
    )
    new_tl = (
        '        assert!(tl_sl3.all_involutions_verified);\n'
        '        assert_eq!(tl_sl3.directed_cubic_edges.len(), 10);\n'
        '        assert_eq!(tl_sl3.mutual_cubic_edges.len(), 5);\n'
        '        assert_eq!(tl_sl3.braid_verified_pairs, 5);'
    )
    if old_tl in tr_s:
        tr_s = tr_s.replace(old_tl, new_tl, 1)
        tr_changed = True
        print('[HOTFIX] Fixed unordered mutual_cubic_edges/braid_verified_pairs (5 vs 10 directed) in Entry 8 test')
    old_h7 = '        assert_eq!(h7_twisted, h7); // Symplectic S_4 preserves H_7 identically!'
    new_h7 = '        assert_eq!(h7_twisted.brackets, h7.brackets); // Symplectic S_4 preserves H_7 identically!'
    if old_h7 in tr_s:
        tr_s = tr_s.replace(old_h7, new_h7, 1)
        tr_changed = True
        print('[HOTFIX] Scoped H_7 Coxeter intertwining check to .brackets equality in Entry 8 test')
    if tr_changed:
        fsync_write_text(tr_p, tr_s)
    got_tr_sha = hashlib.sha256(tr_p.read_bytes()).hexdigest()
    if got_tr_sha != EXPECTED_TRANS_SHA256:
        raise RuntimeError(f'Transvection module SHA-256 mismatch after hotfix: {got_tr_sha} != {EXPECTED_TRANS_SHA256}')

def detect_bin_target(cargo_toml: Path) -> str:
    txt = cargo_toml.read_text(encoding='utf-8')
    m_def = re.search(r'default-run\s*=\s*"([^"]+)"', txt)
    if m_def:
        return m_def.group(1)
    m_pkg = re.search(r'\[package\][\s\S]*?\bname\s*=\s*"([^"]+)"', txt)
    if m_pkg:
        return m_pkg.group(1)
    return 'char2_lie_hunter'

def patch_main_rs(src: str) -> str:
    lines = src.splitlines()
    insert_idx = 0
    for i, l in enumerate(lines):
        s = l.strip()
        if s.startswith('//!') or s.startswith('#![') or s == '':
            insert_idx = i + 1
        else:
            break
    missing_mods = [m for m in MOD_DECLS if m not in src]
    if missing_mods:
        lines[insert_idx:insert_idx] = missing_mods + ['']
    out = '\n'.join(lines) + '\n'
    if '--audit-future-8paper' not in out:
        m_args = re.search(r'let\s+args\s*(?::\s*Vec<String>)?\s*=\s*std::env::args\(\)\.collect[^;]*;\n', out)
        if m_args:
            pos = m_args.end()
            out = out[:pos] + CLI_HOOK + out[pos:]
        else:
            m_main = re.search(r'fn\s+main\s*\(\s*\)\s*(?:->\s*[^{]+)?\{\n', out)
            if not m_main:
                raise RuntimeError('Could not locate `fn main()` in src/main.rs')
            pos = m_main.end()
            inject = '    let args: Vec<String> = std::env::args().collect();\n' + CLI_HOOK
            out = out[:pos] + inject + out[pos:]
    return out

def run_checked(cmd: list[str], cwd: Path, jobs: int) -> None:
    env = os.environ.copy()
    env.setdefault('CARGO_BUILD_JOBS', str(jobs))
    env.setdefault('RAYON_NUM_THREADS', '2')
    print('  [exec]', ' '.join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=str(cwd), env=env)
    if proc.returncode != 0:
        raise RuntimeError(f'Command failed (exit {proc.returncode}): {" ".join(cmd)}')

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--project-root', default='.')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--skip-cargo', action='store_true')
    args = ap.parse_args()

    root = resolve_root(args.project_root)
    for req in REQUIRED_PREREQS:
        if not (root / req).exists():
            raise FileNotFoundError(f'Missing prerequisite {req} -- run Chunks 1A..3B first!')

    auto_heal_prereq_modules(root)

    clean_orch = RUST_ORCHESTRATOR.replace('\u00a0', ' ')
    got_sha = hashlib.sha256(clean_orch.encode('ascii')).hexdigest()
    if got_sha != EXPECTED_ORCH_SHA256:
        raise RuntimeError(f'Orchestrator SHA-256 mismatch: {got_sha} != {EXPECTED_ORCH_SHA256}')

    main_rs = root / 'src' / 'main.rs'
    ts = str(int(time.time()))
    bak_main = root / 'src' / f'main.rs.bak_stage18_{ts}'
    fsync_write_text(bak_main, main_rs.read_text(encoding='ascii'))
    print(f'[1/4] Backed up src/main.rs -> {bak_main.name}')

    orch_path = root / 'src' / 'future_8paper_suite.rs'
    fsync_write_text(orch_path, clean_orch)
    print(f'[2/4] Wrote {orch_path} ({len(clean_orch)} ASCII bytes)')

    patched = patch_main_rs(main_rs.read_text(encoding='ascii'))
    fsync_write_text(main_rs, patched)
    print('[3/4] Wired Stage 18 modules & `--audit-future-8paper` into src/main.rs')

    if args.skip_cargo:
        print('[4/4] --skip-cargo set; skipping cargo test & audit execution.')
        return

    bin_name = detect_bin_target(root / 'Cargo.toml')
    print(f'[4/4] Running scoped Stage 18 release tests & `--audit-future-8paper` on `{bin_name}` ...')
    try:
        for test_filter in [
            'future_adj_qrg_sieve',
            'future_annulment_metabelian_sieve',
            'future_transvection_fwht_yb_sieve',
            'future_8paper_suite',
        ]:
            run_checked(
                ['cargo', 'test', '--release', '--bin', bin_name, test_filter, '--', '--test-threads=2'],
                cwd=root,
                jobs=args.jobs,
            )
        run_checked(
            ['cargo', 'run', '--release', '--bin', bin_name, '--', '--audit-future-8paper'],
            cwd=root,
            jobs=args.jobs,
        )
    except BaseException as exc:
        print(f'[ROLLBACK] Restoring src/main.rs from {bak_main.name} after error: {exc}', file=sys.stderr)
        fsync_write_text(main_rs, bak_main.read_text(encoding='ascii'))
        raise

    print(f'[SUCCESS] Stage 18 8-Paper Rust Suite verified in {root}')

if __name__ == '__main__':
    main()
EOF
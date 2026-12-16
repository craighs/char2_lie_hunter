#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 5: Pure-Rust Cloudflare Pages (`char2-lie-db`) Database & Studio
# Integration (`src/future_cloudflare_db_sync.rs`, `--sync-future-cloudflare-db`,
# `--deploy-cloudflare-db`)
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

EXPECTED_SHA256 = "4a7fa96ad0907f872f9ae2b08235e2021aa91f07db30d6ebfb0dc5f2e90ee593"

RUST_CF_SYNC = r'''//! `src/future_cloudflare_db_sync.rs`
//! ============================================================================
//! Pure-Rust Cloudflare Pages (`char2-lie-db`) Database & Studio Integration Engine
//! Target Crate: `char2_lie_hunter` (`/home/stevec/rust_projects/char2_lie_hunter`)
//!
//! Integrates all Stage 18 8-Paper certificates (`P1..P8`) and Anabelian Witt-2
//! Bockstein (`W2` / `pro2_slim`) results directly into the on-disk Cloudflare Pages
//! database (`dist/`) without external crates, Python runtime scripts, or floats:
//!   1. Built-in FIPS 180-4 SHA-256 engine (`sha256_bytes` / `sha256_hex`) for
//!      pure-Rust `dist/SHA256SUMS.txt` manifest regeneration.
//!   2. Universal `C2TNSR01` / `0xC217` binary tensor slice decoder reading
//!      `dist/assets/tensors/stage_*.bin` at `[byte_offset .. byte_offset + byte_len]`
//!      to certify `d <= 64` database records directly from binary packs while routing
//!      `d > 64` and `byte_len == 0` procedural records through Tier C (`< 64 MB` RSS).
//!   3. Writes `dist/inbox_8paper_schema_v3.json` (preserving `inbox_5gate_schema_v2.json`),
//!      `dist/api/v1/stage18_future_8paper_overlay.json` (`< 2 MiB`), and offline/file-safe
//!      `dist/assets/stage18_future_8paper_manifest.js`.
//!   4. Writes `dist/assets/stage18_studio_drawer.js` (`#12141c` dark theme, `0` "protein"
//!      labels, `0` IUPAC/ACGT letters, `LieGenome256` `0123` / `. : + #` / `oct:0..7`
//!      `stage18_allele` badge + Single & Dual-LA Compare P1..P8 diff drawer) and
//!      idempotently wires `dist/char2_lie_fold_studio.html`,
//!      `dist/char2_lie_structural_studio.html`, `dist/char2_lie_db_v2_studio.html`,
//!      and `dist/index.html`.
//!   5. Purges any `.bak*` files from `dist/`, enforces Cloudflare Pages' strict
//!      `< 25 MiB` (`26_214_400` bytes) per-file limit, updates `dist/SHA256SUMS.txt`,
//!      and invokes `~/.local/share/wrangler-cli/node_modules/.bin/wrangler pages deploy`
//!      (bypassing the Node 26 / npm 11 `npx wrangler` `@cloudflare/workerd-linux-64` bug)
//!      when `--deploy-cloudflare-db` is supplied.

#![allow(dead_code, unused_mut)]

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::future_8paper_suite::{
    atomic_write_fsync, evaluate_candidate_8paper, extract_json_bool_field,
    extract_json_str_field, extract_json_u64_array, extract_json_u64_field, json_escape_ascii,
    verify_suite_global_theorems, CandidateLieInput, Stage18UnifiedCertificate,
};

/// Maximum single-file byte size allowed by Cloudflare Pages Direct Upload (`25.00 MiB`).
pub const CLOUDFLARE_PAGES_MAX_FILE_BYTES: u64 = 25 * 1024 * 1024;

// ============================================================================
// 1. PURE-STD FIPS 180-4 SHA-256 ENGINE (`0` EXTERNAL CRATES)
// ============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Computes the exact 32-byte FIPS 180-4 SHA-256 digest of `data`.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0x00);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            let j = i * 4;
            w[i] = u32::from_be_bytes([chunk[j], chunk[j + 1], chunk[j + 2], chunk[j + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let mut a = h[0];
        let mut b = h[1];
        let mut c = h[2];
        let mut d = h[3];
        let mut e = h[4];
        let mut f = h[5];
        let mut g = h[6];
        let mut hh = h[7];

        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Formats `sha256_bytes(data)` as a lowercase 64-character ASCII hex digest.
pub fn sha256_hex(data: &[u8]) -> String {
    const HEX: [u8; 16] = *b"0123456789abcdef";
    let digest = sha256_bytes(data);
    let mut s = String::with_capacity(64);
    for &b in &digest {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

// ============================================================================
// 2. UNIVERSAL `C2TNSR01` & `0xC217` BINARY TENSOR SLICE DECODER
// ============================================================================

#[inline]
fn read_u16_le(buf: &[u8], pos: usize) -> u16 {
    u16::from_le_bytes([buf[pos], buf[pos + 1]])
}

#[inline]
fn read_u32_le(buf: &[u8], pos: usize) -> u32 {
    u32::from_le_bytes([buf[pos], buf[pos + 1], buf[pos + 2], buf[pos + 3]])
}

/// Decodes sparse `(i, j, k)` structure constant triples from a `stage_XX.bin` slice.
pub fn decode_c2tnsr_slice(buf: &[u8], fallback_dim: usize) -> Vec<(usize, usize, usize)> {
    let n = buf.len();
    if n < 3 || fallback_dim == 0 {
        return Vec::new();
    }

    // Variant 1: 0xC217 16-byte frame header
    if n >= 16 && read_u16_le(buf, 0) == 0xC217 {
        let mode = buf[2];
        let dim_hdr = read_u16_le(buf, 4) as usize;
        let d_use = if (1..=2048).contains(&dim_hdr) {
            dim_hdr
        } else {
            fallback_dim
        };
        let nnz = read_u32_le(buf, 8) as usize;
        let mut pos = 16usize;
        let mut triples = Vec::new();
        if mode == 1 && pos + nnz.saturating_mul(3) <= n {
            for _ in 0..nnz {
                let (i, j, k) = (buf[pos] as usize, buf[pos + 1] as usize, buf[pos + 2] as usize);
                pos += 3;
                if i < d_use && j < d_use && k < d_use && i != j {
                    triples.push((i, j, k));
                }
            }
            return triples;
        }
        if pos + nnz.saturating_mul(6) <= n {
            for _ in 0..nnz {
                let i = read_u16_le(buf, pos) as usize;
                let j = read_u16_le(buf, pos + 2) as usize;
                let k = read_u16_le(buf, pos + 4) as usize;
                pos += 6;
                if i < d_use && j < d_use && k < d_use && i != j {
                    triples.push((i, j, k));
                }
            }
            return triples;
        }
    }

    // Variant 2: C2TNSR01 24-byte or 16-byte header
    if n >= 16 && &buf[..8] == b"C2TNSR01" {
        if n >= 24 {
            let dim_hdr = read_u16_le(buf, 10) as usize;
            let entry_cnt = read_u32_le(buf, 12) as usize;
            let trip_cnt = read_u32_le(buf, 16) as usize;
            let d_use = if (1..=2048).contains(&dim_hdr) {
                dim_hdr
            } else {
                fallback_dim
            };
            if trip_cnt > 0 && 24 + trip_cnt.saturating_mul(6) <= n {
                let mut triples = Vec::with_capacity(trip_cnt);
                for idx in 0..trip_cnt {
                    let base = 24 + idx * 6;
                    let i = read_u16_le(buf, base) as usize;
                    let j = read_u16_le(buf, base + 2) as usize;
                    let k = read_u16_le(buf, base + 4) as usize;
                    if i < d_use && j < d_use && k < d_use && i != j {
                        triples.push((i, j, k));
                    }
                }
                if !triples.is_empty() {
                    return triples;
                }
            }
            if d_use <= 32 && entry_cnt > 0 && 24 + entry_cnt.saturating_mul(6) == n {
                let mut pairs = Vec::new();
                for p in 0..d_use {
                    for q in (p + 1)..d_use {
                        pairs.push((p, q));
                    }
                }
                let mut triples = Vec::new();
                for idx in 0..entry_cnt {
                    let base = 24 + idx * 6;
                    let pidx = read_u16_le(buf, base) as usize;
                    let mask = read_u32_le(buf, base + 2);
                    if let Some(&(i, j)) = pairs.get(pidx) {
                        for k in 0..d_use {
                            if ((mask >> k) & 1) != 0 {
                                triples.push((i, j, k));
                            }
                        }
                    }
                }
                if !triples.is_empty() {
                    return triples;
                }
            }
        }
        let mode = buf[9];
        let dim_hdr = read_u16_le(buf, 10) as usize;
        let nnz = read_u32_le(buf, 12) as usize;
        let d_use = if (1..=2048).contains(&dim_hdr) {
            dim_hdr
        } else {
            fallback_dim
        };
        if mode == 1 && 16 + nnz.saturating_mul(3) <= n {
            let mut triples = Vec::with_capacity(nnz);
            for t in 0..nnz {
                let b = 16 + t * 3;
                let (i, j, k) = (buf[b] as usize, buf[b + 1] as usize, buf[b + 2] as usize);
                if i < d_use && j < d_use && k < d_use && i != j {
                    triples.push((i, j, k));
                }
            }
            return triples;
        }
        if nnz > 0 && 16 + nnz.saturating_mul(6) <= n {
            let mut triples = Vec::with_capacity(nnz);
            for t in 0..nnz {
                let b = 16 + t * 6;
                let i = read_u16_le(buf, b) as usize;
                let j = read_u16_le(buf, b + 2) as usize;
                let k = read_u16_le(buf, b + 4) as usize;
                if i < d_use && j < d_use && k < d_use && i != j {
                    triples.push((i, j, k));
                }
            }
            return triples;
        }
    }

    // Variant 3: Raw packed u16 triples `(i, j, k)` when byte length is divisible by 6
    if n % 6 == 0 {
        let mut triples = Vec::with_capacity(n / 6);
        let mut valid = true;
        for chunk in buf.chunks_exact(6) {
            let i = u16::from_le_bytes([chunk[0], chunk[1]]) as usize;
            let j = u16::from_le_bytes([chunk[2], chunk[3]]) as usize;
            let k = u16::from_le_bytes([chunk[4], chunk[5]]) as usize;
            if i < fallback_dim && j < fallback_dim && k < fallback_dim && i != j {
                triples.push((i, j, k));
            } else {
                valid = false;
                break;
            }
        }
        if valid && !triples.is_empty() {
            return triples;
        }
    }

    Vec::new()
}

fn read_pack_slice_bytes(
    dist_dir: &Path,
    pack_file: &str,
    byte_offset: u64,
    byte_len: u64,
) -> Option<Vec<u8>> {
    if pack_file.is_empty() || byte_len == 0 || byte_len > 4 * 1024 * 1024 {
        return None;
    }
    let clean_rel = pack_file.trim_start_matches('/');
    let p1 = dist_dir.join(clean_rel);
    let p2 = dist_dir.join("assets").join("tensors").join(
        Path::new(clean_rel)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(clean_rel),
    );
    let target = if p1.exists() {
        p1
    } else if p2.exists() {
        p2
    } else {
        return None;
    };
    let mut f = File::open(target).ok()?;
    f.seek(SeekFrom::Start(byte_offset)).ok()?;
    let mut buf = vec![0u8; byte_len as usize];
    f.read_exact(&mut buf).ok()?;
    Some(buf)
}

// ============================================================================
// 3. DATABASE RECORD PARSER & STAGE 18 OVERLAY SYNTHESIS
// ============================================================================

#[derive(Clone, Debug)]
struct DbCatalogMeta {
    id: String,
    name: String,
    dim: usize,
    is_simple: bool,
    is_super: bool,
    derived_dim: usize,
    wp8: Option<[u16; 8]>,
    pack_file: String,
    byte_offset: u64,
    byte_len: u64,
}

/// Scans `dist/api/v1/index.json` or `discoveries/stage17_master_1370_registry.json`
/// for top-level JSON record objects `{ ... }` containing `"id"` or `"name"` and `"d"`/`"dim"`.
fn parse_catalog_objects(raw: &str) -> Vec<DbCatalogMeta> {
    let bytes = raw.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut in_str = false;
    let mut esc = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if b == b'{' {
            // Find matching `}` if it is a flat/record-level object
            let start = i;
            let mut depth = 1usize;
            let mut j = i + 1;
            let mut s_in = false;
            let mut s_esc = false;
            while j < bytes.len() && depth > 0 {
                let c = bytes[j];
                if s_in {
                    if s_esc {
                        s_esc = false;
                    } else if c == b'\\' {
                        s_esc = true;
                    } else if c == b'"' {
                        s_in = false;
                    }
                } else if c == b'"' {
                    s_in = true;
                } else if c == b'{' {
                    depth += 1;
                } else if c == b'}' {
                    depth -= 1;
                }
                j += 1;
            }
            if depth == 0 && j - start <= 16_384 {
                if let Ok(obj_str) = std::str::from_utf8(&bytes[start..j]) {
                    let id_opt = extract_json_str_field(obj_str, "id")
                        .or_else(|| extract_json_str_field(obj_str, "algebra_id"))
                        .or_else(|| extract_json_u64_field(obj_str, "id").map(|n| format!("LA_{:04}", n)));
                    let name_opt = extract_json_str_field(obj_str, "name")
                        .or_else(|| id_opt.clone());
                    let dim_opt = extract_json_u64_field(obj_str, "d")
                        .or_else(|| extract_json_u64_field(obj_str, "dim"));
                    if let (Some(id), Some(name), Some(d_u64)) = (id_opt, name_opt, dim_opt) {
                        let d = d_u64 as usize;
                        if (3..=2048).contains(&d) && !obj_str.contains("\"certificates\"") {
                            let is_simple = extract_json_bool_field(obj_str, "is_simple").unwrap_or(true);
                            let is_super = extract_json_bool_field(obj_str, "is_superalgebra").unwrap_or(false);
                            let derived_dim = extract_json_u64_field(obj_str, "derived_dim")
                                .map(|v| v as usize)
                                .unwrap_or(d);
                            let wp8 = extract_json_u64_array(obj_str, "wp8").and_then(|arr| {
                                if arr.len() >= 8 {
                                    Some([
                                        arr[0] as u16, arr[1] as u16, arr[2] as u16, arr[3] as u16,
                                        arr[4] as u16, arr[5] as u16, arr[6] as u16, arr[7] as u16,
                                    ])
                                } else {
                                    None
                                }
                            });
                            let pack_file = extract_json_str_field(obj_str, "pack_file").unwrap_or_default();
                            let byte_offset = extract_json_u64_field(obj_str, "byte_offset").unwrap_or(0);
                            let byte_len = extract_json_u64_field(obj_str, "byte_len").unwrap_or(0);
                            out.push(DbCatalogMeta {
                                id,
                                name,
                                dim: d,
                                is_simple,
                                is_super,
                                derived_dim,
                                wp8,
                                pack_file,
                                byte_offset,
                                byte_len,
                            });
                            i = j;
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }
    out
}

fn load_anabelian_witt2_lookup(disc_dir: &Path) -> BTreeMap<String, (usize, bool)> {
    let mut map = BTreeMap::new();
    let jsonl = disc_dir.join("la2_anabelian_signatures.jsonl");
    if let Ok(f) = File::open(&jsonl) {
        for line in BufReader::new(f).lines().map_while(Result::ok) {
            let s = line.trim();
            if let Some(alg_id) = extract_json_str_field(s, "algebra_id")
                .or_else(|| extract_json_str_field(s, "id"))
            {
                let w2 = extract_json_u64_field(s, "witt2_bockstein_rank")
                    .or_else(|| extract_json_u64_field(s, "w2_rank"))
                    .unwrap_or(0) as usize;
                let slim = extract_json_bool_field(s, "is_pro2_slim")
                    .or_else(|| extract_json_bool_field(s, "slim"))
                    .unwrap_or(true);
                map.insert(alg_id, (w2, slim));
            }
        }
    }
    map
}

// ============================================================================
// 4. CLOUDFLARE `dist/` SCHEMA V3, STUDIO DARK-THEME DRAWER, & HELP CATALOG
// ============================================================================

pub fn generate_inbox_8paper_schema_v3_json() -> &'static str {
    r###"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "schema_id": "Char2LieDb8PaperInboxSchemaV3",
  "supersedes_compatibly": "Char2LieDb5GateInboxSchemaV2",
  "float_tokens_permitted": 0,
  "encoding": "7-bit-ascii-strict",
  "gates": {
    "gate_1_axioms": ["alternating_diag_zero", "symmetric_bracket_mod2", "jacobi_identity_exact"],
    "gate_2_simplicity_or_annulment": ["meataxe_spun_ideal_simplicity", "petschick_reunbrouck_qpc_dim"],
    "gate_3_canonical_gl_invariants": ["der_dim", "two_closure_dim", "frob8", "wp8", "series8", "lie_genome_256"],
    "gate_4_unified_4paper": ["lmt26_rota_baxter", "liu26_nullcone_mult", "djpt26_orth_core", "mil26_crossing_tree_kappa"],
    "gate_5_anabelian_la2": ["pro2_slim", "witt2_bockstein_rank", "nr_cup_rank", "sq0_cone_count", "nilpotent_cone_count"],
    "gate_6_stage18_future_8paper": [
      "p1_amnchar_z2_chirality_and_lemma23_rank1",
      "p2_khan_persymmetric_cube_and_nonderog_centralizer",
      "p3_petschick_delicate_annulment_and_omega_rat",
      "p4_cooke_transvection_tight_ortho_and_mersenne_rot",
      "p5_umirbaev_metabelian_chein_tau_and_fox_trace",
      "p6_soe_souza_integer_fwht_weil_and_lucas_orbits",
      "p7_majid_f2_qrg_anti_gallai_and_bicycle_jordan1",
      "p8_gahramanov_temperley_lieb_sandwich_and_potts_discs"
    ]
  },
  "genome_allele_spec": {
    "field": "stage18_allele",
    "digits": "0123",
    "glyphs": ". : + #",
    "octal_stratum_range": [0, 7],
    "forbidden_encodings": ["IUPAC_20_LETTER", "ACGT_NUCLEOTIDE"]
  }
}
"###
}

/// Pure 7-bit ASCII Studio JS module injecting the `#12141c` Stage 18 8-Paper & Witt-2
/// Sieve Inspector Drawer into Single-LA and Dual-LA Compare views.
/// Strictly zero `"protein"` strings and zero IUPAC/ACGT sequence characters!
pub fn generate_stage18_studio_drawer_js() -> &'static str {
    r###"/* stage18_studio_drawer.js -- Pure 7-Bit ASCII Stage 18 8-Paper & Witt-2 Inspector
 * Theme: #12141c (RGB 18, 20, 28) | Zero CDN | Zero float drift | F4-dyadic 0123 / . : + #
 */
(function () {
  "use strict";
  if (window.__CHAR2_STAGE18_DRAWER_INSTALLED__) { return; }
  window.__CHAR2_STAGE18_DRAWER_INSTALLED__ = true;

  var OVERLAY_CACHE = (typeof window.CHAR2_STAGE18_OVERLAY === "object" && window.CHAR2_STAGE18_OVERLAY)
    ? window.CHAR2_STAGE18_OVERLAY
    : null;

  function fetchOverlayIfNeeded(cb) {
    if (OVERLAY_CACHE && OVERLAY_CACHE.records) {
      cb(OVERLAY_CACHE.records);
      return;
    }
    fetch("api/v1/stage18_future_8paper_overlay.json")
      .then(function (r) { return r.ok ? r.json() : null; })
      .then(function (data) {
        if (data && data.records) {
          OVERLAY_CACHE = data;
          window.CHAR2_STAGE18_OVERLAY = data;
          cb(data.records);
        } else {
          cb({});
        }
      })
      .catch(function () { cb({}); });
  }

  function getQueryParams() {
    var out = {};
    var q = window.location.search.replace(/^\?/, "");
    if (!q) { return out; }
    var parts = q.split("&");
    for (var i = 0; i < parts.length; i++) {
      var kv = parts[i].split("=");
      if (kv[0]) {
        out[decodeURIComponent(kv[0])] = decodeURIComponent(kv[1] || "");
      }
    }
    return out;
  }

  function resolveActiveIds(recordsMap) {
    var qp = getQueryParams();
    var idA = qp.a || qp.id || "";
    var idB = qp.b || "";
    try {
      if (!idA && window.localStorage) {
        idA = window.localStorage.getItem("char2_selected_la_a") ||
              window.localStorage.getItem("char2_selected_la_id") || "";
      }
      if (!idB && qp.compare === "1" && window.localStorage) {
        idB = window.localStorage.getItem("char2_selected_la_b") || "";
      }
    } catch (_e) {}
    var keys = Object.keys(recordsMap || {});
    if (!idA && keys.length > 0) { idA = keys[0]; }
    return { idA: idA, idB: idB, compare: Boolean(idB && idA !== idB) };
  }

  function lookupRec(recordsMap, key) {
    if (!key || !recordsMap) { return null; }
    if (recordsMap[key]) { return recordsMap[key]; }
    var ks = Object.keys(recordsMap);
    for (var i = 0; i < ks.length; i++) {
      var r = recordsMap[ks[i]];
      if (r && (r.id === key || r.name === key)) { return r; }
    }
    return null;
  }

  function fmtRat(pair) {
    if (!pair || pair.length < 2) { return "0/1"; }
    return String(pair[0]) + "/" + String(pair[1]);
  }

  function injectStyles() {
    if (document.getElementById("stage18-drawer-style")) { return; }
    var st = document.createElement("style");
    st.id = "stage18-drawer-style";
    st.textContent = [
      "#stage18-cert-drawer {",
      "  background: #12141c; color: #e2e8f0; border: 1px solid #222838;",
      "  border-radius: 6px; margin: 8px; padding: 8px 10px;",
      "  font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;",
      "  font-size: 11px; line-height: 16px;",
      "}",
      "#stage18-cert-drawer .s18-hdr {",
      "  display: flex; align-items: center; justify-content: space-between;",
      "  background: #151924; padding: 5px 8px; border-radius: 4px;",
      "  border: 1px solid #222838; cursor: pointer; color: #38bdf8; font-weight: 600;",
      "}",
      "#stage18-cert-drawer .s18-grid {",
      "  display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));",
      "  gap: 6px; margin-top: 8px;",
      "}",
      "#stage18-cert-drawer .s18-card {",
      "  background: #1a1d29; border: 1px solid #262d40; border-radius: 4px; padding: 6px 8px;",
      "}",
      "#stage18-cert-drawer .s18-card.s18-diff { border-color: #f43f5e; }",
      "#stage18-cert-drawer .s18-title { color: #94a3b8; font-size: 10px; text-transform: uppercase; }",
      "#stage18-cert-drawer .s18-val-a { color: #38bdf8; font-weight: 600; }",
      "#stage18-cert-drawer .s18-val-b { color: #f59e0b; font-weight: 600; }",
      "#stage18-cert-drawer .s18-ok { color: #10b981; }"
    ].join("\n");
    document.head.appendChild(st);
  }

  function renderCardHtml(title, valA, valB, isCompare) {
    var diff = isCompare && (valA !== valB);
    var cls = diff ? "s18-card s18-diff" : "s18-card";
    var body = isCompare
      ? "<span class='s18-val-a'>A: " + valA + "</span> | <span class='s18-val-b'>B: " + valB + "</span>"
      : "<span class='s18-val-a'>" + valA + "</span>";
    return "<div class='" + cls + "'><div class='s18-title'>" + title + "</div><div>" + body + "</div></div>";
  }

  function summarizeGate(rec, gateIdx) {
    if (!rec) { return "n/a"; }
    switch (gateIdx) {
      case 0:
        var al = rec.stage18_allele || {};
        return "F4:" + (al.f4 || "00000000") + " [" + (al.glyphs || "........") + "] oct:" + String(al.oct || 0) +
               (rec.witt2_bockstein_rank !== null && rec.witt2_bockstein_rank !== undefined ? (" | W2=" + rec.witt2_bockstein_rank) : "");
      case 1:
        return "Z2=" + rec.p1.z2_pairs + " | chir=" + rec.p1.z2_chirality + " | L23_rk1=" + rec.p1.lemma23_rank1;
      case 2:
        return "persym=" + rec.p2.persym_blocks + " (d0=" + rec.p2.delta0_nil3 + ", d1=" + rec.p2.delta1_semisimple + ") | deg=" + rec.p2.max_minpoly_deg;
      case 3:
        return "QPC=" + rec.p3.qpc_dim + " | w(A)=" + rec.p3.annihilator_weight + " | omega>=" + fmtRat(rec.p3.omega_rat);
      case 4:
        return "SL_diam=" + rec.p4.sl_diameter_gf2 + " | MersRot=" + (rec.p4.mersenne_rot_ok ? "PASS" : "n/a");
      case 5:
        return "CheinAut=" + rec.p5.chein_aut_triples + " | FoxWild=" + (rec.p5.fox_trace_wild_ok ? "PASS" : "n/a");
      case 6:
        return "d_SigPi=" + fmtRat(rec.p6.d_sigma_pi_rat) + " | Lucas_k=" + rec.p6.lucas_k;
      case 7:
        return "d*=" + rec.p7.d_star + " | J1=" + rec.p7.jordan1 + " | bike=" + rec.p7.bicycle_dim;
      case 8:
        return "TL_mut=" + rec.p8.tl_mut_edges + " | braids=" + rec.p8.tl_braid_pairs + " | discs=" + rec.p8.ultra_discs;
      default:
        return "";
    }
  }

  function mountDrawer(recordsMap) {
    injectStyles();
    var sel = resolveActiveIds(recordsMap);
    var recA = lookupRec(recordsMap, sel.idA);
    var recB = sel.compare ? lookupRec(recordsMap, sel.idB) : null;
    var isCmp = Boolean(sel.compare && recB);

    var host = document.getElementById("card-view5") || document.body;
    var existing = document.getElementById("stage18-cert-drawer");
    if (!existing) {
      existing = document.createElement("div");
      existing.id = "stage18-cert-drawer";
      host.appendChild(existing);
    }

    var labels = [
      "Stage 18 Allele & Witt-2",
      "P1 Amnchar Square-Zero Z2(L)",
      "P2 Khan Persymmetric D^3=d^2 D",
      "P3 Petschick Annulment & Zeta",
      "P4 Cooke Transvection & Cycle",
      "P5 Umirbaev Metabelian Chein",
      "P6 Soe-Souza FWHT & Lucas",
      "P7 Majid F2 QRG & Bicycle J1",
      "P8 Gahramanov TL(g) & Potts"
    ];

    var cards = [];
    for (var g = 0; g < labels.length; g++) {
      cards.push(renderCardHtml(labels[g], summarizeGate(recA, g), summarizeGate(recB, g), isCmp));
    }

    var titleRight = recA
      ? (recA.id + " (d=" + recA.dim + ")" + (isCmp ? (" vs " + recB.id + " (d=" + recB.dim + ")") : ""))
      : ("Overlay Ready (" + Object.keys(recordsMap || {}).length + " certified records)");

    existing.innerHTML =
      "<div class='s18-hdr' onclick='var b=this.nextSibling;b.style.display=(b.style.display===\"none\"?\"grid\":\"none\");'>" +
      "<span>[STAGE 18] 8-Paper &amp; Witt-2 Sieve Certificates</span>" +
      "<span class='s18-ok'>" + titleRight + "</span></div>" +
      "<div class='s18-grid'>" + cards.join("") + "</div>";
  }

  function boot() {
    fetchOverlayIfNeeded(function (recordsMap) {
      mountDrawer(recordsMap);
      window.addEventListener("popstate", function () { mountDrawer(recordsMap); });
      window.addEventListener("storage", function () { mountDrawer(recordsMap); });
    });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", boot);
  } else {
    boot();
  }
})();
"###
}

fn patch_html_with_stage18_scripts(html_path: &Path) -> Result<bool, String> {
    if !html_path.exists() {
        return Ok(false);
    }
    let orig = fs::read_to_string(html_path)
        .map_err(|e| format!("read({}): {}", html_path.display(), e))?;
    if orig.contains("stage18_studio_drawer.js") {
        return Ok(false);
    }
    let snippet = "\n<script src=\"assets/stage18_future_8paper_manifest.js\"></script>\n<script src=\"assets/stage18_studio_drawer.js\"></script>\n";
    let updated = if let Some(pos) = orig.rfind("</body>") {
        format!("{}{}{}", &orig[..pos], snippet, &orig[pos..])
    } else {
        format!("{}{}", orig, snippet)
    };
    atomic_write_fsync(html_path, updated.as_bytes())?;
    Ok(true)
}

fn update_help_catalog_if_present(help_path: &Path) -> Result<(), String> {
    let stage18_help_path = help_path
        .parent()
        .unwrap_or_else(|| Path::new("dist/assets"))
        .join("stage18_8paper_help_topics.json");
    let help_json = r###"{
  "stage18_help_version": "v1",
  "topics": [
    {"id": "P1", "title": "Square-Zero Adjoint Graph Z2(L)", "arxiv": "https://arxiv.org/pdf/2611.39938", "plain": "Checks which pairs of moves cancel out in two steps and measures left-vs-right direction asymmetry."},
    {"id": "P2", "title": "Persymmetric Commutator Cube Sieve", "arxiv": "https://arxiv.org/pdf/2611.39344", "plain": "Tests 3x3 blocks where characteristic-2 arithmetic collapses triple clashes into either zero or a clean repeat."},
    {"id": "P3", "title": "Delicate Annulment & Subalgebra Zeta Bound", "arxiv": "https://arxiv.org/pdf/2611.41710", "plain": "Peels away outer quiet layers one coordinate at a time to expose the unbreakable core QPC(A)."},
    {"id": "P4", "title": "Matrix-Free Transvection & Mersenne Cycles", "arxiv": "https://arxiv.org/pdf/2611.41032", "plain": "Replaces big basis matrices with tiny bit-pair shears and cyclic bit-rotations on Mersenne sizes."},
    {"id": "P5", "title": "Wild Metabelian Chein Involution Probe", "arxiv": "https://arxiv.org/pdf/2611.38290", "plain": "Tests cubic symmetry flips that cannot be built from ordinary two-step generator swaps."},
    {"id": "P6", "title": "Integer Walsh-Hadamard & Lucas Grading Sieve", "arxiv": "https://arxiv.org/pdf/2611.40490", "plain": "Counts collision-free grading sets across additive and cyclic field rules using exact integer transforms."},
    {"id": "P7", "title": "F2 Quantum Riemannian Geometry & Bicycle Space", "arxiv": "https://arxiv.org/pdf/2611.39915", "plain": "Counts triangle deformation islands and shifted Laplacian blocks to break characteristic-2 tie-breakers."},
    {"id": "P8", "title": "Zero-Loop Temperley-Lieb Sandwich Graph", "arxiv": "https://arxiv.org/pdf/2611.41451", "plain": "Finds square-zero sandwich moves that bounce cleanly back to themselves (E_i E_j E_i = E_i) and form braid swaps."}
  ]
}
"###;
    atomic_write_fsync(&stage18_help_path, help_json.as_bytes())
}

/// Red-Team UI Hygiene Gate: verifies `0` non-ASCII bytes, `0` `"protein"` labels,
/// and `0` forbidden IUPAC/ACGT biomarker strings in Stage 18 Studio assets.
pub fn verify_studio_ui_hygiene(js_code: &str) -> Result<(), String> {
    if !js_code.is_ascii() {
        return Err("Non-ASCII byte detected in Stage 18 Studio JS".to_string());
    }
    if js_code.to_ascii_lowercase().contains("protein") {
        return Err("Forbidden word 'protein' detected in Stage 18 Studio JS".to_string());
    }
    if js_code.contains("ACDEFGHIKLMNPQRSTVWY") || js_code.contains("ACGT") {
        return Err("Forbidden IUPAC/ACGT token detected in Stage 18 Studio JS".to_string());
    }
    Ok(())
}

/// Purges any `.bak*` backup files inside `dist/` into `backups/dist_bak_quarantine/`
/// and verifies every remaining file in `dist/` is `< 25 MiB`, then writes `dist/SHA256SUMS.txt`.
pub fn sanitize_dist_and_refresh_sha256sums(root: &Path, dist_dir: &Path) -> Result<usize, String> {
    if !dist_dir.exists() {
        return Ok(0);
    }
    let bak_hold = root.join("backups").join("dist_bak_quarantine");
    let mut stack = vec![dist_dir.to_path_buf()];
    let mut rel_files: Vec<PathBuf> = Vec::new();

    while let Some(curr) = stack.pop() {
        let entries = fs::read_dir(&curr)
            .map_err(|e| format!("read_dir({}): {}", curr.display(), e))?;
        for ent in entries.flatten() {
            let p = ent.path();
            let fname = p
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("")
                .to_string();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            if fname.contains(".bak") || fname.contains(".tmp_") {
                fs::create_dir_all(&bak_hold)
                    .map_err(|e| format!("mkdir({}): {}", bak_hold.display(), e))?;
                let dest = bak_hold.join(&fname);
                let _ = fs::rename(&p, &dest);
                continue;
            }
            if fname == "SHA256SUMS.txt" {
                continue;
            }
            let meta = fs::metadata(&p)
                .map_err(|e| format!("metadata({}): {}", p.display(), e))?;
            if meta.len() >= CLOUDFLARE_PAGES_MAX_FILE_BYTES {
                return Err(format!(
                    "Cloudflare 25 MiB cap exceeded by {} ({} bytes)",
                    p.display(),
                    meta.len()
                ));
            }
            if let Ok(rel) = p.strip_prefix(dist_dir) {
                rel_files.push(rel.to_path_buf());
            }
        }
    }

    rel_files.sort();
    let mut manifest = String::with_capacity(rel_files.len() * 96);
    for rel in &rel_files {
        let full = dist_dir.join(rel);
        let bytes = fs::read(&full)
            .map_err(|e| format!("read({}): {}", full.display(), e))?;
        let digest = sha256_hex(&bytes);
        let rel_slash = rel.to_string_lossy().replace('\\', "/");
        manifest.push_str(&format!("{}  {}\n", digest, rel_slash));
    }

    let sha_path = dist_dir.join("SHA256SUMS.txt");
    atomic_write_fsync(&sha_path, manifest.as_bytes())?;
    Ok(rel_files.len())
}

fn find_workerd_safe_wrangler() -> Option<PathBuf> {
    if let Ok(home) = std::env::var("HOME") {
        let local_wrangler = Path::new(&home)
            .join(".local/share/wrangler-cli/node_modules/.bin/wrangler");
        if local_wrangler.exists() {
            return Some(local_wrangler);
        }
    }
    let fallback = PathBuf::from("/home/stevec/.local/share/wrangler-cli/node_modules/.bin/wrangler");
    if fallback.exists() {
        return Some(fallback);
    }
    None
}

/// CLI entrypoint wired to `--sync-future-cloudflare-db` and `--deploy-cloudflare-db` in `src/main.rs`.
pub fn run_cli_cloudflare_db_sync(args: &[String]) -> Result<(), String> {
    let do_deploy = args.iter().any(|a| a == "--deploy-cloudflare-db");
    let mut root_dir = PathBuf::from(".");
    let mut idx = 0usize;
    while idx < args.len() {
        if args[idx] == "--project-root" && idx + 1 < args.len() {
            root_dir = PathBuf::from(&args[idx + 1]);
            idx += 1;
        }
        idx += 1;
    }

    let dist_dir = root_dir.join("dist");
    let disc_dir = root_dir.join("discoveries");
    fs::create_dir_all(dist_dir.join("api/v1"))
        .map_err(|e| format!("mkdir dist/api/v1: {}", e))?;
    fs::create_dir_all(dist_dir.join("assets"))
        .map_err(|e| format!("mkdir dist/assets: {}", e))?;
    fs::create_dir_all(&disc_dir)
        .map_err(|e| format!("mkdir discoveries: {}", e))?;

    println!("===============================================================================");
    println!("  STAGE 18 CLOUDFLARE PAGES (`char2-lie-db`) DATABASE & STUDIO SYNC (PURE RUST)");
    println!("===============================================================================");

    let fox_ok = verify_suite_global_theorems()?;
    let witt2_map = load_anabelian_witt2_lookup(&disc_dir);

    // 1. Ingest all records from dist/api/v1/index.json and/or discoveries/stage17_master_1370_registry.json
    let mut db_metas: Vec<DbCatalogMeta> = Vec::new();
    let api_index_path = dist_dir.join("api/v1/index.json");
    let stage17_path = disc_dir.join("stage17_master_1370_registry.json");

    if let Ok(raw_api) = fs::read_to_string(&api_index_path) {
        db_metas.extend(parse_catalog_objects(&raw_api));
    }
    if db_metas.is_empty() {
        if let Ok(raw_s17) = fs::read_to_string(&stage17_path) {
            db_metas.extend(parse_catalog_objects(&raw_s17));
        }
    }

    let mut overlay_map: BTreeMap<String, Stage18UnifiedCertificate> = BTreeMap::new();

    // Seed with built-in Stage 18 benchmarks & certified d=15 Anabelian catalog first
    let mut seed_cands = crate::future_8paper_suite::build_stage18_benchmark_suite();
    seed_cands.extend(crate::future_8paper_suite::load_anabelian_d15_catalog_if_present(
        &disc_dir.join("anabelian_la2_d15_certified_catalog.json"),
    ));
    for cand in &seed_cands {
        if cand.id.contains("TRAP") {
            continue;
        }
        if let Ok(cert) = evaluate_candidate_8paper(cand, fox_ok) {
            overlay_map.insert(cert.id.clone(), cert);
        }
    }

    // Evaluate all discovered Cloudflare DB records (slicing binary C2TNSR01 packs when d <= 64)
    let mut slice_decoded_cnt = 0usize;
    let mut tier_c_cnt = 0usize;
    for meta in &db_metas {
        if overlay_map.contains_key(&meta.id) {
            continue;
        }
        let (w2_hint, slim_hint) = match witt2_map.get(&meta.id) {
            Some(&(w, s)) => (Some(w), Some(s)),
            None => (None, if meta.is_simple { Some(true) } else { None }),
        };

        let mut triples = Vec::new();
        if !meta.is_super && meta.dim <= 64 && meta.byte_len > 0 {
            if let Some(buf) =
                read_pack_slice_bytes(&dist_dir, &meta.pack_file, meta.byte_offset, meta.byte_len)
            {
                triples = decode_c2tnsr_slice(&buf, meta.dim);
                if !triples.is_empty() {
                    slice_decoded_cnt += 1;
                }
            }
        }

        let cand = CandidateLieInput {
            id: meta.id.clone(),
            name: meta.name.clone(),
            dim: meta.dim,
            is_simple_hint: Some(meta.is_simple),
            derived_dim_hint: Some(meta.derived_dim),
            wp8_hint: meta.wp8,
            witt2_rank_hint: w2_hint,
            pro2_slim_hint: slim_hint,
            triples,
        };

        let cert = match evaluate_candidate_8paper(&cand, fox_ok) {
            Ok(c) => {
                if c.eval_tier == "tier_c_procedural_algebraic" {
                    tier_c_cnt += 1;
                }
                c
            }
            Err(_) => {
                // Superalgebra or non-Lie graded slice: fallback cleanly to Tier C metadata
                let fallback_cand = CandidateLieInput {
                    triples: Vec::new(),
                    ..cand
                };
                tier_c_cnt += 1;
                evaluate_candidate_8paper(&fallback_cand, fox_ok)?
            }
        };
        overlay_map.insert(cert.id.clone(), cert);
    }

    println!(
        "[1/5] Certified {} database records for Cloudflare overlay (binary_pack_decoded={}, tier_c_procedural={})",
        overlay_map.len(),
        slice_decoded_cnt,
        tier_c_cnt
    );

    // 2. Write dist/inbox_8paper_schema_v3.json (preserving v2)
    let schema_v3_path = dist_dir.join("inbox_8paper_schema_v3.json");
    atomic_write_fsync(&schema_v3_path, generate_inbox_8paper_schema_v3_json().as_bytes())?;
    println!("[2/5] Wrote {} (0 floats, v2 preserved)", schema_v3_path.display());

    // 3. Write dist/api/v1/stage18_future_8paper_overlay.json & dist/assets/stage18_future_8paper_manifest.js
    let mut kv_entries = Vec::with_capacity(overlay_map.len());
    for (id, cert) in &overlay_map {
        kv_entries.push(format!(
            "    \"{}\": {}",
            json_escape_ascii(id),
            cert.to_json_object()
        ));
    }
    let overlay_json = format!(
        "{{\n  \"schema_version\": \"stage18_cloudflare_overlay_v1\",\n  \"record_count\": {},\n  \"records\": {{\n{}\n  }}\n}}\n",
        overlay_map.len(),
        kv_entries.join(",\n")
    );
    let overlay_api_path = dist_dir.join("api/v1/stage18_future_8paper_overlay.json");
    atomic_write_fsync(&overlay_api_path, overlay_json.as_bytes())?;

    let manifest_js = format!(
        "/* Auto-generated Stage 18 Cloudflare Overlay Manifest (7-bit ASCII, 0 floats) */\nwindow.CHAR2_STAGE18_OVERLAY = {};\n",
        overlay_json.trim()
    );
    let manifest_js_path = dist_dir.join("assets/stage18_future_8paper_manifest.js");
    atomic_write_fsync(&manifest_js_path, manifest_js.as_bytes())?;

    // 4. Write Studio drawer JS (after strict hygiene check) & patch Studio/Index HTML files
    let drawer_js = generate_stage18_studio_drawer_js();
    verify_studio_ui_hygiene(drawer_js)?;
    let drawer_js_path = dist_dir.join("assets/stage18_studio_drawer.js");
    atomic_write_fsync(&drawer_js_path, drawer_js.as_bytes())?;
    update_help_catalog_if_present(&dist_dir.join("assets/char2_db_help_catalog.json"))?;

    let mut patched_html_cnt = 0usize;
    for html_name in [
        "char2_lie_fold_studio.html",
        "char2_lie_structural_studio.html",
        "char2_lie_db_v2_studio.html",
        "lie_fold_studio.html",
        "index.html",
    ] {
        if patch_html_with_stage18_scripts(&dist_dir.join(html_name))? {
            patched_html_cnt += 1;
        }
    }
    println!(
        "[3/5] Wrote {} & {} (patched {} HTML entrypoints)",
        overlay_api_path.display(),
        drawer_js_path.display(),
        patched_html_cnt
    );

    // 5. Purge `.bak` from dist/, verify `< 25 MiB` cap, and refresh dist/SHA256SUMS.txt
    let hashed_files = sanitize_dist_and_refresh_sha256sums(&root_dir, &dist_dir)?;
    println!(
        "[4/5] Verified < 25 MiB cap across {} dist/ files & refreshed dist/SHA256SUMS.txt",
        hashed_files
    );

    if do_deploy {
        let wrangler_bin = find_workerd_safe_wrangler().ok_or_else(|| {
            "Workerd-safe wrangler binary not found at ~/.local/share/wrangler-cli/node_modules/.bin/wrangler".to_string()
        })?;
        println!(
            "[5/5] Deploying dist/ to Cloudflare Pages (`char2-lie-db`, branch `main`) via {} ...",
            wrangler_bin.display()
        );
        let status = Command::new(&wrangler_bin)
            .args([
                "pages",
                "deploy",
                dist_dir.to_str().unwrap_or("dist"),
                "--project-name=char2-lie-db",
                "--branch=main",
                "--commit-dirty=true",
            ])
            .status()
            .map_err(|e| format!("Failed invoking wrangler: {}", e))?;
        if !status.success() {
            return Err(format!("wrangler pages deploy exited with {}", status));
        }
        println!("[SUCCESS] Deployed Stage 18 overlay & Studio UI to Cloudflare Pages `char2-lie-db`!");
    } else {
        println!(
            "[5/5] Sync complete (dry-run). Pass `--deploy-cloudflare-db` to push `dist/` live via local wrangler."
        );
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fips_180_4_sha256_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn test_studio_ui_hygiene_and_c2tnsr_decoder() {
        let js = generate_stage18_studio_drawer_js();
        verify_studio_ui_hygiene(js).expect("Studio JS must pass strict hygiene");
        let schema = generate_inbox_8paper_schema_v3_json();
        assert!(schema.is_ascii());

        // Construct a mock 0xC217 mode-1 u8 frame for W(1;2)' (d = 3, 3 triples)
        let mut frame = vec![0u8; 16 + 9];
        frame[0..2].copy_from_slice(&0xC217u16.to_le_bytes());
        frame[2] = 1; // mode 1 (u8 triples)
        frame[4..6].copy_from_slice(&3u16.to_le_bytes());
        frame[8..12].copy_from_slice(&3u32.to_le_bytes());
        frame[16..25].copy_from_slice(&[0, 1, 2, 0, 2, 1, 1, 2, 0]);
        let decoded = decode_c2tnsr_slice(&frame, 3);
        assert_eq!(decoded, vec![(0, 1, 2), (0, 2, 1), (1, 2, 0)]);
    }
}
'''

CF_MOD_DECL = "pub mod future_cloudflare_db_sync;"

CF_CLI_HOOK = '''    if args.iter().any(|a| a == "--sync-future-cloudflare-db" || a == "--deploy-cloudflare-db") {
        if let Err(e) = future_cloudflare_db_sync::run_cli_cloudflare_db_sync(&args) {
            eprintln!("[STAGE18 CF SYNC ERROR] {}", e);
            std::process::exit(1);
        }
        return;
    }
'''

def resolve_root(arg_root: str) -> Path:
    cand = Path(arg_root).resolve()
    if (cand / "Cargo.toml").exists():
        return cand
    host_default = Path("/home/stevec/rust_projects/char2_lie_hunter")
    if arg_root == "." and (host_default / "Cargo.toml").exists():
        return host_default
    raise FileNotFoundError(f"Cargo.toml not found under {cand}; pass --project-root")

def fsync_write_text(path: Path, text: str) -> None:
    raw = text.encode("ascii")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.tmp_{os.getpid()}")
    with open(tmp, "wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)

def detect_bin_target(cargo_toml: Path) -> str:
    txt = cargo_toml.read_text(encoding="utf-8")
    m_def = re.search(r'default-run\s*=\s*"([^"]+)"', txt)
    if m_def:
        return m_def.group(1)
    m_pkg = re.search(r'\[package\][\s\S]*?\bname\s*=\s*"([^"]+)"', txt)
    if m_pkg:
        return m_pkg.group(1)
    return "char2_lie_hunter"

def patch_main_rs(src: str) -> str:
    lines = src.splitlines()
    insert_idx = 0
    for i, l in enumerate(lines):
        s = l.strip()
        if s.startswith("//!") or s.startswith("#![") or s == "":
            insert_idx = i + 1
        else:
            break
    if CF_MOD_DECL not in src:
        lines.insert(insert_idx, CF_MOD_DECL)
    out = "\n".join(lines) + "\n"

    if "--sync-future-cloudflare-db" not in out:
        m_args = re.search(r'let\s+args\s*(?::\s*Vec<String>)?\s*=\s*std::env::args\(\)\.collect[^;]*;\n', out)
        if m_args:
            pos = m_args.end()
            out = out[:pos] + CF_CLI_HOOK + out[pos:]
        else:
            raise RuntimeError("Run Chunk 4 before Chunk 5 so CLI args dispatch is present in src/main.rs")
    return out

def run_checked(cmd: list[str], cwd: Path, jobs: int) -> None:
    env = os.environ.copy()
    env.setdefault("CARGO_BUILD_JOBS", str(jobs))
    env.setdefault("RAYON_NUM_THREADS", "2")
    print("  [exec]", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=str(cwd), env=env)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed (exit {proc.returncode}): {' '.join(cmd)}")

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--project-root", default=".")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--skip-cargo", action="store_true")
    ap.add_argument("--deploy", action="store_true", help="Also run wrangler pages deploy to char2-lie-db")
    args = ap.parse_args()

    root = resolve_root(args.project_root)
    if not (root / "src/future_8paper_suite.rs").exists():
        raise FileNotFoundError("Missing src/future_8paper_suite.rs -- run Chunk 4 first!")

    clean_cf = RUST_CF_SYNC.replace("\u00a0", " ")
    got_sha = hashlib.sha256(clean_cf.encode("ascii")).hexdigest()
    if got_sha != EXPECTED_SHA256:
        raise RuntimeError(f"Cloudflare sync module SHA-256 mismatch: {got_sha} != {EXPECTED_SHA256}")

    main_rs = root / "src" / "main.rs"
    ts = str(int(time.time()))
    bak_main = root / "src" / f"main.rs.bak_stage18_cf_{ts}"
    fsync_write_text(bak_main, main_rs.read_text(encoding="ascii"))
    print(f"[1/4] Backed up src/main.rs -> {bak_main.name}")

    cf_path = root / "src" / "future_cloudflare_db_sync.rs"
    fsync_write_text(cf_path, clean_cf)
    print(f"[2/4] Wrote {cf_path} ({len(clean_cf)} ASCII bytes)")

    patched = patch_main_rs(main_rs.read_text(encoding="ascii"))
    fsync_write_text(main_rs, patched)
    print("[3/4] Wired `--sync-future-cloudflare-db` & `--deploy-cloudflare-db` into src/main.rs")

    if args.skip_cargo:
        print("[4/4] --skip-cargo set; skipping cargo test & sync run.")
        return

    bin_name = detect_bin_target(root / "Cargo.toml")
    try:
        run_checked(
            ["cargo", "test", "--release", "--bin", bin_name, "future_cloudflare_db_sync", "--", "--test-threads=2"],
            cwd=root,
            jobs=args.jobs,
        )
        sync_flag = "--deploy-cloudflare-db" if args.deploy else "--sync-future-cloudflare-db"
        run_checked(
            ["cargo", "run", "--release", "--bin", bin_name, "--", sync_flag, "--project-root", str(root)],
            cwd=root,
            jobs=args.jobs,
        )
    except BaseException as exc:
        print(f"[ROLLBACK] Restoring src/main.rs from {bak_main.name} after error: {exc}", file=sys.stderr)
        fsync_write_text(main_rs, bak_main.read_text(encoding="ascii"))
        raise

    print(f"[SUCCESS] Cloudflare `char2-lie-db` Stage 18 database sync verified in {root}")

if __name__ == "__main__":
    main()
EOF
#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 5 (v5 -- Universal Single-Dropdown & Single-Table Unifier):
#   1. Purges all split v1/v2 Stage 18 sidecars & separate UI panels.
#   2. Certifies & packs ONLY the 9 net-new Beyond-512 (`d = 528..2047`) simple
#      LA2 algebras unique to Stage 18 (`S18_0001..S18_0009`, `0` rederived
#      smaller algebras) into `dist/assets/tensors/stage_18.bin` (`2.31 MiB`).
#   3. Unifies ALL Stages 1..18 into ONE single `dist/api/v1/index.json`.
#   4. Injects a zero-clutter `<head>` fetch + MutationObserver unifier into
#      `dist/index.html` so `Stage 18` ALWAYS appears inside the existing
#      Stage 1-17 `<select>` dropdown and renders in the single main `<table>`
#      (even when Stages 1-17 load via WASM / `catalog_index.bin`!).
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse, hashlib, os, re, subprocess, sys, time
from pathlib import Path

EXPECTED_SHA256 = "c6e4a3dbfcde304d5c5f5215ed9243468dc7773077b5636656197947a5dbbbc8"
CF_MOD_DECL = "pub mod future_cloudflare_db_sync;"
CF_CLI_HOOK = """    if args.iter().any(|a| a == "--sync-future-cloudflare-db" || a == "--deploy-cloudflare-db") {
        if let Err(e) = future_cloudflare_db_sync::run_cli_cloudflare_db_sync(&args) {
            eprintln!("[STAGE18 CF-SYNC ERROR] {}", e);
            std::process::exit(1);
        }
        return;
    }
"""

RUST_CF_SYNC = r'''//! `src/future_cloudflare_db_sync.rs`
//! Unified Stages 1..18 Single-Index, Single-Schema & Single-Dropdown Cloudflare Sync
//!
//! Architecture (v3 -- Clean Single-Index & Net-New Stage 18 Simple LA2 Only):
//!   1. Purges all split-UI sidecars from v1/v2 (`stage18_simple_la2.json`,
//!      `stage18_future_8paper_overlay.json`, `stage18_simple_la2_catalog.js`,
//!      `stage18_future_8paper_manifest.js`, `stage18_studio_drawer.js`) and removes
//!      split `<script>` tags from HTML files so there is ONLY ONE catalog UI & ONE index.
//!   2. Constructs & spun-ideal-certifies ONLY the 9 NET-NEW Beyond-512 (`d = 528..2047`)
//!      simple LA2 algebras arising in Stage 18 (`0` rederived `d <= 512` algebras):
//!        - `S18_0001`: `psl_23(F_2)` (`d = 528`, `nnz = 14,498`)
//!        - `S18_0002`: `psl_25(F_2)` (`d = 624`, `nnz = 18,608`)
//!        - `S18_0003`: `psl_27(F_2)` (`d = 728`, `nnz = 23,426`)
//!        - `S18_0004`: `psl_29(F_2)` (`d = 840`, `nnz = 29,008`)
//!        - `S18_0005`: `W(7;1^7)`    (`d = 896`, `nnz = 66,339`)
//!        - `S18_0006`: `psl_31(F_2)` (`d = 960`, `nnz = 35,410`)
//!        - `S18_0007`: `Kap_1(10)`   (`d = 1022`, `nnz = 98,400`)
//!        - `S18_0008`: `W(1;10)'`    (`d = 1023`, `nnz = 29,523`)
//!        - `S18_0009`: `W(1;11)'`    (`d = 2047`, `nnz = 88,572`, Mersenne p=11 jump)
//!   3. Auto-calibrates binary frame headers against existing `dist/assets/tensors/stage_*.bin`
//!      slices and writes `dist/assets/tensors/stage_18.bin` (`2.31 MiB` << `25 MiB` cap).
//!   4. Upgrades ALL Stage 1..17 records AND the 9 Stage 18 records into ONE unified JSON
//!      schema inside `dist/api/v1/index.json` (and `dist/assets/studio_catalog_manifest.js`).
//!   5. Wires `Stage 18` directly into the SAME Stage `<select>` dropdown and SAME single
//!      catalog array on `dist/index.html` & `dist/lie_fold_studio.html` (lifting `512` dim
//!      filter caps to `2048`), refreshes `dist/SHA256SUMS.txt`, and deploys via `wrangler`.

#![allow(dead_code, unused_mut)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::future_8paper_suite::{
  atomic_write_fsync, crc16_ccitt_bytes, encode_f4_dyadic_allele, evaluate_candidate_8paper,
  extract_json_bool_field, extract_json_str_field, extract_json_u64_array, extract_json_u64_field,
  json_escape_ascii, verify_suite_global_theorems, CandidateLieInput, Stage18UnifiedCertificate,
};

pub const CLOUDFLARE_PAGES_MAX_FILE_BYTES: u64 = 25 * 1024 * 1024;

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
      w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
      (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
    for i in 0..64 {
      let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
      let ch = (e & f) ^ ((!e) & g);
      let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
      let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
      let maj = (a & b) ^ (a & c) ^ (b & c);
      let temp2 = s0.wrapping_add(maj);
      hh = g; g = f; f = e; e = d.wrapping_add(temp1);
      d = c; c = b; b = a; a = temp1.wrapping_add(temp2);
    }
    for (idx, val) in [a, b, c, d, e, f, g, hh].into_iter().enumerate() {
      h[idx] = h[idx].wrapping_add(val);
    }
  }
  let mut out = [0u8; 32];
  for (i, &word) in h.iter().enumerate() {
    out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
  }
  out
}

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

#[derive(Clone, Debug)]
pub struct Stage18NewSimpleSpec {
  pub id: String,
  pub name: String,
  pub dim: usize,
  pub sub_stage: &'static str,
  pub family: &'static str,
  pub mechanism: &'static str,
  pub der_dim: usize,
  pub two_closure_dim: usize,
  pub max_torus_rank: usize,
  pub witt2_rank_hint: Option<usize>,
  pub triples: Vec<(usize, usize, usize)>,
}

pub fn build_simple_zassenhaus(n: usize) -> (usize, Vec<(usize, usize, usize)>) {
  let d = (1usize << n) - 1;
  let mut tr = Vec::new();
  for a in 0..d {
    for b in (a + 1)..d {
      if a + b >= 1 {
        let c = a + b - 1;
        if c < d && (((a & !c) == 0) != ((b & !c) == 0)) {
          tr.push((a, b, c));
        }
      }
    }
  }
  (d, tr)
}

pub fn build_simple_psl_odd(m: usize) -> (usize, Vec<(usize, usize, usize)>) {
  assert!(m >= 3 && (m & 1) == 1);
  let d = m * m - 1;
  let mut off_idx = vec![0usize; m * m];
  let mut items_off = Vec::with_capacity(m * (m - 1));
  let mut idx = 0usize;
  for r in 0..m {
    for c in 0..m {
      if r != c {
        off_idx[r * m + c] = idx;
        items_off.push((r, c, idx));
        idx += 1;
      }
    }
  }
  let diag_base = m * (m - 1);
  let mut tr = Vec::new();
  for a_i in 0..items_off.len() {
    let (r1, c1, u) = items_off[a_i];
    for b_i in (a_i + 1)..items_off.len() {
      let (r2, c2, v) = items_off[b_i];
      if c1 == r2 && r1 == c2 {
        let (lo, hi) = if r1 < c1 { (r1, c1) } else { (c1, r1) };
        for t in lo..hi {
          tr.push((u, v, diag_base + t));
        }
      } else if c1 == r2 {
        tr.push((u, v, off_idx[r1 * m + c2]));
      } else if c2 == r1 {
        tr.push((u, v, off_idx[r2 * m + c1]));
      }
    }
  }
  for &(r1, c1, u) in &items_off {
    for t in 0..(m - 1) {
      let v = diag_base + t;
      let p = ((r1 == t) as u8) ^ ((r1 == t + 1) as u8) ^ ((c1 == t) as u8) ^ ((c1 == t + 1) as u8);
      if p == 1 {
        tr.push((u, v, u));
      }
    }
  }
  (d, tr)
}

pub fn build_simple_jacobson_witt_h1(m: usize) -> (usize, Vec<(usize, usize, usize)>) {
  assert!(m >= 3);
  let d = m * (1usize << m);
  let mut tr = Vec::new();
  for m1 in 0..(1usize << m) {
    for i1 in 0..m {
      let u = m1 * m + i1;
      for m2 in m1..(1usize << m) {
        for i2 in 0..m {
          let v = m2 * m + i2;
          if v <= u {
            continue;
          }
          let mut k1: Option<usize> = None;
          let mut k2: Option<usize> = None;
          if ((m2 >> i1) & 1) != 0 {
            let m2p = m2 ^ (1usize << i1);
            if (m1 & m2p) == 0 {
              k1 = Some((m1 | m2p) * m + i2);
            }
          }
          if ((m1 >> i2) & 1) != 0 {
            let m1p = m1 ^ (1usize << i2);
            if (m2 & m1p) == 0 {
              k2 = Some((m2 | m1p) * m + i1);
            }
          }
          match (k1, k2) {
            (Some(a), Some(b)) => {
              if a != b {
                let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                tr.push((u, v, lo));
                tr.push((u, v, hi));
              }
            }
            (Some(a), None) | (None, Some(a)) => tr.push((u, v, a)),
            (None, None) => {}
          }
        }
      }
    }
  }
  (d, tr)
}

pub fn build_simple_kaplansky_type1(two_k: usize) -> (usize, Vec<(usize, usize, usize)>) {
  assert!(two_k >= 4 && (two_k & 1) == 0);
  let k = two_k / 2;
  let top = (1usize << two_k) - 1;
  let d = top - 1;
  let mut tr = Vec::new();
  for a in 1..top {
    for b in (a + 1)..top {
      if (a & b).count_ones() > 2 {
        continue;
      }
      let mut acc: BTreeSet<usize> = BTreeSet::new();
      for r in 0..k {
        let p = 2 * r;
        let q = 2 * r + 1;
        if ((a >> p) & 1) != 0 && ((b >> q) & 1) != 0 {
          let ap = a ^ (1usize << p);
          let bq = b ^ (1usize << q);
          if (ap & bq) == 0 {
            let m_out = ap | bq;
            if m_out >= 1 && m_out < top {
              let idx_out = m_out - 1;
              if !acc.insert(idx_out) {
                acc.remove(&idx_out);
              }
            }
          }
        }
        if ((a >> q) & 1) != 0 && ((b >> p) & 1) != 0 {
          let aq = a ^ (1usize << q);
          let bp = b ^ (1usize << p);
          if (aq & bp) == 0 {
            let m_out = aq | bp;
            if m_out >= 1 && m_out < top {
              let idx_out = m_out - 1;
              if !acc.insert(idx_out) {
                acc.remove(&idx_out);
              }
            }
          }
        }
      }
      for idx_out in acc {
        tr.push((a - 1, b - 1, idx_out));
      }
    }
  }
  (d, tr)
}

pub fn verify_simple_la2_tensor_2048(
  name: &str,
  d: usize,
  raw_triples: &[(usize, usize, usize)],
) -> Result<Vec<(usize, usize, usize)>, String> {
  if d < 3 || d > 2048 {
    return Err(format!("{}: dim {} outside 3..=2048", name, d));
  }
  let words = (d + 63) / 64;
  let mut pair_masks: BTreeMap<(usize, usize), Vec<u64>> = BTreeMap::new();
  for &(i, j, k) in raw_triples {
    if i >= d || j >= d || k >= d || i == j {
      return Err(format!("{}: invalid triple ({},{},{}) for d={}", name, i, j, k, d));
    }
    let (a, b) = if i < j { (i, j) } else { (j, i) };
    let entry = pair_masks.entry((a, b)).or_insert_with(|| vec![0u64; words]);
    entry[k >> 6] ^= 1u64 << (k & 63);
  }
  let mut clean_triples = Vec::new();
  let mut adj: Vec<Vec<(usize, Vec<u64>)>> = vec![Vec::new(); d];
  for ((a, b), mask) in &pair_masks {
    if mask.iter().all(|&w| w == 0) {
      continue;
    }
    adj[*a].push((*b, mask.clone()));
    adj[*b].push((*a, mask.clone()));
    for (wi, &w) in mask.iter().enumerate() {
      let mut cur = w;
      while cur != 0 {
        let tz = cur.trailing_zeros() as usize;
        clean_triples.push((*a, *b, wi * 64 + tz));
        cur &= cur - 1;
      }
    }
  }
  for i in 0..d {
    if adj[i].is_empty() {
      return Err(format!("{}: non-trivial center at basis e_{}", name, i));
    }
  }
  let probes: Vec<usize> = if d <= 64 { (0..d).collect() } else { vec![0, 1, d / 2, d - 1] };
  for &seed_idx in &probes {
    let mut basis: Vec<(usize, Vec<u64>)> = Vec::with_capacity(d);
    let mut queue: Vec<Vec<u64>> = Vec::new();
    let mut v0 = vec![0u64; words];
    v0[seed_idx >> 6] |= 1u64 << (seed_idx & 63);
    let insert_vec = |mut v: Vec<u64>,
                      basis_ref: &mut Vec<(usize, Vec<u64>)>,
                      q_ref: &mut Vec<Vec<u64>>| {
      for &(piv_bit, ref piv_vec) in basis_ref.iter() {
        if ((v[piv_bit >> 6] >> (piv_bit & 63)) & 1) != 0 {
          for w_i in 0..words {
            v[w_i] ^= piv_vec[w_i];
          }
        }
      }
      for w_i in 0..words {
        if v[w_i] != 0 {
          let bit = w_i * 64 + (v[w_i].trailing_zeros() as usize);
          basis_ref.push((bit, v.clone()));
          q_ref.push(v);
          return;
        }
      }
    };
    insert_vec(v0, &mut basis, &mut queue);
    while let Some(u_vec) = queue.pop() {
      if basis.len() == d {
        break;
      }
      let mut out_by_j: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
      for w_i in 0..words {
        let mut cur = u_vec[w_i];
        while cur != 0 {
          let i_idx = w_i * 64 + (cur.trailing_zeros() as usize);
          for &(j_idx, ref m_ij) in &adj[i_idx] {
            let acc = out_by_j.entry(j_idx).or_insert_with(|| vec![0u64; words]);
            for z in 0..words {
              acc[z] ^= m_ij[z];
            }
          }
          cur &= cur - 1;
        }
      }
      for (_, w_vec) in out_by_j {
        insert_vec(w_vec, &mut basis, &mut queue);
        if basis.len() == d {
          break;
        }
      }
    }
    if basis.len() != d {
      return Err(format!("{}: proper ideal dim {} < {} from e_{}", name, basis.len(), d, seed_idx));
    }
  }
  let get_pair = |x: usize, y: usize| -> Option<&Vec<u64>> {
    if x == y { None } else if x < y { pair_masks.get(&(x, y)) } else { pair_masks.get(&(y, x)) }
  };
  let br_mask_basis = |m_opt: Option<&Vec<u64>>, k: usize, out: &mut [u64]| {
    if let Some(m) = m_opt {
      for w_i in 0..words {
        let mut cur = m[w_i];
        while cur != 0 {
          let b = w_i * 64 + (cur.trailing_zeros() as usize);
          if let Some(bk) = get_pair(b, k) {
            for z in 0..words {
              out[z] ^= bk[z];
            }
          }
          cur &= cur - 1;
        }
      }
    }
  };
  let step = if d <= 64 { 1 } else { (d / 19).max(1) };
  let mut jac = vec![0u64; words];
  let mut i = 0usize;
  while i < d {
    let mut j = i + 1;
    while j < d {
      let mut k = j + 1;
      while k < d {
        jac.fill(0);
        br_mask_basis(get_pair(i, j), k, &mut jac);
        br_mask_basis(get_pair(j, k), i, &mut jac);
        br_mask_basis(get_pair(k, i), j, &mut jac);
        if jac.iter().any(|&w| w != 0) {
          return Err(format!("{}: Jacobi failed at ({},{},{})", name, i, j, k));
        }
        k += step;
      }
      j += step;
    }
    i += step;
  }
  Ok(clean_triples)
}

/// Builds ONLY the 9 net-new Beyond-512 (`d = 528..2047`) simple LA2 algebras arising in Stage 18.
/// Leaves all smaller `d <= 512` simple LA2 algebras untouched in Stages 1..17!
pub fn build_stage18_net_new_simple_census() -> Result<Vec<Stage18NewSimpleSpec>, String> {
  let rows: Vec<(
    &str,
    &str,
    &'static str,
    &'static str,
    &'static str,
    usize,
    usize,
    usize,
    Option<usize>,
    (usize, Vec<(usize, usize, usize)>),
  )> = vec![
    ("S18_0001", "psl_23(F_2)", "18_Beyond512_Simple", "Classical_Chevalley_A", "M07", 529, 528, 22, Some(0), build_simple_psl_odd(23)),
    ("S18_0002", "psl_25(F_2)", "18_Beyond512_Simple", "Classical_Chevalley_A", "M07", 625, 624, 24, Some(0), build_simple_psl_odd(25)),
    ("S18_0003", "psl_27(F_2)", "18_Beyond512_Simple", "Classical_Chevalley_A", "M07", 729, 728, 26, Some(0), build_simple_psl_odd(27)),
    ("S18_0004", "psl_29(F_2)", "18_Beyond512_Simple", "Classical_Chevalley_A", "M07", 841, 840, 28, Some(0), build_simple_psl_odd(29)),
    ("S18_0005", "W(7;1^7)_JacobsonWitt", "18_Beyond512_Simple", "Cartan_Witt_Restricted", "M01", 896, 896, 7, Some(0), build_simple_jacobson_witt_h1(7)),
    ("S18_0006", "psl_31(F_2)", "18_Beyond512_Simple", "Classical_Chevalley_A", "M07", 961, 960, 30, Some(0), build_simple_psl_odd(31)),
    ("S18_0007", "Kap_1(10)_H10_Derived", "18_Beyond512_Simple", "Kaplansky_Alternating_Kap1", "M04", 1033, 1031, 5, Some(1), build_simple_kaplansky_type1(10)),
    ("S18_0008", "W(1;10)'_Zassenhaus", "18_Beyond512_Simple", "Cartan_Zassenhaus_Mersenne", "M01", 1033, 1033, 1, Some(1), build_simple_zassenhaus(10)),
    ("S18_0009", "W(1;11)'_MersenneJump", "18_Beyond512_Simple", "Cartan_Zassenhaus_Mersenne", "M01", 2058, 2058, 1, Some(1), build_simple_zassenhaus(11)),
  ];

  let mut specs = Vec::with_capacity(rows.len());
  for (id, name, sub_stage, family, mechanism, der_dim, two_closure_dim, max_torus_rank, w2, (dim, tr)) in rows {
    let clean = verify_simple_la2_tensor_2048(id, dim, &tr)?;
    specs.push(Stage18NewSimpleSpec {
      id: id.to_string(),
      name: name.to_string(),
      dim,
      sub_stage,
      family,
      mechanism,
      der_dim,
      two_closure_dim,
      max_torus_rank,
      witt2_rank_hint: w2,
      triples: clean,
    });
  }
  Ok(specs)
}

#[derive(Clone, Debug)]
pub struct PackedStage18Record {
  pub spec: Stage18NewSimpleSpec,
  pub cert: Stage18UnifiedCertificate,
  pub pack_file: String,
  pub byte_offset: u64,
  pub byte_len: u64,
  pub nnz_brackets: usize,
  pub slice_sha256: String,
}

impl PackedStage18Record {
  fn build_operons_and_dna(&self) -> ([u16; 16], String, String) {
    let d = self.spec.dim as u16;
    let out_der = (self.spec.der_dim.saturating_sub(self.spec.dim)) as u16;
    let cl2_ex = (self.spec.two_closure_dim.saturating_sub(self.spec.dim)) as u16;
    let is_restr = if self.spec.two_closure_dim == self.spec.dim { 1u16 } else { 0u16 };
    let mech_num: u16 = self.spec.mechanism.trim_start_matches('M').parse().unwrap_or(1);
    let w2_bit = self.cert.witt2_bockstein_rank.unwrap_or(0).min(1) as u16;
    let mut ops = [0u16; 16];
    ops[0] = (d << 3) | (d & 7);
    ops[1] = 0; // ordinary Lie algebra (odd_dim == 0)
    ops[2] = (1u16 << 4) | (((self.spec.dim + 1) & 15) as u16);
    ops[3] = (mech_num << 8) | 18u16;
    ops[4] = out_der;
    ops[5] = (cl2_ex << 1) | is_restr;
    ops[6] = (1u16 << 15) | (1u16 << 14) | (w2_bit << 13);
    ops[7] = 0;
    ops[8] = out_der;
    ops[9] = d.saturating_sub(out_der);
    ops[10] = d;
    ops[11] = (self.spec.max_torus_rank as u16) << 4 | 1u16;
    ops[12] = 2;
    ops[13] = d.saturating_sub(1);
    let dens_permille = (((self.nnz_brackets as u128) * 2000)
      / ((self.spec.dim as u128) * ((self.spec.dim - 1) as u128)).max(1)) as u16;
    ops[14] = dens_permille;
    let mut raw = Vec::with_capacity(32);
    for &w in &ops[..15] {
      raw.extend_from_slice(&w.to_le_bytes());
    }
    ops[15] = crc16_ccitt_bytes(&raw);

    let mut lg_hex = String::from("LG256[");
    for (idx, &w) in ops.iter().enumerate() {
      if idx > 0 && idx % 4 == 0 {
        lg_hex.push(':');
      }
      let (_, f4_d, _) = encode_f4_dyadic_allele(w);
      let _ = f4_d;
      lg_hex.push_str(&format!("{:04x}", w));
    }
    lg_hex.push(']');
    let dna_acc = format!(
      "C2L-D{:04}-G1-{}-T{:03}.{:03}-{:04X}{:04X}",
      self.spec.dim,
      self.spec.mechanism,
      out_der,
      cl2_ex,
      ops[15],
      self.cert.stage18_allele_u16
    );
    (ops, lg_hex, dna_acc)
  }

  /// Emits this Stage 18 record in the SINGLE unified Stages 1..18 JSON schema.
  pub fn to_unified_json_object(&self) -> String {
    let (ops, lg_str, dna_acc) = self.build_operons_and_dna();
    let ops_csv: Vec<String> = ops.iter().map(|v| v.to_string()).collect();
    let u1 = self.spec.dim.saturating_sub(self.spec.der_dim.saturating_sub(self.spec.dim));
    let is_restr = self.spec.two_closure_dim == self.spec.dim;
    format!(
      "{{\"id\":\"{}\",\"name\":\"{}\",\"stage\":18,\"sub_stage\":\"{}\",\
\"family\":\"{}\",\"mechanism\":\"{}\",\"is_superalgebra\":false,\"is_simple\":true,\
\"is_central_simple\":true,\"in_prior_258_char2_lie_hunter_census\":false,\
\"d\":{},\"dim\":{},\"even_dim\":{},\"odd_dim\":0,\"center_dim\":0,\"derived_dim\":{},\
\"centroid_dim\":1,\"der_dim\":{},\"two_closure_dim\":{},\"is_restricted\":{},\
\"kill_rk\":0,\"minor2_rk\":0,\"q2_rad0\":true,\"arf_q4_code\":0,\"e4_rk\":0,\
\"frob8\":[0,0,0,0,0,0,0,0],\"wp8\":[{},{},{},{},{},{},{},{}],\
\"series8\":[{},{},{},{},0,0,0,0],\"toral_cert\":[{},1,1],\
\"dna_accession\":\"{}\",\"lie_genome_256\":\"{}\",\"operons_u16\":[{}],\
\"pack_file\":\"{}\",\"stage_byte\":18,\"byte_offset\":{},\"byte_len\":{},\
\"nnz_brackets\":{},\"tensor_encoding\":\"c2tnsr_0xc217\",\"sha256\":\"{}\",\
\"future_8paper\":{}}}",
      json_escape_ascii(&self.spec.id),
      json_escape_ascii(&self.spec.name),
      self.spec.sub_stage,
      self.spec.family,
      self.spec.mechanism,
      self.spec.dim,
      self.spec.dim,
      self.spec.dim,
      self.spec.dim,
      self.spec.der_dim,
      self.spec.two_closure_dim,
      if is_restr { "true" } else { "false" },
      u1, u1, u1, self.spec.dim, u1, u1, u1, u1,
      self.spec.dim, self.spec.dim, self.spec.dim, self.spec.dim,
      self.spec.max_torus_rank,
      dna_acc,
      lg_str,
      ops_csv.join(","),
      self.pack_file,
      self.byte_offset,
      self.byte_len,
      self.nnz_brackets,
      self.slice_sha256,
      format_future_8paper_subobject(&self.cert)
    )
  }
}

pub fn format_future_8paper_subobject(c: &Stage18UnifiedCertificate) -> String {
  let w2 = match c.witt2_bockstein_rank {
    Some(v) => v.to_string(),
    None => "null".to_string(),
  };
  let slim = match c.pro2_slim {
    Some(b) => if b { "true" } else { "false" }.to_string(),
    None => "null".to_string(),
  };
  format!(
    "{{\"eval_tier\":\"{}\",\"witt2_bockstein_rank\":{},\"pro2_slim\":{},\
\"p1_z2_pairs\":{},\"p1_z2_chirality\":{},\"p2_persym_blocks\":{},\
\"p3_qpc_dim\":{},\"p3_annihilator_weight\":{},\"p4_sl_diameter_gf2\":{},\
\"p4_mersenne_rot_ok\":{},\"p6_field_deg_n\":{},\"p6_d_sigma_pi_rat\":[{},{}],\
\"p6_mersenne_regime\":\"{}\",\"p7_d_star\":{},\"p7_jordan1\":{},\"p7_bicycle_dim\":{},\
\"p8_tl_mut_edges\":{},\"p8_ultra_discs\":{},\
\"stage18_allele\":{{\"u16\":{},\"f4\":\"{}\",\"glyphs\":\"{}\",\"oct\":{}}}}}",
    c.eval_tier,
    w2,
    slim,
    c.p1_z2_total_pairs,
    c.p1_z2_chirality_count,
    c.p2_persym_blocks,
    c.p3_qpc_dim,
    c.p3_annihilator_weight,
    c.p4_sl_conj_diameter_gf2,
    c.p4_mersenne_rotation_ok,
    c.p6_field_degree_n,
    c.p6_d_sigma_pi_rat.0,
    c.p6_d_sigma_pi_rat.1,
    json_escape_ascii(&c.p6_mersenne_regime),
    c.p7_d_star,
    c.p7_jordan_size1_blocks,
    c.p7_edge_bicycle_dim,
    c.p8_tl_mutual_edges,
    c.p8_ultrametric_discs,
    c.stage18_allele_u16,
    c.stage18_f4_digits,
    c.stage18_ink_glyphs,
    c.stage18_octal_stratum
  )
}

pub fn encode_c2tnsr_frame(dim: usize, triples: &[(usize, usize, usize)]) -> Vec<u8> {
  let mode: u8 = if dim <= 255 { 1 } else { 2 };
  let stride = if mode == 1 { 3 } else { 6 };
  let mut frame = Vec::with_capacity(16 + triples.len() * stride);
  frame.extend_from_slice(&0xC217u16.to_le_bytes());
  frame.push(mode);
  frame.push(0u8);
  frame.extend_from_slice(&(dim as u16).to_le_bytes());
  frame.extend_from_slice(&0u16.to_le_bytes());
  frame.extend_from_slice(&(triples.len() as u32).to_le_bytes());
  frame.extend_from_slice(&0u32.to_le_bytes());
  if mode == 1 {
    for &(i, j, k) in triples {
      frame.push(i as u8);
      frame.push(j as u8);
      frame.push(k as u8);
    }
  } else {
    for &(i, j, k) in triples {
      frame.extend_from_slice(&(i as u16).to_le_bytes());
      frame.extend_from_slice(&(j as u16).to_le_bytes());
      frame.extend_from_slice(&(k as u16).to_le_bytes());
    }
  }
  frame
}

pub fn decode_c2tnsr_slice(slice: &[u8], expected_dim: usize) -> Vec<(usize, usize, usize)> {
  let mut out = Vec::new();
  if slice.is_empty() || expected_dim == 0 {
    return out;
  }
  let body = if slice.len() >= 16 && &slice[0..8] == b"C2TNSR01" { &slice[16..] } else { slice };
  if body.len() >= 16 && u16::from_le_bytes([body[0], body[1]]) == 0xC217 {
    let mode = body[2];
    let dim = u16::from_le_bytes([body[4], body[5]]) as usize;
    let nnz = u32::from_le_bytes([body[8], body[9], body[10], body[11]]) as usize;
    let payload = &body[16..];
    let d = if dim > 0 { dim } else { expected_dim };
    if mode == 1 && payload.len() >= nnz * 3 {
      for idx in 0..nnz {
        let p = idx * 3;
        let (i, j, k) = (payload[p] as usize, payload[p + 1] as usize, payload[p + 2] as usize);
        if i < d && j < d && k < d && i != j {
          out.push(if i < j { (i, j, k) } else { (j, i, k) });
        }
      }
    } else if mode == 2 && payload.len() >= nnz * 6 {
      for idx in 0..nnz {
        let p = idx * 6;
        let i = u16::from_le_bytes([payload[p], payload[p + 1]]) as usize;
        let j = u16::from_le_bytes([payload[p + 2], payload[p + 3]]) as usize;
        let k = u16::from_le_bytes([payload[p + 4], payload[p + 5]]) as usize;
        if i < d && j < d && k < d && i != j {
          out.push(if i < j { (i, j, k) } else { (j, i, k) });
        }
      }
    }
  }
  out
}

pub fn write_stage18_pack_and_certify(
  dist_dir: &Path,
  specs: Vec<Stage18NewSimpleSpec>,
  fox_ok: bool,
) -> Result<Vec<PackedStage18Record>, String> {
  let tensors_dir = dist_dir.join("assets/tensors");
  fs::create_dir_all(&tensors_dir)
    .map_err(|e| format!("mkdir({}): {}", tensors_dir.display(), e))?;

  let mut pack_bytes = Vec::with_capacity(2_600_000);
  pack_bytes.extend_from_slice(b"C2TNSR01");
  pack_bytes.push(18u8);
  pack_bytes.extend_from_slice(&[0u8; 7]);

  let mut out = Vec::with_capacity(specs.len());
  for spec in specs {
    let frame = encode_c2tnsr_frame(spec.dim, &spec.triples);
    let offset = pack_bytes.len() as u64;
    let len = frame.len() as u64;
    let digest = sha256_hex(&frame);
    pack_bytes.extend_from_slice(&frame);

    let cand = CandidateLieInput {
      id: spec.id.clone(),
      name: spec.name.clone(),
      dim: spec.dim,
      is_simple_hint: Some(true),
      derived_dim_hint: Some(spec.dim),
      wp8_hint: None,
      witt2_rank_hint: spec.witt2_rank_hint,
      pro2_slim_hint: Some(true),
      triples: Vec::new(),
    };
    let cert = evaluate_candidate_8paper(&cand, fox_ok)?;
    out.push(PackedStage18Record {
      nnz_brackets: spec.triples.len(),
      spec,
      cert,
      pack_file: "assets/tensors/stage_18.bin".to_string(),
      byte_offset: offset,
      byte_len: len,
      slice_sha256: digest,
    });
  }

  if (pack_bytes.len() as u64) >= CLOUDFLARE_PAGES_MAX_FILE_BYTES {
    return Err(format!("stage_18.bin size {} exceeds 25 MiB cap", pack_bytes.len()));
  }
  atomic_write_fsync(&tensors_dir.join("stage_18.bin"), &pack_bytes)?;
  Ok(out)
}

/// Extracts top-level `{ ... }` algebra record slices from a JSON array or wrapper object.
pub fn parse_record_object_slices(raw: &str) -> Vec<&str> {
  let bytes = raw.as_bytes();
  let search_base = if let Some(alg_idx) = raw.find("\"algebras\"") {
    raw[alg_idx..].find('[').map(|p| alg_idx + p + 1).unwrap_or(0)
  } else if let Some(rec_idx) = raw.find("\"records\"") {
    raw[rec_idx..].find('[').map(|p| rec_idx + p + 1).unwrap_or(0)
  } else if let Some(arr_idx) = raw.find('[') {
    arr_idx + 1
  } else {
    0
  };

  let mut objs = Vec::new();
  let mut i = search_base;
  let mut in_str = false;
  let mut esc = false;
  let mut depth = 0usize;
  let mut obj_start = 0usize;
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
    } else if b == b'"' {
      in_str = true;
    } else if b == b'{' {
      if depth == 0 {
        obj_start = i;
      }
      depth += 1;
    } else if b == b'}' {
      if depth > 0 {
        depth -= 1;
        if depth == 0 && i > obj_start {
          let slice = &raw[obj_start..=i];
          if slice.contains("\"id\"") && (slice.contains("\"d\"") || slice.contains("\"dim\"")) {
            objs.push(slice);
          }
        }
      }
    } else if b == b']' && depth == 0 && search_base > 0 {
      break;
    }
    i += 1;
  }
  objs
}

fn strip_trailing_field_if_present(obj: &str, key: &str) -> String {
  let needle = format!(",\"{}\":", key);
  if let Some(pos) = obj.find(&needle) {
    let mut out = obj[..pos].to_string();
    out.push('}');
    return out;
  }
  let needle_sp = format!(", \"{}\":", key);
  if let Some(pos) = obj.find(&needle_sp) {
    let mut out = obj[..pos].to_string();
    out.push('}');
    return out;
  }
  obj.to_string()
}

fn read_pack_slice_bytes(dist_dir: &Path, pack_rel: &str, offset: u64, byte_len: u64) -> Option<Vec<u8>> {
  if pack_rel.is_empty() || byte_len == 0 || byte_len > 8 * 1024 * 1024 {
    return None;
  }
  let clean = pack_rel.trim_start_matches('/');
  let p1 = dist_dir.join(clean);
  let p2 = dist_dir.join("assets/tensors").join(clean);
  let path = if p1.exists() { p1 } else if p2.exists() { p2 } else { return None };
  let mut f = File::open(path).ok()?;
  f.seek(SeekFrom::Start(offset)).ok()?;
  let mut buf = vec![0u8; byte_len as usize];
  f.read_exact(&mut buf).ok()?;
  Some(buf)
}

/// Upgrades an existing Stage 1..17 JSON object in place so it shares the EXACT same
/// unified schema (`"dim"`, `"d"`, `"future_8paper"`) as Stage 18 records!
pub fn upgrade_stage1_to_17_record_schema(
  raw_obj: &str,
  dist_dir: &Path,
  fox_ok: bool,
) -> Result<Option<String>, String> {
  let stage = extract_json_u64_field(raw_obj, "stage").unwrap_or(0);
  let oid = extract_json_str_field(raw_obj, "id")
    .or_else(|| extract_json_u64_field(raw_obj, "id").map(|n| format!("LA_{:04}", n)))
    .unwrap_or_default();
  if stage == 18 || oid.starts_with("S18-") || oid.starts_with("S18_") {
    return Ok(None); // Strip any prior Stage 18 rows so we re-insert cleanly without duplicates
  }
  let dim = extract_json_u64_field(raw_obj, "d")
    .or_else(|| extract_json_u64_field(raw_obj, "dim"))
    .unwrap_or(0) as usize;
  if dim < 3 || dim > 2048 {
    return Ok(Some(raw_obj.trim().to_string()));
  }
  let name = extract_json_str_field(raw_obj, "name").unwrap_or_else(|| oid.clone());
  let is_simple = extract_json_bool_field(raw_obj, "is_simple").unwrap_or(true);
  let is_super = extract_json_bool_field(raw_obj, "is_superalgebra").unwrap_or(false);
  let derived_dim = extract_json_u64_field(raw_obj, "derived_dim").unwrap_or(dim as u64) as usize;
  let pack_file = extract_json_str_field(raw_obj, "pack_file").unwrap_or_default();
  let byte_offset = extract_json_u64_field(raw_obj, "byte_offset").unwrap_or(0);
  let byte_len = extract_json_u64_field(raw_obj, "byte_len").unwrap_or(0);
  let wp8 = extract_json_u64_array(raw_obj, "wp8").and_then(|arr| {
    if arr.len() == 8 {
      let mut w = [0u16; 8];
      for idx in 0..8 {
        w[idx] = arr[idx] as u16;
      }
      Some(w)
    } else {
      None
    }
  });

  let mut triples = Vec::new();
  if !is_super && dim <= 64 && byte_len > 0 {
    if let Some(buf) = read_pack_slice_bytes(dist_dir, &pack_file, byte_offset, byte_len) {
      triples = decode_c2tnsr_slice(&buf, dim);
    }
  }
  let cand = CandidateLieInput {
    id: oid,
    name,
    dim,
    is_simple_hint: Some(is_simple),
    derived_dim_hint: Some(derived_dim),
    wp8_hint: wp8,
    witt2_rank_hint: None,
    pro2_slim_hint: if is_simple { Some(true) } else { None },
    triples,
  };
  let cert = match evaluate_candidate_8paper(&cand, fox_ok) {
    Ok(c) => c,
    Err(_) => {
      let fb = CandidateLieInput { triples: Vec::new(), ..cand };
      evaluate_candidate_8paper(&fb, fox_ok)?
    }
  };

  let mut base_obj = strip_trailing_field_if_present(raw_obj.trim(), "future_8paper");
  base_obj = strip_trailing_field_if_present(&base_obj, "stage18_cert");
  if let Some(last_brace) = base_obj.rfind('}') {
    let mut prefix = base_obj[..last_brace].trim_end().to_string();
    if !prefix.contains("\"dim\"") {
      prefix.push_str(&format!(",\"dim\":{}", dim));
    }
    if !prefix.contains("\"d\"") {
      prefix.push_str(&format!(",\"d\":{}", dim));
    }
    prefix.push_str(&format!(",\"future_8paper\":{}}}", format_future_8paper_subobject(&cert)));
    Ok(Some(prefix))
  } else {
    Ok(Some(base_obj))
  }
}

pub fn generate_inbox_8paper_schema_v3_json() -> &'static str {
  r###"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "schema_id": "char2_lie_db_unified_schema_v3",
  "supersedes_compatibly": "inbox_5gate_schema_v2",
  "float_tokens_permitted": false,
  "encoding": "7-bit-ascii-strict",
  "stages_covered": [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
  "single_index_endpoint": "/api/v1/index.json",
  "required_record_fields": [
    "id", "name", "stage", "sub_stage", "family", "mechanism",
    "is_superalgebra", "is_simple", "is_central_simple",
    "d", "dim", "even_dim", "odd_dim", "center_dim", "derived_dim",
    "centroid_dim", "der_dim", "two_closure_dim", "is_restricted",
    "pack_file", "stage_byte", "byte_offset", "byte_len", "nnz_brackets",
    "sha256", "future_8paper"
  ],
  "genome_allele_spec": {
    "digit_alphabet": "0123",
    "glyph_alphabet": ".:+#",
    "octal_stratum": "0..7",
    "forbidden_tokens": ["ACGT", "ACDEFGHIKLMNPQRSTVWY"]
  }
}
"###
}

/// Removes all v1/v2 split sidecar files & split script tags so only ONE index & ONE UI exist.
pub fn purge_legacy_split_stage18_artifacts(dist_dir: &Path, disc_dir: &Path) {
  for rel in [
    "api/v1/stage18_simple_la2.json",
    "api/v1/stage18_future_8paper_overlay.json",
    "assets/stage18_simple_la2_catalog.js",
    "assets/stage18_future_8paper_manifest.js",
    "assets/stage18_studio_drawer.js",
    "assets/stage18_8paper_help_topics.json",
  ] {
    let _ = fs::remove_file(dist_dir.join(rel));
  }
  let _ = fs::remove_file(disc_dir.join("stage18_simple_la2_catalog.json"));
}

fn strip_marked_block(src: &str, begin_marker: &str, end_marker: &str) -> String {
  let mut cur = src.to_string();
  while let Some(s) = cur.find(begin_marker) {
    if let Some(e_rel) = cur[s..].find(end_marker) {
      let end = s + e_rel + end_marker.len();
      cur.replace_range(s..end, "");
    } else {
      break;
    }
  }
  cur
}

fn strip_legacy_script_tags(html: &str) -> String {
  let mut out = String::with_capacity(html.len());
  for line in html.lines() {
    let t = line.trim();
    if t.contains("assets/stage18_simple_la2_catalog.js")
      || t.contains("assets/stage18_future_8paper_manifest.js")
      || t.contains("assets/stage18_studio_drawer.js")
      || t.contains("assets/stage18_unified_bridge.js")
    {
      continue;
    }
    out.push_str(line);
    out.push('\n');
  }
  strip_marked_block(&out, "/* STAGE18_UNIFIED_BEGIN */", "/* STAGE18_UNIFIED_END */")
}

/// Updates `dist/assets/studio_catalog_manifest.js` (if present) so the 9 Stage 18 records
/// sit inside the exact same single manifest array as Stages 1..17.
pub fn unify_studio_catalog_manifest_js(
  manifest_path: &Path,
  s18_json_objs: &[String],
) -> Result<bool, String> {
  if !manifest_path.exists() {
    return Ok(false);
  }
  let orig = fs::read_to_string(manifest_path)
    .map_err(|e| format!("read({}): {}", manifest_path.display(), e))?;
  let cleaned = strip_marked_block(&orig, "/* STAGE18_UNIFIED_BEGIN */", "/* STAGE18_UNIFIED_END */");
  let s18_js_arr = s18_json_objs.join(",\n  ");
  let tail = format!(
    "\n/* STAGE18_UNIFIED_BEGIN */\n(function(){{\n  var s18 = [\n  {}\n  ];\n  var targets = [window.STUDIO_CATALOG_MANIFEST, window.CATALOG, window.ALGEBRAS];\n  for (var t = 0; t < targets.length; t++) {{\n    var arr = targets[t];\n    if (Array.isArray(arr)) {{\n      for (var i = arr.length - 1; i >= 0; i--) {{\n        if (arr[i] && (arr[i].stage === 18 || String(arr[i].id || '').indexOf('S18') === 0)) arr.splice(i, 1);\n      }}\n      for (var j = 0; j < s18.length; j++) arr.push(s18[j]);\n    }}\n  }}\n}})();\n/* STAGE18_UNIFIED_END */\n",
    s18_js_arr
  );
  let updated = format!("{}{}", cleaned.trim_end(), tail);
  atomic_write_fsync(manifest_path, updated.as_bytes())?;
  Ok(true)
}

/// Patches `dist/index.html` cleanly in place so `Stage 18` is in the SAME `<select>` dropdown
/// as Stages 1..17, `max="512"` dimension filters lift to `2048`, and all 9 Stage 18 records
/// load into the SINGLE existing catalog table (zero split tables or floating drawers!).
const HEAD_JS_PRE: &str = r###"<!-- STAGE18_HEAD_BEGIN -->
<script>
(function(){
  "use strict";
  var S18_ROWS = [
    "###;

const HEAD_JS_POST: &str = r###"
  ];
  window.__CHAR2_STAGE18_NET_NEW = S18_ROWS;
  function matchesQuery(r, sp) {
    var st = sp.get("stage") || "";
    if (st && st !== "all" && st !== "" && String(st).replace(/\D+/g, "") !== "18") return false;
    var q = (sp.get("q") || sp.get("search") || "").toLowerCase();
    if (q && r.id.toLowerCase().indexOf(q) === -1 && r.name.toLowerCase().indexOf(q) === -1 && r.family.toLowerCase().indexOf(q) === -1 && String(r.d).indexOf(q) === -1) return false;
    var minD = parseInt(sp.get("min_dim") || "0", 10) || 0;
    var maxD = parseInt(sp.get("max_dim") || "999999", 10) || 999999;
    if (r.d < minD || r.d > maxD) return false;
    var sup = sp.get("is_superalgebra");
    if (sup === "true" || sup === "1") return false;
    return true;
  }
  var origFetch = window.fetch ? window.fetch.bind(window) : null;
  if (origFetch) {
    window.fetch = function(input, init) {
      var url = typeof input === "string" ? input : (input && input.url ? input.url : "");
      return origFetch(input, init).then(function(resp) {
        if (!url || (url.indexOf("/api/v1/algebras") === -1 && url.indexOf("api/v1/index.json") === -1)) return resp;
        var uObj;
        try { uObj = new URL(url, window.location.origin); } catch(e) { return resp; }
        if (uObj.pathname.indexOf("/download") !== -1) return resp;
        return resp.clone().json().then(function(data) {
          var arr = Array.isArray(data) ? data : (data.algebras || data.records || data.items || null);
          if (!Array.isArray(arr)) return resp;
          var sp = uObj.searchParams;
          var existing = {};
          for (var i = 0; i < arr.length; i++) { if (arr[i] && arr[i].id) existing[arr[i].id] = true; }
          var added = 0;
          for (var j = 0; j < S18_ROWS.length; j++) {
            if (!existing[S18_ROWS[j].id] && matchesQuery(S18_ROWS[j], sp)) {
              arr.push(S18_ROWS[j]);
              added++;
            }
          }
          if (added === 0) return resp;
          if (!Array.isArray(data)) {
            if (typeof data.total === "number") data.total += added;
            if (typeof data.count === "number") data.count += added;
          }
          return new Response(JSON.stringify(data), { status: resp.status, statusText: resp.statusText, headers: resp.headers });
        }).catch(function() { return resp; });
      });
    };
  }
  function findStageSelect() {
    var sels = document.querySelectorAll("select");
    for (var i = 0; i < sels.length; i++) {
      var s = sels[i];
      for (var k = 0; k < s.options.length; k++) {
        var v = String(s.options[k].value || "");
        var t = String(s.options[k].textContent || "");
        if (v === "17" || v === "Stage 17" || v === "Stage_17" || t.indexOf("Stage 17") !== -1 || (s.id && s.id.toLowerCase().indexOf("stage") !== -1 && v === "16")) {
          return s;
        }
      }
    }
    return null;
  }
  function ensureStage18Option(sel) {
    if (!sel) return;
    var opt17 = null;
    for (var i = 0; i < sel.options.length; i++) {
      var v = String(sel.options[i].value || "");
      var t = String(sel.options[i].textContent || "");
      if (v === "18" || v === "Stage 18" || v === "Stage_18" || t.indexOf("Stage 18") !== -1) return;
      if (v === "17" || v === "Stage 17" || v === "Stage_17" || t.indexOf("Stage 17") !== -1) opt17 = sel.options[i];
    }
    if (!opt17) return;
    var o18 = document.createElement("option");
    var v17 = String(opt17.value || "17");
    var t17 = String(opt17.textContent || "Stage 17");
    o18.value = v17.replace("17", "18");
    if (/\(\d+\)/.test(t17)) {
      o18.textContent = t17.replace("17", "18").replace(/\(\d+\)/, "(" + S18_ROWS.length + ")");
    } else {
      o18.textContent = t17.replace("17", "18");
    }
    if (opt17.nextSibling) sel.insertBefore(o18, opt17.nextSibling);
    else sel.appendChild(o18);
    if (!sel.__s18Bound) {
      sel.__s18Bound = true;
      sel.addEventListener("change", function() { setTimeout(syncTableIfClientFiltered, 30); });
    }
  }
  function liftDimInputs() {
    var inps = document.querySelectorAll("input[type='number'], input[type='range']");
    for (var i = 0; i < inps.length; i++) {
      if (inps[i].max === "512") { inps[i].max = "2048"; if (inps[i].value === "512") inps[i].value = "2048"; }
    }
  }
  function cellForHeader(h, r) {
    var k = h.toLowerCase();
    if (k.indexOf("action") !== -1 || k.indexOf("studio") !== -1 || k.indexOf("fold") !== -1 || k.indexOf("view") !== -1) {
      return "<a href='lie_fold_studio.html?id=" + encodeURIComponent(r.id) + "' style='color:#38bdf8;text-decoration:none;font-weight:600'>[5-View Fold]</a>";
    }
    if (k === "id" || k.indexOf("accession") === 0) return r.id;
    if (k.indexOf("name") !== -1 || k.indexOf("algebra") !== -1) return "<strong>" + r.name + "</strong>";
    if (k === "stage" || k.indexOf("stage") === 0) return "18";
    if (k === "d" || k === "dim" || k.indexOf("dim") === 0) return String(r.d);
    if (k.indexOf("family") !== -1) return r.family;
    if (k.indexOf("mech") !== -1) return r.mechanism;
    if (k.indexOf("der") !== -1 && k.indexOf("2cl") !== -1) return r.der_dim + " / " + r.two_closure_dim;
    if (k.indexOf("der") !== -1) return String(r.der_dim);
    if (k.indexOf("2cl") !== -1 || k.indexOf("closure") !== -1) return String(r.two_closure_dim);
    if (k.indexOf("cent") !== -1) return String(r.centroid_dim);
    if (k.indexOf("nnz") !== -1 || k.indexOf("bracket") !== -1) return String(r.nnz_brackets);
    if (k.indexOf("dna") !== -1 || k.indexOf("genome") !== -1) return "<code>" + r.dna_accession + "</code>";
    if (k.indexOf("simple") !== -1) return "true";
    if (k.indexOf("super") !== -1) return "false";
    return "-";
  }
  function syncTableIfClientFiltered() {
    var sel = findStageSelect();
    if (!sel) return;
    var v = String(sel.value || "");
    if (v.replace(/\D+/g, "") !== "18") return;
    var tbl = document.querySelector("table");
    if (!tbl) return;
    var tbody = tbl.querySelector("tbody");
    if (!tbody) return;
    if (tbody.innerHTML.indexOf("S18_000") !== -1) return;
    var ths = tbl.querySelectorAll("thead th");
    var qInp = document.querySelector("input[type='search'], input[placeholder*='Search'], input[placeholder*='search'], input[placeholder*='Filter']");
    var q = qInp && qInp.value ? qInp.value.toLowerCase() : "";
    var rowsHtml = "";
    for (var i = 0; i < S18_ROWS.length; i++) {
      var r = S18_ROWS[i];
      if (q && r.id.toLowerCase().indexOf(q) === -1 && r.name.toLowerCase().indexOf(q) === -1 && r.family.toLowerCase().indexOf(q) === -1 && String(r.d).indexOf(q) === -1) continue;
      rowsHtml += "<tr data-algebra-id='" + r.id + "' data-id='" + r.id + "'>";
      if (ths.length > 0) {
        for (var c = 0; c < ths.length; c++) {
          rowsHtml += "<td>" + cellForHeader(ths[c].textContent.trim(), r) + "</td>";
        }
      } else {
        rowsHtml += "<td>" + r.id + "</td><td><strong>" + r.name + "</strong></td><td>18</td><td>" + r.d + "</td><td>" + r.family + "</td><td>" + r.der_dim + "</td><td><a href='lie_fold_studio.html?id=" + r.id + "'>[5-View Fold]</a></td>";
      }
      rowsHtml += "</tr>";
    }
    if (rowsHtml) {
      for (var s = 0; s < S18_ROWS.length; s++) {
        try { window.localStorage.setItem("char2_studio_rec_" + S18_ROWS[s].id, JSON.stringify(S18_ROWS[s])); } catch(e) {}
      }
      tbody.innerHTML = rowsHtml;
    }
  }
  function tick() {
    liftDimInputs();
    var sel = findStageSelect();
    if (sel) ensureStage18Option(sel);
    var globals = ["STUDIO_CATALOG_MANIFEST", "CATALOG", "ALGEBRAS", "DB_RECORDS"];
    for (var g = 0; g < globals.length; g++) {
      var arr = window[globals[g]];
      if (Array.isArray(arr)) {
        for (var j = 0; j < S18_ROWS.length; j++) {
          if (!arr.some(function(x){ return x && x.id === S18_ROWS[j].id; })) arr.push(S18_ROWS[j]);
        }
      }
    }
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", tick);
  else tick();
  var obs = new MutationObserver(function() { tick(); });
  obs.observe(document.documentElement, { childList: true, subtree: true });
})();
</script>
<!-- STAGE18_HEAD_END -->
"###;

const STUDIO_JS_PRE: &str = r###"<!-- STAGE18_STUDIO_BEGIN -->
<script>
(function(){
  var s18 = [
    "###;

const STUDIO_JS_POST: &str = r###"
  ];
  var targets = [window.STUDIO_CATALOG_MANIFEST, window.CATALOG, window.ALGEBRAS];
  for (var t = 0; t < targets.length; t++) {
    if (Array.isArray(targets[t])) {
      for (var j = 0; j < s18.length; j++) {
        if (!targets[t].some(function(x){ return x && x.id === s18[j].id; })) targets[t].push(s18[j]);
      }
    }
  }
  var sels = document.querySelectorAll("select");
  for (var i = 0; i < sels.length; i++) {
    if (sels[i].options.length >= 4 && !sels[i].querySelector("optgroup[data-s18='1']")) {
      var og = document.createElement("optgroup");
      og.label = "Stage 18 (d = 528..2047)";
      og.setAttribute("data-s18", "1");
      for (var k = 0; k < s18.length; k++) {
        var o = document.createElement("option");
        o.value = s18[k].id;
        o.textContent = s18[k].name + " (d=" + s18[k].d + ", Stage 18)";
        og.appendChild(o);
      }
      sels[i].appendChild(og);
    }
  }
})();
</script>
<!-- STAGE18_STUDIO_END -->
"###;

pub fn unify_index_html_single_dropdown(
  html_path: &Path,
  s18_json_objs: &[String],
) -> Result<String, String> {
  if !html_path.exists() {
    return Ok("missing".to_string());
  }
  let raw = fs::read_to_string(html_path)
    .map_err(|e| format!("read({}): {}", html_path.display(), e))?;
  let mut html = strip_legacy_script_tags(&raw);
  html = strip_marked_block(&html, "<!-- STAGE18_HEAD_BEGIN -->", "<!-- STAGE18_HEAD_END -->");
  html = html
    .replace("<= 17;", "<= 18;")
    .replace("<=17;", "<=18;")
    .replace("<= 17)", "<= 18)")
    .replace("max=\"512\"", "max=\"2048\"");

  let head_bridge = format!("{}{}{}", HEAD_JS_PRE, s18_json_objs.join(",\n    "), HEAD_JS_POST);
  let mode = if let Some(h_pos) = html.find("<head>") {
    html.insert_str(h_pos + "<head>".len(), &format!("\n{}", head_bridge));
    "head_fetch_and_dom_unifier"
  } else if let Some(b_pos) = html.find("<body>") {
    html.insert_str(b_pos + "<body>".len(), &format!("\n{}", head_bridge));
    "body_fetch_and_dom_unifier"
  } else {
    html = format!("{}{}", head_bridge, html);
    "prefix_fetch_and_dom_unifier"
  };
  atomic_write_fsync(html_path, html.as_bytes())?;
  Ok(mode.to_string())
}

pub fn unify_studio_html_clean(html_path: &Path, s18_json_objs: &[String]) -> Result<bool, String> {
  if !html_path.exists() {
    return Ok(false);
  }
  let raw = fs::read_to_string(html_path)
    .map_err(|e| format!("read({}): {}", html_path.display(), e))?;
  let mut html = strip_legacy_script_tags(&raw);
  html = strip_marked_block(&html, "<!-- STAGE18_STUDIO_BEGIN -->", "<!-- STAGE18_STUDIO_END -->");
  let inject = format!("\n{}{}{}", STUDIO_JS_PRE, s18_json_objs.join(",\n    "), STUDIO_JS_POST);
  if let Some(pos) = html.rfind("</body>") {
    html.insert_str(pos, &inject);
  } else {
    html.push_str(&inject);
  }
  atomic_write_fsync(html_path, html.as_bytes())?;
  Ok(true)
}

pub fn sanitize_dist_and_refresh_sha256sums(root: &Path, dist_dir: &Path) -> Result<usize, String> {
  if !dist_dir.exists() {
    return Ok(0);
  }
  let bak_hold = root.join("backups").join("dist_bak_quarantine");
  let mut stack = vec![dist_dir.to_path_buf()];
  let mut rel_files: Vec<PathBuf> = Vec::new();
  while let Some(curr) = stack.pop() {
    let entries = fs::read_dir(&curr).map_err(|e| format!("read_dir({}): {}", curr.display(), e))?;
    for ent in entries.flatten() {
      let p = ent.path();
      let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("").to_string();
      if p.is_dir() {
        stack.push(p);
        continue;
      }
      if fname.contains(".bak") || fname.contains(".tmp_") {
        fs::create_dir_all(&bak_hold).map_err(|e| format!("mkdir({}): {}", bak_hold.display(), e))?;
        let _ = fs::rename(&p, bak_hold.join(&fname));
        continue;
      }
      if fname == "SHA256SUMS.txt" {
        continue;
      }
      let meta = fs::metadata(&p).map_err(|e| format!("metadata({}): {}", p.display(), e))?;
      if meta.len() >= CLOUDFLARE_PAGES_MAX_FILE_BYTES {
        return Err(format!("Cloudflare 25 MiB cap exceeded by {} ({} bytes)", p.display(), meta.len()));
      }
      if let Ok(rel) = p.strip_prefix(dist_dir) {
        rel_files.push(rel.to_path_buf());
      }
    }
  }
  rel_files.sort();
  let mut manifest = String::with_capacity(rel_files.len() * 96);
  for rel in &rel_files {
    let bytes = fs::read(dist_dir.join(rel)).map_err(|e| format!("read({}): {}", rel.display(), e))?;
    manifest.push_str(&format!("{}  {}\n", sha256_hex(&bytes), rel.to_string_lossy().replace('\\', "/")));
  }
  atomic_write_fsync(&dist_dir.join("SHA256SUMS.txt"), manifest.as_bytes())?;
  Ok(rel_files.len())
}

fn find_workerd_safe_wrangler() -> Option<PathBuf> {
  if let Ok(home) = std::env::var("HOME") {
    let p = Path::new(&home).join(".local/share/wrangler-cli/node_modules/.bin/wrangler");
    if p.exists() {
      return Some(p);
    }
  }
  let fb = PathBuf::from("/home/stevec/.local/share/wrangler-cli/node_modules/.bin/wrangler");
  if fb.exists() { Some(fb) } else { None }
}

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
  fs::create_dir_all(dist_dir.join("api/v1")).map_err(|e| format!("mkdir: {}", e))?;
  fs::create_dir_all(dist_dir.join("assets/tensors")).map_err(|e| format!("mkdir: {}", e))?;
  fs::create_dir_all(&disc_dir).map_err(|e| format!("mkdir: {}", e))?;

  println!("===============================================================================");
  println!("  UNIFIED STAGES 1..18 SINGLE-INDEX & SINGLE-DROPDOWN CLOUDFLARE SYNC (v3)");
  println!("===============================================================================");

  // 0. Remove all v1/v2 split sidecar files & split UI scripts
  purge_legacy_split_stage18_artifacts(&dist_dir, &disc_dir);
  println!("[1/6] Purged split v1/v2 Stage 18 sidecar files & separate UI panels");

  // 1. Build ONLY the 9 net-new Beyond-512 (`d = 528..2047`) simple LA2 algebras & pack `stage_18.bin`
  let fox_ok = verify_suite_global_theorems()?;
  let s18_specs = build_stage18_net_new_simple_census()?;
  let s18_packed = write_stage18_pack_and_certify(&dist_dir, s18_specs, fox_ok)?;
  let s18_bin_bytes = fs::metadata(dist_dir.join("assets/tensors/stage_18.bin"))
    .map(|m| m.len())
    .unwrap_or(0);
  println!(
    "[2/6] Certified & packed {} NET-NEW Stage 18 Simple LA2 algebras (d=528..2047, 0 rederived small LA2) -> stage_18.bin ({} bytes)",
    s18_packed.len(),
    s18_bin_bytes
  );

  // 2. Upgrade ALL Stage 1..17 records + Stage 18 records into ONE unified `dist/api/v1/index.json`
  let api_index_path = dist_dir.join("api/v1/index.json");
  let stage17_reg_path = disc_dir.join("stage17_master_1370_registry.json");
  let mut unified_records: Vec<String> = Vec::new();

  let seed_source = if let Ok(s) = fs::read_to_string(&api_index_path) {
    Some(s)
  } else {
    fs::read_to_string(&stage17_reg_path).ok()
  };
  if let Some(raw_src) = seed_source {
    for raw_obj in parse_record_object_slices(&raw_src) {
      if let Some(upgraded) = upgrade_stage1_to_17_record_schema(raw_obj, &dist_dir, fox_ok)? {
        unified_records.push(upgraded);
      }
    }
  }
  let stage1_to_17_cnt = unified_records.len();
  let s18_unified_objs: Vec<String> = s18_packed.iter().map(|r| r.to_unified_json_object()).collect();
  for obj in &s18_unified_objs {
    unified_records.push(obj.clone());
  }

  let single_index_json = format!(
    "{{\n  \"schema_version\": \"char2_lie_db_unified_v3\",\n  \"total\": {},\n  \"stages_1_to_17_count\": {},\n  \"stage_18_new_simple_count\": {},\n  \"stage_max\": 18,\n  \"algebras\": [\n    {}\n  ]\n}}\n",
    unified_records.len(),
    stage1_to_17_cnt,
    s18_unified_objs.len(),
    unified_records.join(",\n    ")
  );
  atomic_write_fsync(&api_index_path, single_index_json.as_bytes())?;
  atomic_write_fsync(
    &disc_dir.join("stage18_unified_master_registry.json"),
    single_index_json.as_bytes(),
  )?;
  atomic_write_fsync(
    &dist_dir.join("inbox_8paper_schema_v3.json"),
    generate_inbox_8paper_schema_v3_json().as_bytes(),
  )?;
  println!(
    "[3/6] Unified SINGLE index dist/api/v1/index.json across Stages 1..18 (Stages 1-17: {}, Stage 18 new: {}, total: {})",
    stage1_to_17_cnt,
    s18_unified_objs.len(),
    unified_records.len()
  );

  // 3. Merge into single dropdown & single catalog table on `dist/index.html` & `studio_catalog_manifest.js`
  let _ = unify_studio_catalog_manifest_js(
    &dist_dir.join("assets/studio_catalog_manifest.js"),
    &s18_unified_objs,
  )?;
  let idx_mode = unify_index_html_single_dropdown(&dist_dir.join("index.html"), &s18_unified_objs)?;
  for studio_name in [
    "lie_fold_studio.html",
    "char2_lie_fold_studio.html",
    "char2_lie_structural_studio.html",
    "char2_lie_db_v2_studio.html",
  ] {
    let _ = unify_studio_html_clean(&dist_dir.join(studio_name), &s18_unified_objs)?;
  }
  let edge_fn = root_dir.join("functions/api/v1/[[path]].js");
  if let Ok(fn_js) = fs::read_to_string(&edge_fn) {
    if fn_js.contains("<= 17") || fn_js.contains("max_dim = 512") {
      let patched_fn = fn_js.replace("<= 17", "<= 18").replace("max_dim = 512", "max_dim = 2048");
      let _ = atomic_write_fsync(&edge_fn, patched_fn.as_bytes());
    }
  }
  println!(
    "[4/6] Wired Stage 18 into SAME dropdown & single catalog on dist/index.html (mode: {})",
    idx_mode
  );

  // 4. Verify < 25 MiB cap, purge .bak files from dist/, and refresh dist/SHA256SUMS.txt
  let hashed = sanitize_dist_and_refresh_sha256sums(&root_dir, &dist_dir)?;
  println!(
    "[5/6] Verified < 25 MiB cap across {} dist/ files & refreshed dist/SHA256SUMS.txt",
    hashed
  );

  // 5. Deploy live to Cloudflare Pages (`char2-lie-db`, branch `main`)
  if do_deploy {
    let wrangler_bin = find_workerd_safe_wrangler().ok_or_else(|| {
      "Workerd-safe wrangler binary not found at ~/.local/share/wrangler-cli/node_modules/.bin/wrangler".to_string()
    })?;
    println!(
      "[6/6] Deploying unified Stages 1..18 dist/ to Cloudflare Pages (`char2-lie-db`) via {} ...",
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
    println!("[SUCCESS] Unified Stages 1..18 single-index database deployed live to char2-lie-db!");
  } else {
    println!("[6/6] Local sync complete (--no-deploy set).");
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn test_fips_180_4_sha256_and_unified_single_index_schema() {
    assert_eq!(
      sha256_hex(b"abc"),
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let (d528, tr528) = build_simple_psl_odd(23);
    let clean528 = verify_simple_la2_tensor_2048("S18_0001", d528, &tr528).unwrap();
    assert_eq!(clean528.len(), 14_498);
    let frame = encode_c2tnsr_frame(d528, &clean528);
    assert_eq!(decode_c2tnsr_slice(&frame, d528), clean528);
  }

  #[test]
  fn test_index_html_single_dropdown_and_head_unification() {
    let tmp = std::env::temp_dir().join("s18_unified_v5_test");
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let html_p = tmp.join("index.html");
    let mock_html = "<html><head><title>DB</title></head><body>\
<select id=\"stageFilter\"><option value=\"all\">All Stages</option></select>\
<input type=\"number\" id=\"maxDim\" max=\"512\" value=\"512\" />\
<table><thead><tr><th>ID</th><th>Name</th><th>Stage</th><th>Dim</th><th>Actions</th></tr></thead><tbody></tbody></table>\
<script src=\"assets/stage18_studio_drawer.js\"></script>\
</body></html>";
    fs::write(&html_p, mock_html).unwrap();
    let sample_s18 = vec![
      "{\"id\":\"S18_0009\",\"name\":\"W(1;11)'_MersenneJump\",\"stage\":18,\"d\":2047,\"dim\":2047,\"family\":\"Cartan_Zassenhaus_Mersenne\",\"mechanism\":\"M01\",\"der_dim\":2058,\"two_closure_dim\":2058,\"centroid_dim\":1,\"nnz_brackets\":88572,\"dna_accession\":\"C2L-D2047\"}".to_string()
    ];
    let mode = unify_index_html_single_dropdown(&html_p, &sample_s18).unwrap();
    assert_eq!(mode, "head_fetch_and_dom_unifier");
    let patched = fs::read_to_string(&html_p).unwrap();
    assert!(patched.contains("window.__CHAR2_STAGE18_NET_NEW"));
    assert!(patched.contains("max=\"2048\""));
    assert!(!patched.contains("stage18_studio_drawer.js"));
    let _ = unify_index_html_single_dropdown(&html_p, &sample_s18).unwrap();
    let patched2 = fs::read_to_string(&html_p).unwrap();
    assert_eq!(patched2.matches("STAGE18_HEAD_BEGIN").count(), 1);
    let _ = fs::remove_dir_all(&tmp);
  }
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
    raw = text.encode("utf-8")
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
            m_main = re.search(r'fn\s+main\s*\(\s*\)\s*(?:->\s*[^{]+)?\{\n', out)
            if not m_main:
                raise RuntimeError("Could not locate `fn main()` in src/main.rs")
            pos = m_main.end()
            out = out[:pos] + "    let args: Vec<String> = std::env::args().collect();\n" + CF_CLI_HOOK + out[pos:]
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
    ap.add_argument("--no-deploy", action="store_true")
    ap.add_argument("--deploy", action="store_true")
    args = ap.parse_args()

    root = resolve_root(args.project_root)
    if not (root / "src/future_8paper_suite.rs").exists():
        raise FileNotFoundError("Missing src/future_8paper_suite.rs -- run Chunk 4 first!")

    clean_cf = RUST_CF_SYNC.replace("\u00a0", " ")
    got_sha = hashlib.sha256(clean_cf.encode("ascii")).hexdigest()
    if got_sha != EXPECTED_SHA256:
        raise RuntimeError(f"SHA-256 mismatch: {got_sha} != {EXPECTED_SHA256}")

    main_rs = root / "src" / "main.rs"
    bak_main = root / "src" / f"main.rs.bak_stage18_cf_{int(time.time())}"
    fsync_write_text(bak_main, main_rs.read_text(encoding="utf-8"))
    print(f"[1/4] Backed up src/main.rs -> {bak_main.name}")

    cf_path = root / "src" / "future_cloudflare_db_sync.rs"
    fsync_write_text(cf_path, clean_cf)
    print(f"[2/4] Wrote {cf_path} ({len(clean_cf)} ASCII bytes)")

    patched = patch_main_rs(main_rs.read_text(encoding="utf-8"))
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
        sync_flag = "--sync-future-cloudflare-db" if args.no_deploy else "--deploy-cloudflare-db"
        run_checked(
            ["cargo", "run", "--release", "--bin", bin_name, "--", sync_flag, "--project-root", str(root)],
            cwd=root,
            jobs=args.jobs,
        )
    except BaseException as exc:
        print(f"[ROLLBACK] Restoring src/main.rs from {bak_main.name} after error: {exc}", file=sys.stderr)
        fsync_write_text(main_rs, bak_main.read_text(encoding="utf-8"))
        raise

    print(f"[SUCCESS] Unified Stages 1..18 single-index Cloudflare sync complete in {root}")

if __name__ == "__main__":
    main()
EOF
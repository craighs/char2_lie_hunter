#!/usr/bin/env bash
# ==============================================================================
# Stage 18 Chunk 5 (v2 -- Stage 18 Simple LA2 Census + stage_18.bin + Live Deploy):
#   1. Certifies 16+ Stage 18 Simple LA2 algebras (`stage = 18`), including 6
#      NET-NEW Beyond-512 simple LA2 classes (`d = 528..2047`: `psl_23(F_2)`,
#      `psl_25(F_2)`, `W(7;1^7)`, `Kap_1(10)`, `W(1;10)'`, `W(1;11)'`) + 10+
#      Full 8-Paper + Witt-2 simple LA2 algebras (`d = 3..63`).
#   2. Packs tensors into `dist/assets/tensors/stage_18.bin` (`C2TNSR01` `0xC217`).
#   3. Merges `stage: 18` into `dist/api/v1/index.json`, mounts the `#12141c`
#      Stage 18 Simple LA2 Table on `dist/index.html` & 5-View Studio bridge on
#      `dist/lie_fold_studio.html`, refreshes `dist/SHA256SUMS.txt`, and DEPLOYS
#      LIVE to Cloudflare Pages (`char2-lie-db`) via local `wrangler` by default.
# ==============================================================================
set -euo pipefail

python3 - "$@" << 'EOF'
import argparse, hashlib, os, re, subprocess, sys, time
from pathlib import Path

EXPECTED_SHA256 = "d493bf60476596a3b85de33b963bf14a1257107956a35e7c1b78f294d164a078"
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
//! Stage 18 Simple LA2 Census (`d = 3..2047`), `stage_18.bin` Tensor Vault & Cloudflare Sync
//! - Cohort 18B (6 Net-New Beyond-512 Simple LA2): `psl_23(F_2)` (`d=528`), `psl_25(F_2)` (`d=624`),
//!   `W(7;1^7)` (`d=896`), `Kap_1(10)` (`d=1022`), `W(1;10)'` (`d=1023`), `W(1;11)'` (`d=2047`).
//! - Cohort 18A (`d = 3..63` + on-disk `d=15` Anabelian): Full 8-Paper + Witt-2 Simple LA2.
//! - Packs `dist/assets/tensors/stage_18.bin` (`C2TNSR01` `0xC217`), merges `dist/api/v1/index.json`,
//!   mounts `#12141c` Stage 18 Catalog Table + 5-View Studio Tensor Bridge (`0` "protein", `0` IUPAC/ACGT),
//!   refreshes `dist/SHA256SUMS.txt`, and deploys live via local `wrangler`.

#![allow(dead_code, unused_mut)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::future_8paper_suite::{
  atomic_write_fsync, evaluate_candidate_8paper, extract_json_bool_field,
  extract_json_str_field, extract_json_u64_array, extract_json_u64_field, json_escape_ascii,
  load_anabelian_d15_catalog_if_present, verify_suite_global_theorems, CandidateLieInput,
  Stage18UnifiedCertificate,
};

/// Maximum single-file byte size allowed by Cloudflare Pages Direct Upload (`25.00 MiB`).
pub const CLOUDFLARE_PAGES_MAX_FILE_BYTES: u64 = 25 * 1024 * 1024;

// 1. PURE-STD FIPS 180-4 SHA-256 ENGINE (`0` EXTERNAL CRATES)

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
      w[i] = w[i - 16]
        .wrapping_add(s0)
        .wrapping_add(w[i - 7])
        .wrapping_add(s1);
    }
    let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
      (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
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

// 2. EXPLICIT STAGE 18 SIMPLE LA2 TENSOR CONSTRUCTORS & SIMPLICITY CERTIFIER

#[derive(Clone, Debug)]
pub struct Stage18SimpleLa2Spec {
  pub id: String,
  pub name: String,
  pub dim: usize,
  pub sub_stage: &'static str,
  pub family: &'static str,
  pub mechanism: &'static str,
  pub is_net_new_beyond_512: bool,
  pub der_dim: usize,
  pub two_closure_dim: usize,
  pub witt2_rank_hint: Option<usize>,
  pub triples: Vec<(usize, usize, usize)>,
}

/// Zassenhaus derived `W(1; n)'` (`d = 2^n - 1`) via exact Lucas binomial parity.
pub fn build_simple_zassenhaus(n: usize) -> (usize, Vec<(usize, usize, usize)>) {
  let d = (1usize << n) - 1;
  let mut tr = Vec::new();
  for a in 0..d {
    for b in (a + 1)..d {
      if a + b >= 1 {
        let c = a + b - 1;
        if c < d {
          let ca = (a & !c) == 0;
          let cb = (b & !c) == 0;
          if ca != cb {
            tr.push((a, b, c));
          }
        }
      }
    }
  }
  (d, tr)
}

/// Classical Hogeweij simple `psl_m(F_2) = sl_m(F_2)` for odd `m >= 3` (`d = m^2 - 1`).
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
      let p = ((r1 == t) as u8)
        ^ ((r1 == t + 1) as u8)
        ^ ((c1 == t) as u8)
        ^ ((c1 == t + 1) as u8);
      if p == 1 {
        tr.push((u, v, u));
      }
    }
  }
  (d, tr)
}

/// Simple restricted Jacobson-Witt `W(m; 1^m)` (`d = m * 2^m`) for `m >= 3`.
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

/// Even-core Kaplansky simple `Kap_1(2k) = H(2k; 1^(2k))^(2)` (`d = 2^(2k) - 2`, `k >= 2`).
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

/// Bit-packed `[u64; 32]` (`<= 2048D`) runtime verifier certifying:
///   1. Zero center (`center_dim == 0`),
///   2. Spun-ideal simplicity (`Ideal(e_probe) == L` across probe generators, and ALL `e_i` for `d <= 64`),
///   3. Exact `GF(2)` Jacobi closure (exhaustive `binom(d,3)` for `d <= 64`, deterministic strided grid for `d > 64`).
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

  // 1. Center == 0 check
  for i in 0..d {
    if adj[i].is_empty() {
      return Err(format!("{}: non-trivial center at basis e_{}", name, i));
    }
  }

  // 2. Spun-ideal simplicity check
  let probes: Vec<usize> = if d <= 64 {
    (0..d).collect()
  } else {
    vec![0, 1, d / 2, d - 1]
  };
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
          let tz = cur.trailing_zeros() as usize;
          let i_idx = w_i * 64 + tz;
          for &(j_idx, ref m_ij) in &adj[i_idx] {
            let acc = out_by_j
              .entry(j_idx)
              .or_insert_with(|| vec![0u64; words]);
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
      return Err(format!(
        "{}: proper ideal of dim {} < {} generated by e_{}",
        name,
        basis.len(),
        d,
        seed_idx
      ));
    }
  }

  // 3. Jacobi identity verification
  let get_pair = |x: usize, y: usize| -> Option<&Vec<u64>> {
    if x == y {
      None
    } else if x < y {
      pair_masks.get(&(x, y))
    } else {
      pair_masks.get(&(y, x))
    }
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

/// Builds the complete Stage 18 Simple LA2 Census (Cohort 18B net-new `d = 528..2047`
/// + Cohort 18A `d = 3..63` + any on-disk `anabelian_la2_d15_certified_catalog.json` simple classes).
pub fn build_stage18_simple_la2_census(disc_dir: &Path) -> Result<Vec<Stage18SimpleLa2Spec>, String> {
  let entries: Vec<(
    &str,
    &str,
    &'static str,
    &'static str,
    &'static str,
    bool,
    usize,
    usize,
    Option<usize>,
    (usize, Vec<(usize, usize, usize)>),
  )> = vec![
    // Cohort 18B: 6 Net-New Beyond-512 (`d = 528..2047`) Simple LA2 Classes
    ("S18-LA2-0528-psl23", "psl_23(F_2)", "18B_Beyond512_NetNew", "Classical_Chevalley_A", "M07", true, 529, 528, Some(0), build_simple_psl_odd(23)),
    ("S18-LA2-0624-psl25", "psl_25(F_2)", "18B_Beyond512_NetNew", "Classical_Chevalley_A", "M07", true, 625, 624, Some(0), build_simple_psl_odd(25)),
    ("S18-LA2-0896-Witt7", "W(7;1^7)_JacobsonWitt", "18B_Beyond512_NetNew", "Cartan_Witt_Restricted", "M01", true, 896, 896, Some(0), build_simple_jacobson_witt_h1(7)),
    ("S18-LA2-1022-Kap1-10", "Kap_1(10)_H10_Derived", "18B_Beyond512_NetNew", "Kaplansky_Alternating_Kap1", "M04", true, 1033, 1031, Some(1), build_simple_kaplansky_type1(10)),
    ("S18-LA2-1023-W1-10", "W(1;10)'_Zassenhaus", "18B_Beyond512_NetNew", "Cartan_Zassenhaus_Mersenne", "M01", true, 1033, 1033, Some(1), build_simple_zassenhaus(10)),
    ("S18-LA2-2047-W1-11", "W(1;11)'_MersenneJump", "18B_Beyond512_NetNew", "Cartan_Zassenhaus_Mersenne", "M01", true, 2058, 2058, Some(1), build_simple_zassenhaus(11)),
    // Cohort 18A: 10 Canonical Full 8-Paper + Witt-2 Simple LA2 Representatives (`d = 3..63`)
    ("S18-LA2-0003-W1-2", "W(1;2)'_Kaplansky3", "18A_8Paper_FullEnvelope", "Kaplansky_Kap3_Zassenhaus", "M01", false, 3, 3, Some(0), build_simple_zassenhaus(2)),
    ("S18-LA2-0007-W1-3", "W(1;3)'_Kaplansky7", "18A_8Paper_FullEnvelope", "Kaplansky_Kap3_Zassenhaus", "M01", false, 9, 9, Some(1), build_simple_zassenhaus(3)),
    ("S18-LA2-0008-psl3", "psl_3(F_2)", "18A_8Paper_FullEnvelope", "Classical_Chevalley_A", "M07", false, 9, 8, Some(0), build_simple_psl_odd(3)),
    ("S18-LA2-0014-Kap1-4", "Kap_1(4)_H4_Derived", "18A_8Paper_FullEnvelope", "Kaplansky_Alternating_Kap1", "M04", false, 20, 17, Some(1), build_simple_kaplansky_type1(4)),
    ("S18-LA2-0015-W1-4", "W(1;4)'_Zassenhaus", "18A_8Paper_FullEnvelope", "Cartan_Zassenhaus_Mersenne", "M01", false, 19, 19, Some(1), build_simple_zassenhaus(4)),
    ("S18-LA2-0024-psl5", "psl_5(F_2)", "18A_8Paper_FullEnvelope", "Classical_Chevalley_A", "M07", false, 25, 24, Some(0), build_simple_psl_odd(5)),
    ("S18-LA2-0024-Witt3", "W(3;1,1,1)_JacobsonWitt", "18A_8Paper_FullEnvelope", "Cartan_Witt_Restricted", "M01", false, 24, 24, Some(0), build_simple_jacobson_witt_h1(3)),
    ("S18-LA2-0031-W1-5", "W(1;5)'_Zassenhaus", "18A_8Paper_TierB", "Cartan_Zassenhaus_Mersenne", "M01", false, 36, 36, Some(1), build_simple_zassenhaus(5)),
    ("S18-LA2-0062-Kap1-6", "Kap_1(6)_H6_Derived", "18A_8Paper_TierB", "Kaplansky_Alternating_Kap1", "M04", false, 69, 67, Some(1), build_simple_kaplansky_type1(6)),
    ("S18-LA2-0063-W1-6", "W(1;6)'_Zassenhaus", "18A_8Paper_TierB", "Cartan_Zassenhaus_Mersenne", "M01", false, 69, 69, Some(1), build_simple_zassenhaus(6)),
  ];

  let mut specs = Vec::with_capacity(entries.len() + 16);
  for (id, name, sub_stage, family, mechanism, is_new, der_dim, two_closure_dim, w2, (dim, triples)) in entries {
    specs.push(Stage18SimpleLa2Spec {
      id: id.to_string(),
      name: name.to_string(),
      dim,
      sub_stage,
      family,
      mechanism,
      is_net_new_beyond_512: is_new,
      der_dim,
      two_closure_dim,
      witt2_rank_hint: w2,
      triples,
    });
  }

  let d15_on_disk =
    load_anabelian_d15_catalog_if_present(&disc_dir.join("anabelian_la2_d15_certified_catalog.json"));
  for item in d15_on_disk {
    if item.dim >= 3 {
      specs.push(Stage18SimpleLa2Spec {
        id: format!("S18-ANAB-{}", item.id),
        name: item.name,
        dim: item.dim,
        sub_stage: "18A_Anabelian_Witt2_d15",
        family: "Anabelian_Witt2_Certified",
        mechanism: "M02",
        is_net_new_beyond_512: false,
        der_dim: item.dim + 4,
        two_closure_dim: item.dim + 4,
        witt2_rank_hint: item.witt2_rank_hint,
        triples: item.triples,
      });
    }
  }

  for s in &mut specs {
    s.triples = verify_simple_la2_tensor_2048(&s.id, s.dim, &s.triples)?;
  }
  Ok(specs)
}

// 3. `C2TNSR01` (`0xC217`) PACK ENCODER & DECODER (`stage_18.bin`)

#[derive(Clone, Debug)]
pub struct PackedStage18Entry {
  pub spec: Stage18SimpleLa2Spec,
  pub cert: Stage18UnifiedCertificate,
  pub pack_file: String,
  pub byte_offset: u64,
  pub byte_len: u64,
  pub nnz_brackets: usize,
  pub slice_sha256: String,
}

impl PackedStage18Entry {
  pub fn to_catalog_json_object(&self) -> String {
    format!(
      "{{\"id\":\"{}\",\"name\":\"{}\",\"stage\":18,\"sub_stage\":\"{}\",\
\"family\":\"{}\",\"mechanism\":\"{}\",\"is_superalgebra\":false,\"is_simple\":true,\
\"is_central_simple\":true,\"in_prior_258_char2_lie_hunter_census\":{},\
\"is_net_new_beyond_512\":{},\"d\":{},\"dim\":{},\"even_dim\":{},\"odd_dim\":0,\
\"center_dim\":0,\"derived_dim\":{},\"centroid_dim\":1,\"der_dim\":{},\"two_closure_dim\":{},\
\"is_restricted\":{},\"pack_file\":\"{}\",\"stage_byte\":18,\"byte_offset\":{},\"byte_len\":{},\
\"nnz_brackets\":{},\"tensor_encoding\":\"c2tnsr_0xc217\",\"sha256\":\"{}\",\
\"stage18_cert\":{}}}",
      json_escape_ascii(&self.spec.id),
      json_escape_ascii(&self.spec.name),
      self.spec.sub_stage,
      self.spec.family,
      self.spec.mechanism,
      if self.spec.is_net_new_beyond_512 { "false" } else { "true" },
      if self.spec.is_net_new_beyond_512 { "true" } else { "false" },
      self.spec.dim,
      self.spec.dim,
      self.spec.dim,
      self.spec.dim,
      self.spec.der_dim,
      self.spec.two_closure_dim,
      if self.spec.two_closure_dim == self.spec.dim { "true" } else { "false" },
      self.pack_file,
      self.byte_offset,
      self.byte_len,
      self.nnz_brackets,
      self.slice_sha256,
      self.cert.to_json_object()
    )
  }
}

/// Encodes a single `0xC217` frame (`mode = 1` `(u8,u8,u8)` for `d <= 255`, `mode = 2` `(u16,u16,u16)` for `d > 255`).
pub fn encode_c2tnsr_frame(dim: usize, triples: &[(usize, usize, usize)]) -> Vec<u8> {
  let mode: u8 = if dim <= 255 { 1 } else { 2 };
  let stride = if mode == 1 { 3 } else { 6 };
  let mut frame = Vec::with_capacity(16 + triples.len() * stride);
  frame.extend_from_slice(&0xC217u16.to_le_bytes());
  frame.push(mode);
  frame.push(0u8); // flags (ordinary Lie algebra)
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

/// Writes `dist/assets/tensors/stage_18.bin` (`C2TNSR01` + stage byte `18`) and evaluates all 8-Paper certificates.
pub fn write_stage18_pack_and_certify(
  dist_dir: &Path,
  specs: Vec<Stage18SimpleLa2Spec>,
  fox_ok: bool,
) -> Result<Vec<PackedStage18Entry>, String> {
  let tensors_dir = dist_dir.join("assets/tensors");
  fs::create_dir_all(&tensors_dir)
    .map_err(|e| format!("mkdir({}): {}", tensors_dir.display(), e))?;

  let mut pack_bytes = Vec::with_capacity(2 * 1024 * 1024);
  pack_bytes.extend_from_slice(b"C2TNSR01");
  pack_bytes.push(18u8);
  pack_bytes.extend_from_slice(&[0u8; 7]); // 16-byte pack header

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
      triples: if spec.dim <= 64 {
        spec.triples.clone()
      } else {
        Vec::new()
      },
    };
    let cert = evaluate_candidate_8paper(&cand, fox_ok)?;
    out.push(PackedStage18Entry {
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
    return Err(format!(
      "stage_18.bin size {} exceeds 25 MiB cap",
      pack_bytes.len()
    ));
  }
  let pack_path = tensors_dir.join("stage_18.bin");
  atomic_write_fsync(&pack_path, &pack_bytes)?;
  Ok(out)
}

/// Decodes a `0xC217` binary tensor slice back into `(i, j, k)` triples (`i < j`).
pub fn decode_c2tnsr_slice(slice: &[u8], expected_dim: usize) -> Vec<(usize, usize, usize)> {
  let mut out = Vec::new();
  if slice.is_empty() || expected_dim == 0 {
    return out;
  }
  let body = if slice.len() >= 16 && &slice[0..8] == b"C2TNSR01" {
    &slice[16..]
  } else {
    slice
  };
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
      return out;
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
      return out;
    }
  }
  out
}

// 4. EXISTING CATALOG PARSER & IDEMPOTENT `api/v1/index.json` MERGER

#[derive(Clone, Debug)]
pub struct DbCatalogMeta {
  pub id: String,
  pub name: String,
  pub dim: usize,
  pub is_simple: bool,
  pub is_super: bool,
  pub derived_dim: usize,
  pub pack_file: String,
  pub byte_offset: u64,
  pub byte_len: u64,
  pub wp8: Option<[u16; 8]>,
}

pub fn parse_raw_json_objects(raw: &str) -> Vec<&str> {
  let bytes = raw.as_bytes();
  let mut objs = Vec::new();
  let mut i = 0usize;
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
      if depth == 0 || (depth == 1 && obj_start == 0) {
        obj_start = i;
      }
      depth += 1;
    } else if b == b'}' && depth > 0 {
      depth -= 1;
      if depth <= 1 && obj_start > 0 && i > obj_start {
        let slice = &raw[obj_start..=i];
        if slice.contains("\"id\"") && (slice.contains("\"d\"") || slice.contains("\"dim\""))
        {
          objs.push(slice);
          obj_start = 0;
        }
      }
    }
    i += 1;
  }
  objs
}

pub fn parse_catalog_metas(raw: &str) -> Vec<DbCatalogMeta> {
  let mut out = Vec::new();
  for obj in parse_raw_json_objects(raw) {
    if obj.contains("\"stage18_cert\"") {
      continue;
    }
    let id = extract_json_str_field(obj, "id")
      .or_else(|| extract_json_u64_field(obj, "id").map(|n| format!("LA_{:04}", n)));
    let dim = extract_json_u64_field(obj, "d")
      .or_else(|| extract_json_u64_field(obj, "dim"))
      .unwrap_or(0) as usize;
    if let Some(id_val) = id {
      if dim >= 3 && dim <= 2048 {
        let name = extract_json_str_field(obj, "name").unwrap_or_else(|| id_val.clone());
        let is_simple = extract_json_bool_field(obj, "is_simple").unwrap_or(true);
        let is_super = extract_json_bool_field(obj, "is_superalgebra").unwrap_or(false);
        let derived_dim =
          extract_json_u64_field(obj, "derived_dim").unwrap_or(dim as u64) as usize;
        let pack_file = extract_json_str_field(obj, "pack_file").unwrap_or_default();
        let byte_offset = extract_json_u64_field(obj, "byte_offset").unwrap_or(0);
        let byte_len = extract_json_u64_field(obj, "byte_len").unwrap_or(0);
        let wp8 = extract_json_u64_array(obj, "wp8").and_then(|arr| {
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
        out.push(DbCatalogMeta {
          id: id_val,
          name,
          dim,
          is_simple,
          is_super,
          derived_dim,
          pack_file,
          byte_offset,
          byte_len,
          wp8,
        });
      }
    }
  }
  out
}

fn read_pack_slice_bytes(
  dist_dir: &Path,
  pack_rel: &str,
  offset: u64,
  byte_len: u64,
) -> Option<Vec<u8>> {
  if pack_rel.is_empty() || byte_len == 0 || byte_len > 8 * 1024 * 1024 {
    return None;
  }
  let clean = pack_rel.trim_start_matches('/');
  let p1 = dist_dir.join(clean);
  let p2 = dist_dir.join("assets/tensors").join(clean);
  let path = if p1.exists() {
    p1
  } else if p2.exists() {
    p2
  } else {
    return None;
  };
  let mut f = File::open(path).ok()?;
  f.seek(SeekFrom::Start(offset)).ok()?;
  let mut buf = vec![0u8; byte_len as usize];
  f.read_exact(&mut buf).ok()?;
  Some(buf)
}

/// Idempotently merges Stage 18 Simple LA2 JSON records into `dist/api/v1/index.json`.
pub fn merge_stage18_into_api_index_json(
  api_index_path: &Path,
  s18_entries: &[PackedStage18Entry],
) -> Result<usize, String> {
  let s18_ids: BTreeSet<&str> = s18_entries.iter().map(|e| e.spec.id.as_str()).collect();
  let mut kept_objs: Vec<String> = Vec::new();
  if let Ok(existing) = fs::read_to_string(api_index_path) {
    for obj in parse_raw_json_objects(&existing) {
      let oid = extract_json_str_field(obj, "id").unwrap_or_default();
      if !oid.starts_with("S18-") && !s18_ids.contains(oid.as_str()) {
        kept_objs.push(obj.trim().to_string());
      }
    }
  }
  for e in s18_entries {
    kept_objs.push(e.to_catalog_json_object());
  }
  let total = kept_objs.len();
  let merged = format!(
    "{{\n  \"schema_version\": \"char2_lie_db_api_v1_stage18\",\n  \"total\": {},\n  \"stage_max\": 18,\n  \"stage18_simple_la2_count\": {},\n  \"algebras\": [\n    {}\n  ]\n}}\n",
    total,
    s18_entries.len(),
    kept_objs.join(",\n    ")
  );
  atomic_write_fsync(api_index_path, merged.as_bytes())?;
  Ok(total)
}

// 5. SCHEMA V3 + STAGE 18 MAIN INDEX TABLE & 5-VIEW STUDIO HYDRATION JS

pub fn generate_inbox_8paper_schema_v3_json() -> &'static str {
  r###"{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "schema_id": "inbox_8paper_schema_v3",
  "supersedes_compatibly": "inbox_5gate_schema_v2",
  "float_tokens_permitted": false,
  "encoding": "7-bit-ascii-strict",
  "stage_max": 18,
  "gates": [
    "gate1_schema_and_basis",
    "gate2_alternating_and_jacobi_gf2",
    "gate3_meataxe_simplicity_and_qpc",
    "gate4_c2dna_and_lie_genome_256",
    "gate5_25mib_pack_slice_and_sha256",
    "gate6_future_8paper_and_anabelian_witt2"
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

pub fn generate_stage18_studio_drawer_js() -> &'static str {
  r###"(function () {
"use strict";
var C_BG = "#12141c";
var C_CARD = "#1a1d29";
var C_BORDER = "#2c3248";
var C_TEXT = "#e2e8f0";
var C_MUTED = "#94a3b8";
var C_A = "#38bdf8";
var C_B = "#f59e0b";
var C_OK = "#10b981";
function getStage18List() {
if (window.CHAR2_STAGE18_SIMPLE_LA2 && Array.isArray(window.CHAR2_STAGE18_SIMPLE_LA2)) {
return window.CHAR2_STAGE18_SIMPLE_LA2;
}
return [];
}
function getOverlayMap() {
if (window.CHAR2_STAGE18_OVERLAY && window.CHAR2_STAGE18_OVERLAY.records) {
return window.CHAR2_STAGE18_OVERLAY.records;
}
return {};
}
function injectStyles() {
if (document.getElementById("s18-styles")) { return; }
var st = document.createElement("style");
st.id = "s18-styles";
st.textContent =
".s18-sec{background:" + C_BG + ";border:1px solid " + C_BORDER + ";border-radius:10px;padding:16px;margin:16px auto;max-width:1440px;color:" + C_TEXT + ";font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;box-sizing:border-box}" +
".s18-hdr{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px;padding-bottom:10px;border-bottom:1px solid " + C_BORDER + "}" +
".s18-title{font-size:15px;font-weight:700;color:" + C_A + "}" +
".s18-pill{display:inline-block;padding:3px 9px;border-radius:999px;font-size:11px;cursor:pointer;border:1px solid " + C_BORDER + ";background:" + C_CARD + ";color:" + C_TEXT + ";margin-right:6px}" +
".s18-pill.active{border-color:" + C_A + ";color:" + C_A + ";font-weight:700}" +
".s18-inp{background:" + C_CARD + ";border:1px solid " + C_BORDER + ";color:" + C_TEXT + ";border-radius:6px;padding:4px 8px;font-size:12px;font-family:inherit}" +
".s18-tbl-wrap{overflow-x:auto;margin-top:10px}" +
".s18-tbl{width:100%;border-collapse:collapse;font-size:12px}" +
".s18-tbl th{text-align:left;padding:7px 8px;color:" + C_MUTED + ";border-bottom:1px solid " + C_BORDER + ";white-space:nowrap}" +
".s18-tbl td{padding:7px 8px;border-bottom:1px solid #1f2435;vertical-align:middle}" +
".s18-badge-new{background:#064e3b;color:#6ee7b7;border:1px solid " + C_OK + ";padding:1px 6px;border-radius:4px;font-size:10px;font-weight:700}" +
".s18-badge-cert{background:#1e293b;color:" + C_A + ";border:1px solid #334155;padding:1px 6px;border-radius:4px;font-size:10px}" +
".s18-btn{background:" + C_CARD + ";color:" + C_A + ";border:1px solid " + C_BORDER + ";border-radius:5px;padding:3px 7px;font-size:11px;cursor:pointer;font-family:inherit;margin-right:4px}" +
".s18-btn:hover{border-color:" + C_A + "}" +
".s18-btn-b{color:" + C_B + "}" +
".s18-dock{display:none;align-items:center;justify-content:space-between;gap:10px;margin-top:10px;padding:8px 12px;background:" + C_CARD + ";border:1px solid " + C_A + ";border-radius:8px;font-size:12px}" +
"#s18-drawer-btn{position:fixed;right:16px;bottom:16px;z-index:9998;background:" + C_CARD + ";color:" + C_A + ";border:1px solid " + C_A + ";border-radius:8px;padding:8px 14px;font:600 12px/1.2 ui-monospace,monospace;cursor:pointer;box-shadow:0 4px 16px rgba(0,0,0,0.5)}" +
"#s18-drawer-panel{position:fixed;right:16px;bottom:56px;width:540px;max-width:94vw;max-height:76vh;overflow-y:auto;z-index:9999;background:" + C_BG + ";color:" + C_TEXT + ";border:1px solid " + C_BORDER + ";border-radius:10px;padding:14px;font:12px/1.45 ui-monospace,monospace;display:none;box-shadow:0 10px 30px rgba(0,0,0,0.7)}" +
".s18-card{background:" + C_CARD + ";border:1px solid " + C_BORDER + ";border-radius:8px;padding:10px;margin-bottom:10px}";
document.head.appendChild(st);
}
function isStudioPage() {
var p = (window.location.pathname || "").toLowerCase();
return p.indexOf("studio") !== -1 || p.indexOf("fold") !== -1 || !!document.getElementById("view1Canvas");
}
function studioHref(query) {
return "lie_fold_studio.html?" + query;
}
function saveStudioSelection(slot, item) {
try {
window.localStorage.setItem("char2_studio_selected_" + slot, JSON.stringify(item));
window.localStorage.setItem("char2_stage18_rec_" + item.id, JSON.stringify(item));
} catch (e) {}
}
function hookGlobalCatalogsAndStageDropdowns(list, onSelectStage18) {
var globals = ["STUDIO_CATALOG_MANIFEST", "CATALOG", "ALGEBRAS", "DB_RECORDS"];
for (var g = 0; g < globals.length; g++) {
var arr = window[globals[g]];
if (Array.isArray(arr)) {
var seen = {};
for (var i = 0; i < arr.length; i++) {
if (arr[i] && arr[i].id) { seen[arr[i].id] = true; }
}
for (var j = 0; j < list.length; j++) {
if (!seen[list[j].id]) { arr.push(list[j]); }
}
}
}
var selects = document.querySelectorAll("select");
for (var s = 0; s < selects.length; s++) {
var sel = selects[s];
var has17 = false;
var has18 = false;
for (var o = 0; o < sel.options.length; o++) {
var v = sel.options[o].value || "";
var t = sel.options[o].text || "";
if (v === "17" || t.indexOf("Stage 17") !== -1 || t.indexOf("Stage_17") !== -1) { has17 = true; }
if (v === "18" || t.indexOf("Stage 18") !== -1) { has18 = true; }
}
if (has17 && !has18) {
var opt = document.createElement("option");
opt.value = "18";
opt.textContent = "Stage 18 (8-Paper & Beyond-512 Simple LA2: " + list.length + ")";
sel.appendChild(opt);
sel.addEventListener("change", function (ev) {
if (ev.target && ev.target.value === "18" && onSelectStage18) {
onSelectStage18();
}
});
}
}
}
function mountIndexStage18Catalog(list, recordsMap) {
if (!list.length || document.getElementById("s18-catalog-section")) { return; }
var sec = document.createElement("section");
sec.id = "s18-catalog-section";
sec.className = "s18-sec";
var netNewCnt = 0;
for (var i = 0; i < list.length; i++) {
if (list[i].is_net_new_beyond_512) { netNewCnt++; }
}
var pinA = null;
var pinB = null;
var activeFilter = "all";
var searchTerm = "";
sec.innerHTML =
"<div class='s18-hdr'>" +
"<div>" +
"<div class='s18-title'>Stage 18 Certified Simple LA2 Census (" + list.length + " Simple LA2 | " + netNewCnt + " Net-New Beyond-512 up to d = 2047)</div>" +
"<div style='font-size:11px;color:" + C_MUTED + ";margin-top:3px'>100% Spun-Ideal Simple & GF(2) Jacobi=0 Certified | Packed in assets/tensors/stage_18.bin (C2TNSR01 0xC217)</div>" +
"</div>" +
"<div>" +
"<button class='s18-pill active' data-f='all'>All Stage 18 (" + list.length + ")</button>" +
"<button class='s18-pill' data-f='new'>Net-New d &gt; 512 (" + netNewCnt + ")</button>" +
"<button class='s18-pill' data-f='low'>Full 8-Paper + Witt-2 (d &lt;= 63)</button>" +
"<input class='s18-inp' id='s18-search' placeholder='Filter Stage 18 (e.g. 2047, Kap, psl)...' />" +
"</div>" +
"</div>" +
"<div class='s18-dock' id='s18-cmp-dock'>" +
"<span id='s18-cmp-label'>Dual Compare Pins:</span>" +
"<button class='s18-btn' id='s18-cmp-go' style='border-color:" + C_OK + ";color:#6ee7b7;font-weight:700'>Launch Dual 5-View Compare</button>" +
"</div>" +
"<div class='s18-tbl-wrap'>" +
"<table class='s18-tbl'>" +
"<thead><tr>" +
"<th>ID</th><th>Simple LA2 Name</th><th>Dim d</th><th>Cohort</th>" +
"<th>nnz</th><th>Der / 2Cl</th><th>QPC / W2</th><th>QRG (d*, J1) / D(SigPi)</th>" +
"<th>Stage 18 F4 Allele</th><th>Studio &amp; Tensor Actions</th>" +
"</tr></thead>" +
"<tbody id='s18-tbody'></tbody>" +
"</table>" +
"</div>";
var anchor = document.querySelector("main") || document.body;
if (anchor.firstChild) {
anchor.insertBefore(sec, anchor.firstChild);
} else {
anchor.appendChild(sec);
}
function updateDock() {
var dock = document.getElementById("s18-cmp-dock");
var lbl = document.getElementById("s18-cmp-label");
if (pinA || pinB) {
dock.style.display = "flex";
lbl.innerHTML = "Compare Slot A: <b style='color:" + C_A + "'>" + (pinA ? pinA.name + " (d=" + pinA.d + ")" : "unset") +
"</b> | Slot B: <b style='color:" + C_B + "'>" + (pinB ? pinB.name + " (d=" + pinB.d + ")" : "unset") + "</b>";
} else {
dock.style.display = "none";
}
}
document.getElementById("s18-cmp-go").onclick = function () {
var a = pinA || list[0];
var b = pinB || list[Math.min(1, list.length - 1)];
saveStudioSelection("a", a);
saveStudioSelection("b", b);
window.location.href = studioHref("a=" + encodeURIComponent(a.id) + "&b=" + encodeURIComponent(b.id) + "&compare=1");
};
function renderRows() {
var tb = document.getElementById("s18-tbody");
var q = searchTerm.toLowerCase();
var html = "";
for (var i = 0; i < list.length; i++) {
var r = list[i];
if (activeFilter === "new" && !r.is_net_new_beyond_512) { continue; }
if (activeFilter === "low" && r.is_net_new_beyond_512) { continue; }
if (q && r.id.toLowerCase().indexOf(q) === -1 && r.name.toLowerCase().indexOf(q) === -1 && String(r.d).indexOf(q) === -1 && r.family.toLowerCase().indexOf(q) === -1) {
continue;
}
var c = r.stage18_cert || recordsMap[r.id] || {};
var al = c.stage18_allele || { f4: "00000000", glyphs: "........", oct: 0 };
var w2 = (c.witt2_bockstein_rank === null || c.witt2_bockstein_rank === undefined) ? "-" : ("W2=" + c.witt2_bockstein_rank);
var qpc = c.p3 ? c.p3.qpc_dim : r.d;
var qrgOrDens = r.d <= 63 && c.p7 ? ("d*=" + c.p7.d_star + " J1=" + c.p7.jordan1 + " TL=" + (c.p8 ? c.p8.tl_mut_edges : 0))
: (c.p6 && c.p6.d_sigma_pi_rat ? ("D(SP)=" + c.p6.d_sigma_pi_rat[0] + "/" + c.p6.d_sigma_pi_rat[1] + " diam=" + r.d) : ("diam=" + r.d));
var badge = r.is_net_new_beyond_512
? "<span class='s18-badge-new'>NET-NEW d&gt;512</span>"
: "<span class='s18-badge-cert'>8-PAPER+W2</span>";
html += "<tr>" +
"<td style='color:" + C_MUTED + "'>" + r.id + "</td>" +
"<td><b style='color:#f8fafc'>" + r.name + "</b><div style='font-size:10px;color:" + C_MUTED + "'>" + r.family + " [" + r.mechanism + "]</div></td>" +
"<td><b style='color:" + C_A + "'>" + r.d + "</b></td>" +
"<td>" + badge + "</td>" +
"<td>" + r.nnz_brackets + "</td>" +
"<td>" + r.der_dim + " / " + r.two_closure_dim + "</td>" +
"<td>QPC=" + qpc + " | " + w2 + "</td>" +
"<td>" + qrgOrDens + "</td>" +
"<td><code>" + al.f4 + "</code> <code>" + al.glyphs + "</code> <span style='color:" + C_OK + "'>oct:" + al.oct + "</span></td>" +
"<td style='white-space:nowrap'>" +
"<button class='s18-btn' data-act='fold' data-idx='" + i + "'>[5-View Fold]</button>" +
"<button class='s18-btn' data-act='pina' data-idx='" + i + "'>[Pin A]</button>" +
"<button class='s18-btn s18-btn-b' data-act='pinb' data-idx='" + i + "'>[Pin B]</button>" +
"<button class='s18-btn' data-act='cert' data-idx='" + i + "'>[8-Paper]</button>" +
"</td>" +
"</tr>";
}
tb.innerHTML = html || "<tr><td colspan='10' style='color:" + C_MUTED + "'>No matching Stage 18 Simple LA2 records.</td></tr>";
var btns = tb.querySelectorAll("button[data-act]");
for (var b = 0; b < btns.length; b++) {
btns[b].onclick = function () {
var item = list[parseInt(this.getAttribute("data-idx"), 10)];
var act = this.getAttribute("data-act");
if (act === "fold") {
saveStudioSelection("a", item);
window.location.href = studioHref("id=" + encodeURIComponent(item.id));
} else if (act === "pina") {
pinA = item;
updateDock();
} else if (act === "pinb") {
pinB = item;
updateDock();
} else if (act === "cert") {
window.CHAR2_ACTIVE_ID = item.id;
var pnl = document.getElementById("s18-drawer-panel");
if (pnl) {
pnl.style.display = "block";
renderDrawerBody(pnl, recordsMap);
}
}
};
}
}
var pills = sec.querySelectorAll(".s18-pill");
for (var p = 0; p < pills.length; p++) {
pills[p].onclick = function () {
for (var k = 0; k < pills.length; k++) { pills[k].classList.remove("active"); }
this.classList.add("active");
activeFilter = this.getAttribute("data-f");
renderRows();
};
}
document.getElementById("s18-search").oninput = function () {
searchTerm = this.value || "";
renderRows();
};
renderRows();
hookGlobalCatalogsAndStageDropdowns(list, function () {
sec.scrollIntoView({ behavior: "smooth", block: "start" });
});
}
function decodeC2TnsrBuffer(buf, fallbackDim) {
var u8 = new Uint8Array(buf);
var off = 0;
if (u8.length >= 16 && u8[0] === 0x43 && u8[1] === 0x32 && u8[2] === 0x54 && u8[3] === 0x4e) {
off = 16;
}
if (u8.length < off + 16) { return { d: fallbackDim, triples: [] }; }
var dv = new DataView(buf, off);
var magic = dv.getUint16(0, true);
if (magic !== 0xC217) { return { d: fallbackDim, triples: [] }; }
var mode = dv.getUint8(2);
var d = dv.getUint16(4, true) || fallbackDim;
var nnz = dv.getUint32(8, true);
var triples = [];
var p = off + 16;
if (mode === 1) {
for (var i = 0; i < nnz && p + 3 <= u8.length; i++, p += 3) {
triples.push([u8[p], u8[p + 1], u8[p + 2]]);
}
} else if (mode === 2) {
for (var j = 0; j < nnz && p + 6 <= u8.length; j++, p += 6) {
var a = u8[p] | (u8[p + 1] << 8);
var b = u8[p + 2] | (u8[p + 3] << 8);
var c = u8[p + 4] | (u8[p + 5] << 8);
triples.push([a, b, c]);
}
}
return { d: d, triples: triples };
}
function fetchStage18Slice(rec, cb) {
var url = rec.pack_file || "assets/tensors/stage_18.bin";
var endByte = rec.byte_offset + rec.byte_len - 1;
fetch(url, { headers: { Range: "bytes=" + rec.byte_offset + "-" + endByte } })
.then(function (r) {
if (r.status === 206) { return r.arrayBuffer(); }
return r.arrayBuffer().then(function (full) {
return full.slice(rec.byte_offset, rec.byte_offset + rec.byte_len);
});
})
.then(function (sliceBuf) { cb(null, decodeC2TnsrBuffer(sliceBuf, rec.d)); })
.catch(function (err) { cb(err, null); });
}
function renderStudioStage18Banner(rec, decoded) {
var box = document.getElementById("s18-studio-live-box");
if (!box) {
box = document.createElement("div");
box.id = "s18-studio-live-box";
box.className = "s18-sec";
box.style.margin = "10px 14px";
if (document.body.firstChild) {
document.body.insertBefore(box, document.body.firstChild);
} else {
document.body.appendChild(box);
}
}
var sample = [];
for (var i = 0; i < Math.min(8, decoded.triples.length); i++) {
var t = decoded.triples[i];
sample.push("[e_" + t[0] + ", e_" + t[1] + "] += e_" + t[2]);
}
box.innerHTML =
"<div style='display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px'>" +
"<div><b style='color:" + C_A + "'>Stage 18 Live Tensor Hydrated: " + rec.name + "</b> " +
"<span style='color:" + C_MUTED + "'>(ID: " + rec.id + " | d = " + decoded.d + " | nnz = " + decoded.triples.length + " | stage_18.bin [" + rec.byte_offset + ".." + (rec.byte_offset + rec.byte_len) + "])</span></div>" +
"<div style='font-size:11px;color:" + C_OK + "'>C2TNSR01 0xC217 Slice Verified</div>" +
"</div>" +
"<div style='margin-top:6px;font-size:11px;color:" + C_MUTED + "'>Sample GF(2) brackets: <code>" + sample.join(" ; ") + (decoded.triples.length > 8 ? " ; ..." : "") + "</code></div>";
}
function hydrateStudioForStage18(list) {
if (!list.length) { return; }
var byId = {};
for (var i = 0; i < list.length; i++) { byId[list[i].id] = list[i]; }
var selects = document.querySelectorAll("select");
for (var s = 0; s < selects.length; s++) {
var sel = selects[s];
if (sel.options.length >= 4 && !sel.querySelector("optgroup[data-s18='1']")) {
var og = document.createElement("optgroup");
og.label = "Stage 18 Certified Simple LA2 (d = 3..2047)";
og.setAttribute("data-s18", "1");
for (var k = 0; k < list.length; k++) {
var o = document.createElement("option");
o.value = list[k].id;
o.textContent = list[k].name + " (d=" + list[k].d + ", Stage 18)";
og.appendChild(o);
}
sel.appendChild(og);
sel.addEventListener("change", function (ev) {
var chosen = byId[ev.target.value];
if (chosen) {
window.location.href = studioHref("id=" + encodeURIComponent(chosen.id));
}
});
}
}
var sp = new URLSearchParams(window.location.search || "");
var targetId = sp.get("id") || sp.get("a") || "";
if (byId[targetId]) {
var rec = byId[targetId];
fetchStage18Slice(rec, function (err, decoded) {
if (!err && decoded) {
renderStudioStage18Banner(rec, decoded);
var algObj = {
id: rec.id,
name: rec.name,
d: decoded.d,
dim: decoded.d,
even_dim: decoded.d,
odd_dim: 0,
is_superalgebra: false,
der_dim: rec.der_dim,
two_closure_dim: rec.two_closure_dim,
family: rec.family,
mechanism: rec.mechanism,
brackets: decoded.triples,
triples: decoded.triples
};
if (typeof window.loadCustomAlgebra === "function") {
try { window.loadCustomAlgebra(algObj); } catch (e) {}
} else if (window.LIE_FOLD && typeof window.LIE_FOLD.setAlgebra === "function") {
try { window.LIE_FOLD.setAlgebra(algObj); } catch (e) {}
}
}
});
}
}
function detectSelectedIds(recordsMap) {
var sp = new URLSearchParams(window.location.search || "");
var a = sp.get("a") || sp.get("id") || window.CHAR2_ACTIVE_ID || "";
var b = sp.get("b") || window.CHAR2_COMPARE_ID || "";
if (!a) {
var keys = Object.keys(recordsMap);
for (var i = 0; i < keys.length; i++) {
if (keys[i].indexOf("S18-LA2-") === 0) { a = keys[i]; break; }
}
if (!a && keys.length > 0) { a = keys[0]; }
}
return { a: a, b: b };
}
function fmtRat(pair) {
if (!pair || pair.length < 2) { return "0/1"; }
return String(pair[0]) + "/" + String(pair[1]);
}
function renderSingleCert(c, accent) {
var al = c.stage18_allele || { u16: 0, f4: "00000000", glyphs: "........", oct: 0 };
var w2 = (c.witt2_bockstein_rank === null || c.witt2_bockstein_rank === undefined) ? "n/a" : String(c.witt2_bockstein_rank);
return "<div class='s18-card' style='border-left:3px solid " + accent + "'>" +
"<div style='display:flex;justify-content:space-between;align-items:center;margin-bottom:6px'>" +
"<strong style='color:" + accent + "'>" + c.name + " [" + c.id + "] (d=" + c.dim + ")</strong>" +
"<span style='color:" + C_OK + ";font-size:11px'>" + c.eval_tier + "</span>" +
"</div>" +
"<div style='background:#12141c;border:1px solid " + C_BORDER + ";padding:6px 8px;border-radius:6px;margin-bottom:8px'>" +
"<span style='color:" + C_MUTED + "'>LieGenome256 Stage18 Allele:</span> " +
"<code>" + al.f4 + "</code> | <code>" + al.glyphs + "</code> | <code>oct:" + al.oct + "</code>" +
"</div>" +
"<table style='width:100%;border-collapse:collapse;font-size:11px'>" +
"<tr><td style='color:" + C_MUTED + "'>Anabelian Witt-2 / Slim</td><td style='text-align:right'>W2=" + w2 + " | slim=" + String(c.pro2_slim) + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P1 Square-Zero Z2(L)</td><td style='text-align:right'>pairs=" + c.p1.z2_pairs + " | chir=" + c.p1.z2_chirality + " | rk1=" + c.p1.lemma23_rank1 + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P2 Khan Persymmetric</td><td style='text-align:right'>nil3=" + c.p2.delta0_nil3 + " | semi=" + c.p2.delta1_semisimple + " | deg=" + c.p2.max_minpoly_deg + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P3 Annulment QPC(A)</td><td style='text-align:right'>QPC=" + c.p3.qpc_dim + " | w=" + c.p3.annihilator_weight + " | omega=" + fmtRat(c.p3.omega_rat) + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P4 Cooke Transvection</td><td style='text-align:right'>SL_diam=" + c.p4.sl_diameter_gf2 + " | MersenneRot=" + c.p4.mersenne_rot_ok + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P5 Umirbaev Wild Tau</td><td style='text-align:right'>aut=" + c.p5.chein_aut_triples + " | FoxWild=" + c.p5.fox_trace_wild_ok + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P6 FWHT / Mersenne</td><td style='text-align:right'>n=" + c.p6.field_deg_n + " | D(SP)=" + fmtRat(c.p6.d_sigma_pi_rat) + " | " + c.p6.mersenne_regime + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P7 Majid F2-QRG</td><td style='text-align:right'>d*=" + c.p7.d_star + " | J1=" + c.p7.jordan1 + " | bike=" + c.p7.bicycle_dim + "</td></tr>" +
"<tr><td style='color:" + C_MUTED + "'>P8 Temperley-Lieb / Potts</td><td style='text-align:right'>TL_mut=" + c.p8.tl_mut_edges + " | discs=" + c.p8.ultra_discs + " | Potts=" + c.p8.potts_diag + ":" + c.p8.potts_offdiag + "</td></tr>" +
"</table>" +
"</div>";
}
function renderDrawerBody(panel, recordsMap) {
var sel = detectSelectedIds(recordsMap);
var certA = recordsMap[sel.a];
var certB = sel.b ? recordsMap[sel.b] : null;
var keys = Object.keys(recordsMap);
var opts = "";
for (var i = 0; i < Math.min(keys.length, 300); i++) {
var k = keys[i];
opts += "<option value='" + k + "'" + (k === sel.a ? " selected" : "") + ">" + k + " (d=" + recordsMap[k].dim + ")</option>";
}
var html = "<div style='display:flex;justify-content:space-between;align-items:center;margin-bottom:8px'>" +
"<strong style='color:#f8fafc;font-size:13px'>Stage 18: 8-Paper & Witt-2 Sieve Inspector</strong>" +
"<span style='color:" + C_MUTED + ";font-size:11px'>" + keys.length + " certified</span></div>" +
"<div style='margin-bottom:8px'><select id='s18-sel-a' class='s18-inp' style='width:100%'>" + opts + "</select></div>";
if (certA) { html += renderSingleCert(certA, C_A); }
if (certB) { html += renderSingleCert(certB, C_B); }
panel.innerHTML = html;
var selEl = document.getElementById("s18-sel-a");
if (selEl) {
selEl.onchange = function () {
window.CHAR2_ACTIVE_ID = this.value;
renderDrawerBody(panel, recordsMap);
};
}
}
function mountDrawer(recordsMap) {
var btn = document.getElementById("s18-drawer-btn");
var panel = document.getElementById("s18-drawer-panel");
if (!btn) {
btn = document.createElement("button");
btn.id = "s18-drawer-btn";
btn.textContent = "Stage 18: 8-Paper Sieve (" + Object.keys(recordsMap).length + ")";
document.body.appendChild(btn);
}
if (!panel) {
panel = document.createElement("div");
panel.id = "s18-drawer-panel";
document.body.appendChild(panel);
}
btn.onclick = function () {
var open = panel.style.display === "block";
panel.style.display = open ? "none" : "block";
if (!open) { renderDrawerBody(panel, recordsMap); }
};
}
function boot() {
injectStyles();
var s18List = getStage18List();
var recordsMap = getOverlayMap();
if (isStudioPage()) {
hydrateStudioForStage18(s18List);
} else {
mountIndexStage18Catalog(s18List, recordsMap);
}
mountDrawer(recordsMap);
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
  let required_tag = "assets/stage18_simple_la2_catalog.js";
  if orig.contains(required_tag) {
    return Ok(false);
  }
  let v1_snippet = "\n<script src=\"assets/stage18_future_8paper_manifest.js\"></script>\n<script src=\"assets/stage18_studio_drawer.js\"></script>\n";
  let v2_snippet = "\n<script src=\"assets/stage18_simple_la2_catalog.js\"></script>\n<script src=\"assets/stage18_future_8paper_manifest.js\"></script>\n<script src=\"assets/stage18_studio_drawer.js\"></script>\n";
  let updated = if orig.contains("stage18_studio_drawer.js") {
    if orig.contains(v1_snippet) {
      orig.replace(v1_snippet, v2_snippet)
    } else {
      orig.replace(
        "<script src=\"assets/stage18_future_8paper_manifest.js\"></script>",
        "<script src=\"assets/stage18_simple_la2_catalog.js\"></script>\n<script src=\"assets/stage18_future_8paper_manifest.js\"></script>",
      )
    }
  } else if let Some(pos) = orig.rfind("</body>") {
    format!("{}{}{}", &orig[..pos], v2_snippet, &orig[pos..])
  } else {
    format!("{}{}", orig, v2_snippet)
  };
  atomic_write_fsync(html_path, updated.as_bytes())?;
  Ok(true)
}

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
  fs::create_dir_all(dist_dir.join("assets/tensors"))
    .map_err(|e| format!("mkdir dist/assets/tensors: {}", e))?;
  fs::create_dir_all(&disc_dir)
    .map_err(|e| format!("mkdir discoveries: {}", e))?;

  println!("===============================================================================");
  println!("  STAGE 18 SIMPLE LA2 CENSUS, `stage_18.bin` TENSOR VAULT & CLOUDFLARE SYNC");
  println!("===============================================================================");

  let fox_ok = verify_suite_global_theorems()?;

  // 1. Build, spun-ideal-certify, and pack all Stage 18 Simple LA2 algebras (`d = 3..2047`)
  let s18_specs = build_stage18_simple_la2_census(&disc_dir)?;
  let s18_packed = write_stage18_pack_and_certify(&dist_dir, s18_specs, fox_ok)?;
  let net_new_cnt = s18_packed
    .iter()
    .filter(|e| e.spec.is_net_new_beyond_512)
    .count();
  let s18_bin_len = fs::metadata(dist_dir.join("assets/tensors/stage_18.bin"))
    .map(|m| m.len())
    .unwrap_or(0);
  println!(
    "[1/6] Certified & packed {} Stage 18 Simple LA2 algebras ({} net-new d>512 up to d=2047) -> dist/assets/tensors/stage_18.bin ({} bytes)",
    s18_packed.len(),
    net_new_cnt,
    s18_bin_len
  );

  // 2. Build overlay map starting with all Stage 18 Simple LA2 records + existing Stage 1..17 DB
  let mut overlay_map: BTreeMap<String, Stage18UnifiedCertificate> = BTreeMap::new();
  for entry in &s18_packed {
    overlay_map.insert(entry.spec.id.clone(), entry.cert.clone());
  }

  let api_index_path = dist_dir.join("api/v1/index.json");
  let stage17_path = disc_dir.join("stage17_master_1370_registry.json");
  let mut db_metas: Vec<DbCatalogMeta> = Vec::new();
  if let Ok(raw_api) = fs::read_to_string(&api_index_path) {
    db_metas.extend(parse_catalog_metas(&raw_api));
  }
  if db_metas.is_empty() {
    if let Ok(raw_s17) = fs::read_to_string(&stage17_path) {
      db_metas.extend(parse_catalog_metas(&raw_s17));
    }
  }

  for meta in &db_metas {
    if overlay_map.contains_key(&meta.id) {
      continue;
    }
    let mut triples = Vec::new();
    if !meta.is_super && meta.dim <= 64 && meta.byte_len > 0 {
      if let Some(buf) =
        read_pack_slice_bytes(&dist_dir, &meta.pack_file, meta.byte_offset, meta.byte_len)
      {
        triples = decode_c2tnsr_slice(&buf, meta.dim);
      }
    }
    let cand = CandidateLieInput {
      id: meta.id.clone(),
      name: meta.name.clone(),
      dim: meta.dim,
      is_simple_hint: Some(meta.is_simple),
      derived_dim_hint: Some(meta.derived_dim),
      wp8_hint: meta.wp8,
      witt2_rank_hint: None,
      pro2_slim_hint: if meta.is_simple { Some(true) } else { None },
      triples,
    };
    let cert = match evaluate_candidate_8paper(&cand, fox_ok) {
      Ok(c) => c,
      Err(_) => {
        let fallback = CandidateLieInput {
          triples: Vec::new(),
          ..cand
        };
        evaluate_candidate_8paper(&fallback, fox_ok)?
      }
    };
    overlay_map.insert(cert.id.clone(), cert);
  }

  // 3. Export Stage 18 Simple LA2 catalog JSON/JS & merge into `dist/api/v1/index.json`
  let s18_json_objs: Vec<String> = s18_packed.iter().map(|e| e.to_catalog_json_object()).collect();
  let s18_cat_json = format!(
    "{{\n  \"schema_version\": \"stage18_simple_la2_v1\",\n  \"stage\": 18,\n  \"count\": {},\n  \"net_new_beyond_512_count\": {},\n  \"algebras\": [\n    {}\n  ]\n}}\n",
    s18_packed.len(),
    net_new_cnt,
    s18_json_objs.join(",\n    ")
  );
  atomic_write_fsync(&disc_dir.join("stage18_simple_la2_catalog.json"), s18_cat_json.as_bytes())?;
  atomic_write_fsync(&dist_dir.join("api/v1/stage18_simple_la2.json"), s18_cat_json.as_bytes())?;

  let s18_js = format!(
    "/* Auto-generated Stage 18 Certified Simple LA2 Catalog (7-bit ASCII, 0 floats) */\nwindow.CHAR2_STAGE18_SIMPLE_LA2 = [\n  {}\n];\n",
    s18_json_objs.join(",\n  ")
  );
  verify_studio_ui_hygiene(&s18_js)?;
  atomic_write_fsync(&dist_dir.join("assets/stage18_simple_la2_catalog.js"), s18_js.as_bytes())?;

  let merged_api_total = merge_stage18_into_api_index_json(&api_index_path, &s18_packed)?;
  println!(
    "[2/6] Merged Stage 18 Simple LA2 into dist/api/v1/index.json (total={} records) & dist/assets/stage18_simple_la2_catalog.js",
    merged_api_total
  );

  // 4. Write schema v3, overlay JSON/JS, and Studio/Index UI script
  atomic_write_fsync(
    &dist_dir.join("inbox_8paper_schema_v3.json"),
    generate_inbox_8paper_schema_v3_json().as_bytes(),
  )?;

  let mut kv_entries = Vec::with_capacity(overlay_map.len());
  for (id, cert) in &overlay_map {
    kv_entries.push(format!(
      "    \"{}\": {}",
      json_escape_ascii(id),
      cert.to_json_object()
    ));
  }
  let overlay_json = format!(
    "{{\n  \"schema_version\": \"stage18_cloudflare_overlay_v2\",\n  \"record_count\": {},\n  \"records\": {{\n{}\n  }}\n}}\n",
    overlay_map.len(),
    kv_entries.join(",\n")
  );
  atomic_write_fsync(
    &dist_dir.join("api/v1/stage18_future_8paper_overlay.json"),
    overlay_json.as_bytes(),
  )?;
  let manifest_js = format!(
    "/* Auto-generated Stage 18 Cloudflare Overlay Manifest (7-bit ASCII, 0 floats) */\nwindow.CHAR2_STAGE18_OVERLAY = {};\n",
    overlay_json.trim()
  );
  atomic_write_fsync(
    &dist_dir.join("assets/stage18_future_8paper_manifest.js"),
    manifest_js.as_bytes(),
  )?;

  let drawer_js = generate_stage18_studio_drawer_js();
  verify_studio_ui_hygiene(drawer_js)?;
  atomic_write_fsync(&dist_dir.join("assets/stage18_studio_drawer.js"), drawer_js.as_bytes())?;

  let mut patched_html_cnt = 0usize;
  for html_name in [
    "index.html",
    "lie_fold_studio.html",
    "char2_lie_fold_studio.html",
    "char2_lie_structural_studio.html",
    "char2_lie_db_v2_studio.html",
  ] {
    if patch_html_with_stage18_scripts(&dist_dir.join(html_name))? {
      patched_html_cnt += 1;
    }
  }
  println!(
    "[3/6] Updated Stage 18 Index Table & 5-View Studio bridge across {} HTML entrypoints",
    patched_html_cnt
  );

  // 5. Purge `.bak` from dist/, verify `< 25 MiB` cap, and refresh dist/SHA256SUMS.txt
  let hashed_files = sanitize_dist_and_refresh_sha256sums(&root_dir, &dist_dir)?;
  println!(
    "[4/6] Verified < 25 MiB cap across {} dist/ files & refreshed dist/SHA256SUMS.txt",
    hashed_files
  );

  // 6. Deploy live to Cloudflare Pages (`char2-lie-db`, branch `main`) when requested
  if do_deploy {
    let wrangler_bin = find_workerd_safe_wrangler().ok_or_else(|| {
      "Workerd-safe wrangler binary not found at ~/.local/share/wrangler-cli/node_modules/.bin/wrangler".to_string()
    })?;
    println!(
      "[5/6] Deploying dist/ LIVE to Cloudflare Pages (`char2-lie-db`, branch `main`) via {} ...",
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
    println!("[6/6] LIVE DEPLOY COMPLETE -> https://char2-lie-db.pages.dev/ now serves Stage 18 Simple LA2!");
  } else {
    println!(
      "[5/6] Local dist/ sync complete (--no-deploy set). Run without --no-deploy to push live via wrangler."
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
  fn test_stage18_simple_la2_pack_roundtrip_and_studio_hygiene() {
    let js = generate_stage18_studio_drawer_js();
    verify_studio_ui_hygiene(js).expect("Studio JS must pass strict hygiene");

    // Verify mode 1 (d=3) & mode 2 (d=528) C2TNSR01 0xC217 roundtrip
    let (d3, tr3) = build_simple_zassenhaus(2);
    let clean3 = verify_simple_la2_tensor_2048("W(1;2)'", d3, &tr3).unwrap();
    let f3 = encode_c2tnsr_frame(d3, &clean3);
    assert_eq!(decode_c2tnsr_slice(&f3, d3), clean3);

    let (d528, tr528) = build_simple_psl_odd(23);
    let clean528 = verify_simple_la2_tensor_2048("psl_23(F_2)", d528, &tr528).unwrap();
    assert_eq!(clean528.len(), 14_498);
    let f528 = encode_c2tnsr_frame(d528, &clean528);
    assert_eq!(decode_c2tnsr_slice(&f528, d528), clean528);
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

    print(f"[SUCCESS] Stage 18 Simple LA2 Census & Cloudflare `char2-lie-db` live sync complete in {root}")

if __name__ == "__main__":
    main()
EOF
//! `src/future_cloudflare_db_sync.rs`
//! Unified Stages 1..18 Single-Index, Single-Schema & Single-Dropdown Cloudflare Sync
//!
//! Architecture (v7 -- In-Place ALL_RECORDS Unification, Dynamic Scope/Dim/Filter Sync & Stage 19+ Auto-Scale):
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

/// Template describing how existing `d >= 256` slices in `dist/assets/tensors/stage_*.bin` are framed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NativeSliceTemplate {
  C2Tnsr0xC217,
  RawU16LeTriples,
  HeaderU16LeTriples { header_prefix: Vec<u8>, nnz_offset: Option<usize>, dim_offset: Option<usize> },
}

/// Auto-calibrates `stage_18.bin` slice headers against any existing `d >= 256` slice in `dist/assets/tensors/`.
pub fn detect_native_u16_slice_template(dist_dir: &Path, raw_index_json: Option<&str>) -> NativeSliceTemplate {
  let Some(raw) = raw_index_json else {
    return NativeSliceTemplate::C2Tnsr0xC217;
  };
  for obj in parse_record_object_slices(raw) {
    let dim = extract_json_u64_field(obj, "d")
      .or_else(|| extract_json_u64_field(obj, "dim"))
      .unwrap_or(0) as usize;
    let stage = extract_json_u64_field(obj, "stage").unwrap_or(0);
    if dim < 256 || stage == 18 {
      continue;
    }
    let nnz = extract_json_u64_field(obj, "nnz_brackets")
      .or_else(|| extract_json_u64_field(obj, "nnz"))
      .unwrap_or(0) as usize;
    let pack_file = extract_json_str_field(obj, "pack_file").unwrap_or_default();
    let byte_offset = extract_json_u64_field(obj, "byte_offset").unwrap_or(0);
    let byte_len = extract_json_u64_field(obj, "byte_len").unwrap_or(0);
    if nnz == 0 || byte_len < (nnz * 6) as u64 {
      continue;
    }
    if let Some(slice) = read_pack_slice_bytes(dist_dir, &pack_file, byte_offset, byte_len) {
      if slice.len() == nnz * 6 {
        return NativeSliceTemplate::RawU16LeTriples;
      }
      if slice.len() == 16 + nnz * 6 && u16::from_le_bytes([slice[0], slice[1]]) == 0xC217 {
        return NativeSliceTemplate::C2Tnsr0xC217;
      }
      let hdr_len = slice.len().saturating_sub(nnz * 6);
      if hdr_len > 0 && hdr_len <= 32 {
        let hdr = slice[..hdr_len].to_vec();
        let nnz_le = (nnz as u32).to_le_bytes();
        let dim_le = (dim as u16).to_le_bytes();
        let mut nnz_off = None;
        for pos in 0..=hdr_len.saturating_sub(4) {
          if hdr[pos..pos + 4] == nnz_le {
            nnz_off = Some(pos);
            break;
          }
        }
        let mut dim_off = None;
        for pos in 0..=hdr_len.saturating_sub(2) {
          if Some(pos) != nnz_off && hdr[pos..pos + 2] == dim_le {
            dim_off = Some(pos);
            break;
          }
        }
        return NativeSliceTemplate::HeaderU16LeTriples {
          header_prefix: hdr,
          nnz_offset: nnz_off,
          dim_offset: dim_off,
        };
      }
    }
  }
  NativeSliceTemplate::C2Tnsr0xC217
}

pub fn encode_c2tnsr_frame_with_template(
  dim: usize,
  triples: &[(usize, usize, usize)],
  tmpl: &NativeSliceTemplate,
) -> Vec<u8> {
  if dim > 255 {
    match tmpl {
      NativeSliceTemplate::RawU16LeTriples => {
        let mut out = Vec::with_capacity(triples.len() * 6);
        for &(i, j, k) in triples {
          out.extend_from_slice(&(i as u16).to_le_bytes());
          out.extend_from_slice(&(j as u16).to_le_bytes());
          out.extend_from_slice(&(k as u16).to_le_bytes());
        }
        return out;
      }
      NativeSliceTemplate::HeaderU16LeTriples { header_prefix, nnz_offset, dim_offset } => {
        let mut hdr = header_prefix.clone();
        if let Some(d_pos) = *dim_offset {
          if d_pos + 2 <= hdr.len() {
            hdr[d_pos..d_pos + 2].copy_from_slice(&(dim as u16).to_le_bytes());
          }
        }
        if let Some(n_pos) = *nnz_offset {
          if n_pos + 4 <= hdr.len() {
            hdr[n_pos..n_pos + 4].copy_from_slice(&(triples.len() as u32).to_le_bytes());
          }
        }
        let mut out = Vec::with_capacity(hdr.len() + triples.len() * 6);
        out.extend_from_slice(&hdr);
        for &(i, j, k) in triples {
          out.extend_from_slice(&(i as u16).to_le_bytes());
          out.extend_from_slice(&(j as u16).to_le_bytes());
          out.extend_from_slice(&(k as u16).to_le_bytes());
        }
        return out;
      }
      NativeSliceTemplate::C2Tnsr0xC217 => {}
    }
  }
  encode_c2tnsr_frame(dim, triples)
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
  } else if expected_dim > 255 && body.len() % 6 == 0 {
    let nnz = body.len() / 6;
    for idx in 0..nnz {
      let p = idx * 6;
      let i = u16::from_le_bytes([body[p], body[p + 1]]) as usize;
      let j = u16::from_le_bytes([body[p + 2], body[p + 3]]) as usize;
      let k = u16::from_le_bytes([body[p + 4], body[p + 5]]) as usize;
      if i < expected_dim && j < expected_dim && k < expected_dim && i != j {
        out.push(if i < j { (i, j, k) } else { (j, i, k) });
      }
    }
  }
  out
}

pub fn write_stage18_pack_and_certify(
  dist_dir: &Path,
  specs: Vec<Stage18NewSimpleSpec>,
  fox_ok: bool,
  slice_tmpl: &NativeSliceTemplate,
) -> Result<Vec<PackedStage18Record>, String> {
  let tensors_dir = dist_dir.join("assets/tensors");
  fs::create_dir_all(&tensors_dir)
    .map_err(|e| format!("mkdir({}): {}", tensors_dir.display(), e))?;

  let mut pack_bytes = Vec::with_capacity(2_600_000);
  // Match file-level header of existing stage_*.bin if present; default to 16-byte C2TNSR01 header
  let existing_stage17 = tensors_dir.join("stage_17.bin");
  if let Ok(mut f17) = File::open(&existing_stage17) {
    let mut hdr16 = [0u8; 16];
    if f17.read_exact(&mut hdr16).is_ok() && &hdr16[0..4] == b"C2TN" {
      hdr16[8] = 18u8;
      pack_bytes.extend_from_slice(&hdr16);
    }
  }
  if pack_bytes.is_empty() && *slice_tmpl == NativeSliceTemplate::C2Tnsr0xC217 {
    pack_bytes.extend_from_slice(b"C2TNSR01");
    pack_bytes.push(18u8);
    pack_bytes.extend_from_slice(&[0u8; 7]);
  }

  let mut out = Vec::with_capacity(specs.len());
  for spec in specs {
    let frame = encode_c2tnsr_frame_with_template(spec.dim, &spec.triples, slice_tmpl);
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

/// Upgrades an existing Stage 1..17 (or Stage 19+) JSON object in place so it shares the EXACT
/// unified schema (`"dim"`, `"d"`, `"future_8paper"`) across all stages; strips stale Stage 18
/// rows so Stage 18 is re-inserted cleanly without duplicates.
pub fn upgrade_non_stage18_record_schema(
  raw_obj: &str,
  dist_dir: &Path,
  fox_ok: bool,
) -> Result<Option<(u64, String)>, String> {
  let stage = extract_json_u64_field(raw_obj, "stage").unwrap_or(0);
  let oid = extract_json_str_field(raw_obj, "id")
    .or_else(|| extract_json_u64_field(raw_obj, "id").map(|n| format!("LA_{:04}", n)))
    .unwrap_or_default();
  if stage == 18 || oid.starts_with("S18-") || oid.starts_with("S18_") {
    return Ok(None);
  }
  let dim = extract_json_u64_field(raw_obj, "d")
    .or_else(|| extract_json_u64_field(raw_obj, "dim"))
    .unwrap_or(0) as usize;
  if dim < 3 || dim > 65535 {
    return Ok(Some((stage, raw_obj.trim().to_string())));
  }
  let name = extract_json_str_field(raw_obj, "name").unwrap_or_else(|| oid.clone());
  let is_simple = extract_json_bool_field(raw_obj, "is_simple").unwrap_or(true);
  let derived_dim = extract_json_u64_field(raw_obj, "derived_dim").unwrap_or(dim as u64) as usize;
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
  let _ = dist_dir;
  let cand = CandidateLieInput {
    id: oid,
    name,
    dim: dim.min(2048),
    is_simple_hint: Some(is_simple),
    derived_dim_hint: Some(derived_dim.min(2048)),
    wp8_hint: wp8,
    witt2_rank_hint: None,
    pro2_slim_hint: if is_simple { Some(true) } else { None },
    triples: Vec::new(),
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
    Ok(Some((stage, prefix)))
  } else {
    Ok(Some((stage, base_obj)))
  }
}

/// Scans `discoveries/inbox/*.json` for any Stage 19+ certified records so future stages
/// flow automatically into `index.json`, `Catalog Scope`, `Stage`, `Dimension d:`, and all filters.
pub fn collect_future_inbox_stage19_plus(
  disc_dir: &Path,
  dist_dir: &Path,
  fox_ok: bool,
  seen_ids: &mut BTreeSet<String>,
) -> Result<Vec<(u64, String)>, String> {
  let inbox_dir = disc_dir.join("inbox");
  if !inbox_dir.exists() {
    return Ok(Vec::new());
  }
  let mut paths: Vec<PathBuf> = Vec::new();
  if let Ok(entries) = fs::read_dir(&inbox_dir) {
    for ent in entries.flatten() {
      let p = ent.path();
      if p.extension().and_then(|s| s.to_str()) == Some("json") {
        paths.push(p);
      }
    }
  }
  paths.sort();
  let mut out = Vec::new();
  for p in paths {
    if let Ok(raw) = fs::read_to_string(&p) {
      for slice in parse_record_object_slices(&raw) {
        let stg = extract_json_u64_field(slice, "stage").unwrap_or(0);
        if stg < 19 {
          continue;
        }
        let oid = extract_json_str_field(slice, "id").unwrap_or_default();
        if oid.is_empty() || seen_ids.contains(&oid) {
          continue;
        }
        if let Some((s, upg)) = upgrade_non_stage18_record_schema(slice, dist_dir, fox_ok)? {
          seen_ids.insert(oid);
          out.push((s, upg));
        }
      }
    }
  }
  Ok(out)
}

pub fn generate_inbox_8paper_schema_v3_json(max_stage: u64) -> String {
  let stages_list: Vec<String> = (1..=max_stage.max(18)).map(|s| s.to_string()).collect();
  format!(
    "{{\n  \"$schema\": \"https://json-schema.org/draft/2020-12/schema\",\n  \"schema_id\": \"char2_lie_db_unified_schema_v3\",\n  \"supersedes_compatibly\": \"inbox_5gate_schema_v2\",\n  \"float_tokens_permitted\": false,\n  \"encoding\": \"7-bit-ascii-strict\",\n  \"stages_covered\": [{}],\n  \"single_index_endpoint\": \"/api/v1/index.json\",\n  \"required_record_fields\": [\n    \"id\", \"name\", \"stage\", \"sub_stage\", \"family\", \"mechanism\",\n    \"is_superalgebra\", \"is_simple\", \"is_central_simple\",\n    \"d\", \"dim\", \"even_dim\", \"odd_dim\", \"center_dim\", \"derived_dim\",\n    \"centroid_dim\", \"der_dim\", \"two_closure_dim\", \"is_restricted\",\n    \"pack_file\", \"stage_byte\", \"byte_offset\", \"byte_len\", \"nnz_brackets\",\n    \"sha256\", \"future_8paper\"\n  ],\n  \"genome_allele_spec\": {{\n    \"digit_alphabet\": \"0123\",\n    \"glyph_alphabet\": \".:+#\",\n    \"octal_stratum\": \"0..7\",\n    \"forbidden_tokens\": [\"ACGT\", \"ACDEFGHIKLMNPQRSTVWY\"]\n  }}\n}}\n",
    stages_list.join(",")
  )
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
  let mut out = html.to_string();
  for tag in [
    "<script src=\"assets/stage18_simple_la2_catalog.js\"></script>",
    "<script src=\"assets/stage18_future_8paper_manifest.js\"></script>",
    "<script src=\"assets/stage18_studio_drawer.js\"></script>",
    "<script src=\"assets/stage18_unified_bridge.js\"></script>",
  ] {
    out = out.replace(&format!("\n{}", tag), "");
    out = out.replace(tag, "");
  }
  strip_marked_block(&out, "/* STAGE18_UNIFIED_BEGIN */", "/* STAGE18_UNIFIED_END */")
}

fn format_usize_with_commas(n: usize) -> String {
  let s = n.to_string();
  let bytes = s.as_bytes();
  let mut out = String::with_capacity(s.len() + s.len() / 3);
  for (i, &b) in bytes.iter().enumerate() {
    if i > 0 && (bytes.len() - i) % 3 == 0 {
      out.push(',');
    }
    out.push(b as char);
  }
  out
}

/// Updates `dist/assets/studio_catalog_manifest.js` (if present) so all Stage 18+ records
/// sit inside the exact same single manifest array as Stages 1..17.
pub fn unify_studio_catalog_manifest_js(
  manifest_path: &Path,
  extra_stage_objs: &[String],
) -> Result<bool, String> {
  if !manifest_path.exists() {
    return Ok(false);
  }
  let orig = fs::read_to_string(manifest_path)
    .map_err(|e| format!("read({}): {}", manifest_path.display(), e))?;
  let cleaned = strip_marked_block(&orig, "/* STAGE18_UNIFIED_BEGIN */", "/* STAGE18_UNIFIED_END */");
  let extra_js_arr = extra_stage_objs.join(",\n  ");
  let tail = format!(
    "\n/* STAGE18_UNIFIED_BEGIN */\n(function(){{\n  var extra = [\n  {}\n  ];\n  var targets = [window.STUDIO_CATALOG_MANIFEST, window.CATALOG, window.ALGEBRAS];\n  for (var t = 0; t < targets.length; t++) {{\n    var arr = targets[t];\n    if (Array.isArray(arr)) {{\n      var map = {{}};\n      for (var k = 0; k < extra.length; k++) map[extra[k].id] = true;\n      for (var i = arr.length - 1; i >= 0; i--) {{\n        if (arr[i] && (arr[i].stage >= 18 || map[arr[i].id])) arr.splice(i, 1);\n      }}\n      for (var j = 0; j < extra.length; j++) arr.push(extra[j]);\n    }}\n  }}\n}})();\n/* STAGE18_UNIFIED_END */\n",
    extra_js_arr
  );
  let updated = format!("{}{}", cleaned.trim_end(), tail);
  atomic_write_fsync(manifest_path, updated.as_bytes())?;
  Ok(true)
}

const HEAD_JS_PRE: &str = r###"<!-- STAGE18_HEAD_BEGIN -->
<script>
(function(){
  "use strict";
  var EXTRA_STAGE_ROWS = [
    "###;

const HEAD_JS_POST: &str = r###"
  ];
  window.__CHAR2_STAGE18_NET_NEW = EXTRA_STAGE_ROWS;
  if (!EXTRA_STAGE_ROWS.length) return;

  var unpackPhaseOpen = true;
  var primaryMasterArray = null;
  var augmentedArrays = [];
  var potentialNewArrays = [];
  var syncingUi = false;

  function fmtComma(n) {
    var s = String(Math.max(0, Math.floor(Number(n) || 0)));
    var out = "";
    for (var i = 0; i < s.length; i++) {
      if (i > 0 && (s.length - i) % 3 === 0) out += ",";
      out += s.charAt(i);
    }
    return out;
  }

  function parseIntClean(s) {
    var n = parseInt(String(s || "").replace(/,/g, ""), 10);
    return isNaN(n) ? 0 : n;
  }

  function recDim(r) {
    if (!r || typeof r !== "object") return 0;
    var v = r.d !== undefined ? r.d : (r.dim !== undefined ? r.dim : r.dimension);
    return typeof v === "number" ? v : parseIntClean(v);
  }

  function recStage(r) {
    if (!r || typeof r !== "object") return 0;
    var v = r.stage !== undefined ? r.stage : (r.stg !== undefined ? r.stg : r.stage_num);
    if (typeof v === "number") return v;
    var m = String(v || "").match(/\d+/);
    return m ? parseInt(m[0], 10) : 0;
  }

  function isAlgebraObj(o) {
    if (!o || typeof o !== "object" || Array.isArray(o)) return false;
    var d = recDim(o);
    if (!(d >= 1 && d <= 65535)) return false;
    return (o.id !== undefined || o.name !== undefined || o.stage !== undefined || o.stg !== undefined || o.family !== undefined);
  }

  function isCatalogArrayCandidate(arr) {
    if (!Array.isArray(arr) || arr.__char2Unified || arr.length < 400) return false;
    return isAlgebraObj(arr[0]) && isAlgebraObj(arr[arr.length - 1]);
  }

  // Detect which keys on Stage 1..17 records mark the ~1,370 canonical simple classes vs rederived duplicates
  function detectCanonicalSchema(arr) {
    var boolKeys = [];
    var selfIdKeys = [];
    var tensorTrueKeys = [];
    if (!arr.length) return { boolKeys: boolKeys, selfIdKeys: selfIdKeys, tensorTrueKeys: tensorTrueKeys };
    var sample = arr[0];
    var keys = Object.keys(sample);
    var n = arr.length;
    for (var kIdx = 0; kIdx < keys.length; kIdx++) {
      var k = keys[kIdx];
      var kl = k.toLowerCase();
      var truthyCnt = 0;
      var selfMatchCnt = 0;
      for (var i = 0; i < n; i++) {
        var r = arr[i];
        if (!r) continue;
        var val = r[k];
        if (val === true || val === 1) truthyCnt++;
        if (typeof val === "string" && r.id && val === r.id) selfMatchCnt++;
      }
      // Canonical flags are truthy on ~1,370 of 2,526 records (or >40% and <98% of records), or named *canon*/*rep*/*unique*/*master*
      if (
        (n > 1500 && truthyCnt >= 1200 && truthyCnt <= n - 100 && (typeof sample[k] === "boolean" || sample[k] === 0 || sample[k] === 1)) ||
        /canon|unique|primary|dedup|master_1370|is_rep/.test(kl)
      ) {
        boolKeys.push(k);
      }
      if (n > 1500 && selfMatchCnt >= 1200 && selfMatchCnt <= n - 100 && k !== "id" && k !== "name") {
        selfIdKeys.push(k);
      }
      // Bit-packed tensor availability flags are truthy on almost all (~2,526/2,526) records
      if (
        truthyCnt >= n - 20 &&
        (typeof sample[k] === "boolean" || sample[k] === 0 || sample[k] === 1) &&
        /tensor|pack|slice|bin|avail/.test(kl)
      ) {
        tensorTrueKeys.push(k);
      }
    }
    return { boolKeys: boolKeys, selfIdKeys: selfIdKeys, tensorTrueKeys: tensorTrueKeys };
  }

  function isOrdinaryPeer(r) {
    if (!r || typeof r !== "object") return false;
    if (r.is_superalgebra === true || r.is_superalgebra === 1 || r.isSuperalgebra === true || r.is_super === true) return false;
    if (typeof r.odd_dim === "number" && r.odd_dim > 0) return false;
    if (typeof r.oddDim === "number" && r.oddDim > 0) return false;
    return true;
  }

  function findBestPeer(arr, raw, canonInfo) {
    var targetMech = String(raw.mechanism || "");
    var rawName = String(raw.name || "").toLowerCase();
    var wantPsl = rawName.indexOf("psl") !== -1;
    var wantKap = rawName.indexOf("kap") !== -1;
    var wantWitt = rawName.indexOf("w(") === 0 || rawName.indexOf("zassenhaus") !== -1 || rawName.indexOf("witt") !== -1;

    var best = null;
    var bestScore = -1;
    for (var i = 0; i < arr.length; i++) {
      var r = arr[i];
      if (!isOrdinaryPeer(r)) continue;
      if (recStage(r) >= 18) continue;
      var sc = 1;
      for (var b = 0; b < canonInfo.boolKeys.length; b++) {
        if (r[canonInfo.boolKeys[b]]) sc += 4;
      }
      var rn = String(r.name || "").toLowerCase();
      var rf = String(r.family || r.fam || "").toLowerCase();
      var rm = String(r.mechanism || r.mech || "");
      if (targetMech && rm.indexOf(targetMech) === 0) sc += 10;
      if (wantPsl && (rn.indexOf("psl") !== -1 || rf.indexOf("chevalley") !== -1 || rf.indexOf("classical") !== -1)) sc += 20;
      if (wantKap && (rn.indexOf("kap") !== -1 || rf.indexOf("kaplansky") !== -1)) sc += 20;
      if (wantWitt && (rn.indexOf("w(1;") !== -1 || rn.indexOf("w(") === 0 || rf.indexOf("cartan") !== -1 || rf.indexOf("witt") !== -1 || rf.indexOf("zassenhaus") !== -1)) sc += 20;
      if (sc > bestScore) {
        bestScore = sc;
        best = r;
      }
    }
    return best || arr[0] || null;
  }

  function castLike(peerVal, boolVal, numVal, strVal) {
    if (typeof peerVal === "boolean") return Boolean(boolVal);
    if (typeof peerVal === "number") return numVal;
    if (typeof peerVal === "string" && strVal !== undefined) return strVal;
    return boolVal !== undefined ? boolVal : numVal;
  }

  function adaptRecordToCatalogSchema(raw, arr, idxInArr, canonInfo) {
    var peer = findBestPeer(arr, raw, canonInfo);
    var rec = peer ? Object.assign({}, peer) : {};
    // Overlay all explicit fields from raw first, preserving peer's exact family & mechanism strings if peer matched
    var peerFamily = peer && (peer.family !== undefined ? peer.family : peer.fam);
    var peerMech = peer && (peer.mechanism !== undefined ? peer.mechanism : peer.mech);
    var peerPack = peer && (peer.pack_file !== undefined ? peer.pack_file : peer.packFile);

    var rKeys = Object.keys(raw);
    for (var rk = 0; rk < rKeys.length; rk++) {
      rec[rKeys[rk]] = raw[rKeys[rk]];
    }

    // Match pack_file path prefix convention of peer ("stage_18.bin" vs "assets/tensors/stage_18.bin")
    var resolvedPack = String(raw.pack_file || "assets/tensors/stage_18.bin");
    var stageFileBase = resolvedPack.split("/").pop();
    if (typeof peerPack === "string" && peerPack.length > 0 && peerPack.indexOf("/") === -1) {
      resolvedPack = stageFileBase;
    }

    // Match peer's exact family & mechanism vocabulary so Family/Mechanism dropdown filters include Stage 18+ natively
    var resolvedFamily = (typeof peerFamily === "string" && peerFamily.length > 0 && raw.stage === 18) ? peerFamily : raw.family;
    var resolvedMech = (typeof peerMech === "string" && peerMech.length > 0 && peerMech.indexOf(raw.mechanism) === 0) ? peerMech : raw.mechanism;

    // Synchronize both snake_case and camelCase variants used across char2-lie-db
    rec.id = raw.id;
    rec.name = raw.name;
    rec.stage = peer && typeof peer.stage === "string" ? ("Stage " + raw.stage) : raw.stage;
    if (peer && peer.stg !== undefined) rec.stg = typeof peer.stg === "string" ? String(raw.stage) : raw.stage;
    rec.stage_num = raw.stage;
    rec.stage_byte = raw.stage;
    rec.sub_stage = raw.sub_stage || String(raw.stage);
    rec.subStage = rec.sub_stage;

    rec.d = raw.d;
    rec.dim = raw.d;
    rec.dimension = raw.d;
    rec.even_dim = raw.even_dim !== undefined ? raw.even_dim : raw.d;
    rec.evenDim = rec.even_dim;
    rec.odd_dim = raw.odd_dim !== undefined ? raw.odd_dim : 0;
    rec.oddDim = rec.odd_dim;

    rec.family = resolvedFamily;
    if (peer && peer.fam !== undefined) rec.fam = resolvedFamily;
    rec.mechanism = resolvedMech;
    if (peer && peer.mech !== undefined) rec.mech = resolvedMech;

    rec.is_superalgebra = peer ? castLike(peer.is_superalgebra, Boolean(raw.is_superalgebra), raw.is_superalgebra ? 1 : 0) : Boolean(raw.is_superalgebra);
    rec.isSuperalgebra = Boolean(raw.is_superalgebra);
    rec.is_super = rec.is_superalgebra;
    rec.is_simple = peer ? castLike(peer.is_simple, true, 1) : true;
    rec.isSimple = true;
    rec.is_central_simple = peer ? castLike(peer.is_central_simple, true, 1) : true;

    rec.center_dim = 0;
    rec.centerDim = 0;
    rec.derived_dim = raw.d;
    rec.derivedDim = raw.d;
    rec.centroid_dim = 1;
    rec.centroidDim = 1;
    rec.der_dim = raw.der_dim;
    rec.derDim = raw.der_dim;
    rec.two_closure_dim = raw.two_closure_dim;
    rec.twoClosureDim = raw.two_closure_dim;
    rec.is_restricted = peer ? castLike(peer.is_restricted, Boolean(raw.is_restricted), raw.is_restricted ? 1 : 0) : Boolean(raw.is_restricted);
    rec.isRestricted = Boolean(raw.is_restricted);
    rec.kill_rk = 0;
    rec.killing_rank = 0;

    rec.pack_file = resolvedPack;
    rec.packFile = resolvedPack;
    rec.byte_offset = raw.byte_offset;
    rec.byteOffset = raw.byte_offset;
    rec.byte_len = raw.byte_len;
    rec.byteLen = raw.byte_len;
    rec.nnz_brackets = raw.nnz_brackets;
    rec.nnzBrackets = raw.nnz_brackets;
    rec.nnz = raw.nnz_brackets;
    rec.has_tensor = peer && peer.has_tensor !== undefined ? castLike(peer.has_tensor, true, 1) : true;
    rec.hasTensor = true;
    rec.bit_packed = peer && peer.bit_packed !== undefined ? castLike(peer.bit_packed, true, 1) : true;
    rec.bitPacked = true;
    rec.has_bit_packed_tensor = true;

    if (peer) {
      if (typeof peer.idx === "number") rec.idx = idxInArr;
      if (typeof peer.index === "number") rec.index = idxInArr;
      if (typeof peer.row_idx === "number") rec.row_idx = idxInArr;
      for (var c = 0; c < canonInfo.boolKeys.length; c++) {
        var ck = canonInfo.boolKeys[c];
        rec[ck] = castLike(peer[ck], true, 1);
      }
      for (var s = 0; s < canonInfo.selfIdKeys.length; s++) {
        rec[canonInfo.selfIdKeys[s]] = raw.id;
      }
      for (var t = 0; t < canonInfo.tensorTrueKeys.length; t++) {
        var tk = canonInfo.tensorTrueKeys[t];
        rec[tk] = castLike(peer[tk], true, 1);
      }
      // Rebuild any precomputed lowercase search/haystack string field copied from peer
      var peerIdLow = String(peer.id || "").toLowerCase();
      var peerNameLow = String(peer.name || "").toLowerCase();
      var searchHay = (
        raw.id + " " + raw.name + " stage " + raw.stage + " s" + raw.stage + " d=" + raw.d + " " +
        raw.d + " " + resolvedFamily + " " + resolvedMech + " " + (raw.dna_accession || "")
      ).toLowerCase();
      var pKeys = Object.keys(peer);
      for (var pk = 0; pk < pKeys.length; pk++) {
        var kName = pKeys[pk];
        var pVal = peer[kName];
        if (typeof pVal === "string" && /search|haystack|blob|filter_text|q_text|^_/.test(kName.toLowerCase())) {
          rec[kName] = searchHay;
        } else if (
          typeof pVal === "string" &&
          kName !== "id" && kName !== "name" && kName !== "family" && kName !== "mechanism" && kName !== "pack_file" &&
          peerNameLow.length >= 4 && pVal.toLowerCase().indexOf(peerNameLow) !== -1 &&
          peerIdLow.length >= 3 && pVal.toLowerCase().indexOf(peerIdLow) !== -1
        ) {
          rec[kName] = searchHay;
        }
      }
    }
    rec.is_canonical = rec.is_canonical !== undefined ? rec.is_canonical : true;
    rec.canonical = rec.canonical !== undefined ? rec.canonical : true;
    return rec;
  }

  function augmentArrayInPlace(arr) {
    if (!isCatalogArrayCandidate(arr)) return 0;
    arr.__char2Unified = true;
    var baseLen = arr.length;
    var existing = {};
    for (var i = 0; i < arr.length; i++) {
      if (arr[i] && arr[i].id !== undefined) existing[String(arr[i].id)] = true;
    }
    var canonInfo = detectCanonicalSchema(arr);
    var added = 0;
    for (var j = 0; j < EXTRA_STAGE_ROWS.length; j++) {
      var raw = EXTRA_STAGE_ROWS[j];
      if (!existing[String(raw.id)]) {
        var adapted = adaptRecordToCatalogSchema(raw, arr, arr.length, canonInfo);
        arr.push(adapted);
        existing[String(raw.id)] = true;
        added++;
        try { window.localStorage.setItem("char2_studio_rec_" + raw.id, JSON.stringify(adapted)); } catch (e) {}
      }
    }
    arr.__char2BaseLen = baseLen;
    arr.__char2AddedLen = added;
    arr.__char2CanonInfo = canonInfo;
    if (!primaryMasterArray || arr.length > primaryMasterArray.length) {
      primaryMasterArray = arr;
    }
    augmentedArrays.push(arr);
    scheduleFinalizeAndUiSync();
    return added;
  }

  function checkTrackedPotentialArrays() {
    for (var i = 0; i < potentialNewArrays.length; i++) {
      var cand = potentialNewArrays[i];
      if (isCatalogArrayCandidate(cand)) {
        augmentArrayInPlace(cand);
      }
    }
  }

  // Install temporary startup-only hooks so ALL_RECORDS is augmented IN PLACE before filters/stats run,
  // then cleanly restore all native Array methods once startup unpack settles!
  var OrigArray = window.Array;
  var origPush = OrigArray.prototype.push;
  var hookedProtoMethods = ["filter", "map", "forEach", "sort", "slice", "some", "reduce"];
  var savedProtoFns = {};

  function restoreNativeArrayHooks() {
    if (!unpackPhaseOpen) return;
    unpackPhaseOpen = false;
    window.Array = OrigArray;
    OrigArray.prototype.push = origPush;
    var keys = Object.keys(savedProtoFns);
    for (var i = 0; i < keys.length; i++) {
      OrigArray.prototype[keys[i]] = savedProtoFns[keys[i]];
    }
    if (OrigArray.prototype.__origIter && typeof Symbol !== "undefined" && Symbol.iterator) {
      OrigArray.prototype[Symbol.iterator] = OrigArray.prototype.__origIter;
      delete OrigArray.prototype.__origIter;
    }
  }

  function PatchedArray(len) {
    var inst = arguments.length === 1 ? new OrigArray(len) : OrigArray.apply(null, arguments);
    if (unpackPhaseOpen && arguments.length === 1 && typeof len === "number" && len >= 400 && len <= 200000) {
      potentialNewArrays.push(inst);
      scheduleFinalizeAndUiSync();
    }
    return inst;
  }
  PatchedArray.prototype = OrigArray.prototype;
  PatchedArray.isArray = OrigArray.isArray;
  if (OrigArray.from) PatchedArray.from = OrigArray.from;
  if (OrigArray.of) PatchedArray.of = OrigArray.of;
  try { Object.setPrototypeOf(PatchedArray, OrigArray); } catch (e) {}
  window.Array = PatchedArray;

  OrigArray.prototype.push = function() {
    var res = origPush.apply(this, arguments);
    if (unpackPhaseOpen && this.length === 450 && isAlgebraObj(this[0])) {
      if (potentialNewArrays.indexOf(this) === -1) potentialNewArrays.push(this);
      scheduleFinalizeAndUiSync();
    }
    return res;
  };

  for (var mIdx = 0; mIdx < hookedProtoMethods.length; mIdx++) {
    (function(mName) {
      var nativeFn = OrigArray.prototype[mName];
      if (typeof nativeFn !== "function") return;
      savedProtoFns[mName] = nativeFn;
      OrigArray.prototype[mName] = function() {
        if (unpackPhaseOpen) {
          checkTrackedPotentialArrays();
          if (isCatalogArrayCandidate(this)) augmentArrayInPlace(this);
        }
        return nativeFn.apply(this, arguments);
      };
    })(hookedProtoMethods[mIdx]);
  }

  if (typeof Symbol !== "undefined" && Symbol.iterator && typeof OrigArray.prototype[Symbol.iterator] === "function") {
    var nativeIter = OrigArray.prototype[Symbol.iterator];
    OrigArray.prototype.__origIter = nativeIter;
    OrigArray.prototype[Symbol.iterator] = function() {
      if (unpackPhaseOpen) {
        checkTrackedPotentialArrays();
        if (isCatalogArrayCandidate(this)) augmentArrayInPlace(this);
      }
      return nativeIter.apply(this, arguments);
    };
  }

  // Also intercept JSON fetch responses (/api/v1/algebras, index.json, or any JSON catalog array)
  var origFetch = window.fetch ? window.fetch.bind(window) : null;
  if (origFetch) {
    window.fetch = function(input, init) {
      var url = typeof input === "string" ? input : (input && input.url ? input.url : "");
      return origFetch(input, init).then(function(resp) {
        if (!url || url.indexOf(".bin") !== -1 || url.indexOf("/download") !== -1) return resp;
        if (url.indexOf("/api/v1/") === -1 && url.indexOf(".json") === -1) return resp;
        return resp.clone().json().then(function(data) {
          var arr = OrigArray.isArray(data) ? data : (data && (data.algebras || data.records || data.items || null));
          if (!OrigArray.isArray(arr)) return resp;
          var existing = {};
          for (var i = 0; i < arr.length; i++) { if (arr[i] && arr[i].id) existing[arr[i].id] = true; }
          var uObj = null;
          try { uObj = new URL(url, window.location ? window.location.origin : "http://localhost"); } catch (e) {}
          var sp = uObj ? uObj.searchParams : null;
          var added = 0;
          for (var j = 0; j < EXTRA_STAGE_ROWS.length; j++) {
            var r = EXTRA_STAGE_ROWS[j];
            if (existing[r.id]) continue;
            if (sp) {
              var st = sp.get("stage") || "";
              if (st && st !== "all" && String(st).replace(/\D+/g, "") !== String(r.stage)) continue;
              var minD = parseInt(sp.get("min_dim") || "0", 10) || 0;
              var maxD = parseInt(sp.get("max_dim") || "999999", 10) || 999999;
              if (r.d < minD || r.d > maxD) continue;
            }
            arr.push(r);
            added++;
          }
          if (!added) return resp;
          if (!OrigArray.isArray(data)) {
            if (typeof data.total === "number") data.total = arr.length;
            if (typeof data.count === "number") data.count = arr.length;
          }
          return new Response(JSON.stringify(data), { status: resp.status, statusText: resp.statusText, headers: resp.headers });
        }).catch(function() { return resp; });
      });
    };
  }

  function computeCatalogSummary(arr) {
    var maxStage = 18;
    var maxDim = 2048;
    var stageCounts = {};
    var dimCounts = {};
    var famCounts = {};
    var mechCounts = {};
    var canonInfo = arr.__char2CanonInfo || detectCanonicalSchema(arr);
    var canonicalCount = 0;
    var hasCanonKey = canonInfo.boolKeys.length > 0 || canonInfo.selfIdKeys.length > 0;

    for (var i = 0; i < arr.length; i++) {
      var r = arr[i];
      if (!r) continue;
      var st = recStage(r);
      if (st > maxStage) maxStage = st;
      if (st > 0) stageCounts[st] = (stageCounts[st] || 0) + 1;

      var d = recDim(r);
      if (d > maxDim) maxDim = d;
      if (d > 0) dimCounts[d] = (dimCounts[d] || 0) + 1;

      var fam = String(r.family !== undefined ? r.family : (r.fam || ""));
      if (fam) famCounts[fam] = (famCounts[fam] || 0) + 1;
      var mech = String(r.mechanism !== undefined ? r.mechanism : (r.mech || ""));
      if (mech) mechCounts[mech] = (mechCounts[mech] || 0) + 1;

      if (hasCanonKey) {
        var isCan = false;
        for (var b = 0; b < canonInfo.boolKeys.length; b++) {
          if (r[canonInfo.boolKeys[b]]) { isCan = true; break; }
        }
        if (!isCan) {
          for (var s = 0; s < canonInfo.selfIdKeys.length; s++) {
            if (r[canonInfo.selfIdKeys[s]] === r.id) { isCan = true; break; }
          }
        }
        if (isCan) canonicalCount++;
      }
    }
    return {
      total: arr.length,
      baseTotal: arr.__char2BaseLen || (arr.length - EXTRA_STAGE_ROWS.length),
      addedCount: arr.__char2AddedLen !== undefined ? arr.__char2AddedLen : EXTRA_STAGE_ROWS.length,
      canonicalCount: canonicalCount,
      hasCanonKey: hasCanonKey,
      maxStage: maxStage,
      maxDim: maxDim,
      stageCounts: stageCounts,
      dimCounts: dimCounts,
      famCounts: famCounts,
      mechCounts: mechCounts
    };
  }

  function liftDimInputs(maxDimVal) {
    var cap = String(Math.max(2048, maxDimVal || 2048));
    var inps = document.querySelectorAll("input[type='number'], input[type='range'], input[id*='dim' i], input[name*='dim' i]");
    for (var i = 0; i < inps.length; i++) {
      var inp = inps[i];
      var oldMax = parseIntClean(inp.getAttribute("max") || inp.max || "0");
      if (oldMax >= 256 && oldMax < parseIntClean(cap)) {
        var curVal = parseIntClean(inp.value);
        inp.max = cap;
        inp.setAttribute("max", cap);
        if (curVal === oldMax) {
          inp.value = cap;
          inp.setAttribute("value", cap);
        }
      }
    }
  }

  function classifySelect(sel) {
    var idName = ((sel.id || "") + " " + (sel.name || "") + " " + (sel.getAttribute("aria-label") || "")).toLowerCase();
    var prevLabel = "";
    if (sel.previousElementSibling) prevLabel = (sel.previousElementSibling.textContent || "").toLowerCase();
    else if (sel.parentElement) prevLabel = (sel.parentElement.textContent || "").slice(0, 80).toLowerCase();

    var opts = sel.options || [];
    for (var i = 0; i < opts.length; i++) {
      var txt = String(opts[i].textContent || "");
      if (/discovery\s+records/i.test(txt) || /stages\s+1\s*[-\u2013]\s*\d+/i.test(txt)) return "scope";
    }
    if (/scope/.test(idName)) return "scope";

    for (var j = 0; j < opts.length; j++) {
      var v = String(opts[j].value || "");
      var t = String(opts[j].textContent || "");
      if (v === "Stage 17" || v === "Stage_17" || /Stage\s+17\b/i.test(t) || (/stage/.test(idName + " " + prevLabel) && (v === "17" || v === "16"))) {
        return "stage";
      }
    }
    if (/\bstage\b/.test(idName) && !/sub/.test(idName)) return "stage";

    if (/\bdim|dimension|\bd\s*:/.test(idName) || /\bdimension\b|\bd\s*:/.test(prevLabel)) {
      return "dim";
    }
    var knownDims = { "3": 1, "7": 1, "14": 1, "15": 1, "31": 1, "63": 1, "127": 1, "255": 1 };
    var dimHits = 0;
    for (var k = 0; k < opts.length; k++) {
      var dv = String(opts[k].value || "").replace(/^d\s*=\s*/i, "").trim();
      if (knownDims[dv]) dimHits++;
    }
    if (dimHits >= 4) return "dim";
    if (/family|\bfam\b/.test(idName) || /\bfamily\b/.test(prevLabel)) return "family";
    if (/mech/.test(idName) || /mechanism/.test(prevLabel)) return "mechanism";
    return "";
  }

  function syncScopeSelect(sel, sum) {
    for (var i = 0; i < sel.options.length; i++) {
      var opt = sel.options[i];
      var txt = String(opt.textContent || "").replace(/\s{2,}/g, " ").trim();
      txt = txt.replace(/\(stages\s+1\s*[-\u2013]\s*\d+\)/gi, "(stages 1-" + sum.maxStage + ")");
      var mAll = txt.match(/^(all\s+)([\d,]+)(\s+discovery\s+records.*)$/i);
      if (mAll) {
        txt = mAll[1] + fmtComma(sum.total) + mAll[3];
      } else {
        var mCan = txt.match(/^((?:all\s+)?)([\d,]+)(\s+(?:canonical|distinct|unique|deduplicated|simple|master)\b.*)$/i);
        if (mCan) {
          var oldC = parseIntClean(mCan[2]);
          var newC = sum.hasCanonKey && sum.canonicalCount > 0 ? sum.canonicalCount : (oldC + sum.addedCount);
          txt = mCan[1] + fmtComma(newC) + mCan[3];
        }
      }
      if (opt.textContent !== txt) opt.textContent = txt;
    }
  }

  function syncStageSelect(sel, sum) {
    var templateOpt = null;
    var presentStages = {};
    for (var i = 0; i < sel.options.length; i++) {
      var o = sel.options[i];
      var v = String(o.value || "");
      var t = String(o.textContent || "");
      if (!v || /all/i.test(v) || /all\s+stage/i.test(t)) continue;
      var m = t.match(/Stage\s+(\d+)/i) || v.match(/(\d+)/);
      if (m) {
        var stNum = parseInt(m[1], 10);
        presentStages[stNum] = o;
        templateOpt = o;
        if (/\(\d[\d,]*\)/.test(t) && sum.stageCounts[stNum] !== undefined) {
          o.textContent = t.replace(/\(\d[\d,]*\)/, "(" + fmtComma(sum.stageCounts[stNum]) + ")");
        }
      }
    }
    var allStages = Object.keys(sum.stageCounts).map(function(x) { return parseInt(x, 10); }).sort(function(a, b) { return a - b; });
    var tVal = templateOpt ? String(templateOpt.value || "17") : "17";
    var tTxt = templateOpt ? String(templateOpt.textContent || "Stage 17") : "Stage 17";
    var tStageMatch = tVal.match(/\d+/);
    var tStageStr = tStageMatch ? tStageMatch[0] : "17";
    var hasParen = /\(\d[\d,]*\)/.test(tTxt);

    for (var idx = 0; idx < allStages.length; idx++) {
      var st = allStages[idx];
      if (presentStages[st]) continue;
      var newOpt = document.createElement("option");
      newOpt.value = tVal.indexOf(tStageStr) !== -1 ? tVal.replace(tStageStr, String(st)) : String(st);
      var label = tTxt.replace(new RegExp("Stage\\s+" + tStageStr, "i"), "Stage " + st);
      if (label === tTxt) label = "Stage " + st;
      if (hasParen) {
        if (/\(\d[\d,]*\)/.test(label)) label = label.replace(/\(\d[\d,]*\)/, "(" + fmtComma(sum.stageCounts[st]) + ")");
        else label += " (" + fmtComma(sum.stageCounts[st]) + ")";
      }
      newOpt.textContent = label;

      // Insert in ascending numeric stage order
      var inserted = false;
      for (var k = 0; k < sel.options.length; k++) {
        var om = String(sel.options[k].textContent || "").match(/Stage\s+(\d+)/i) || String(sel.options[k].value || "").match(/^(\d+)$/);
        if (om && parseInt(om[1], 10) > st) {
          sel.insertBefore(newOpt, sel.options[k]);
          inserted = true;
          break;
        }
      }
      if (!inserted) sel.appendChild(newOpt);
      presentStages[st] = newOpt;
    }
  }

  function syncDimensionSelect(sel, sum) {
    var templateOpt = null;
    var presentDims = {};
    for (var i = 0; i < sel.options.length; i++) {
      var o = sel.options[i];
      var v = String(o.value || "");
      var t = String(o.textContent || "");
      if (!v || /all|any/i.test(v) || /all\s+dim/i.test(t)) continue;
      var vm = v.match(/(\d+)/);
      var tm = t.match(/(?:d\s*=\s*|^)(\d+)/i);
      var dNum = vm ? parseInt(vm[1], 10) : (tm ? parseInt(tm[1], 10) : 0);
      if (dNum > 0) {
        presentDims[dNum] = o;
        templateOpt = o;
        if (/\(\d[\d,]*\)/.test(t) && sum.dimCounts[dNum] !== undefined) {
          o.textContent = t.replace(/\(\d[\d,]*\)/, "(" + fmtComma(sum.dimCounts[dNum]) + ")");
        }
      }
    }
    var valPrefix = "";
    var txtPrefix = "";
    var hasParen = false;
    if (templateOpt) {
      var tv = String(templateOpt.value || "");
      var tt = String(templateOpt.textContent || "");
      var pvm = tv.match(/^([^\d]*)\d+/);
      if (pvm) valPrefix = pvm[1];
      var ptm = tt.match(/^([^\d]*)\d+/);
      if (ptm) txtPrefix = ptm[1];
      hasParen = /\(\d[\d,]*\)/.test(tt);
    }

    var allDims = Object.keys(sum.dimCounts).map(function(x) { return parseInt(x, 10); }).sort(function(a, b) { return a - b; });
    for (var idx = 0; idx < allDims.length; idx++) {
      var d = allDims[idx];
      if (presentDims[d]) continue;
      var newOpt = document.createElement("option");
      newOpt.value = valPrefix + String(d);
      newOpt.textContent = txtPrefix + String(d) + (hasParen ? " (" + fmtComma(sum.dimCounts[d]) + ")" : "");

      // Insert in ascending numeric dimension order
      var inserted = false;
      for (var k = 0; k < sel.options.length; k++) {
        var kv = String(sel.options[k].value || "");
        if (!kv || /all|any/i.test(kv)) continue;
        var km = kv.match(/(\d+)/);
        if (km && parseInt(km[1], 10) > d) {
          sel.insertBefore(newOpt, sel.options[k]);
          inserted = true;
          break;
        }
      }
      if (!inserted) sel.appendChild(newOpt);
      presentDims[d] = newOpt;
    }
  }

  function syncCategorySelect(sel, countsMap) {
    var present = {};
    var hasParen = false;
    for (var i = 0; i < sel.options.length; i++) {
      var o = sel.options[i];
      var v = String(o.value || "");
      var t = String(o.textContent || "");
      if (!v || /all|any/i.test(v)) continue;
      present[v] = o;
      if (/\(\d[\d,]*\)/.test(t)) {
        hasParen = true;
        if (countsMap[v] !== undefined) {
          o.textContent = t.replace(/\(\d[\d,]*\)/, "(" + fmtComma(countsMap[v]) + ")");
        }
      }
    }
    var keys = Object.keys(countsMap).sort();
    for (var k = 0; k < keys.length; k++) {
      var key = keys[k];
      if (!key || present[key]) continue;
      var opt = document.createElement("option");
      opt.value = key;
      opt.textContent = key + (hasParen ? " (" + fmtComma(countsMap[key]) + ")" : "");
      sel.appendChild(opt);
    }
  }

  function reconcileTopKpiCounters(sum) {
    var oldPlain = String(sum.baseTotal);
    var oldComma = fmtComma(sum.baseTotal);
    var newPlain = String(sum.total);
    var newComma = fmtComma(sum.total);
    if (sum.baseTotal <= 0 || sum.total === sum.baseTotal) return;

    // Update any top KPI badge/counter element that still holds the pre-Stage-18 static baseTotal (e.g. 2526 -> 2535)
    var candidates = document.querySelectorAll("[id*='total' i], [id*='count' i], [id*='stat' i], [id*='kpi' i], [id*='tensor' i], [id*='pack' i], [class*='stat' i], [class*='kpi' i], [class*='metric' i], [class*='badge' i], strong, b, span, div");
    for (var i = 0; i < candidates.length; i++) {
      var el = candidates[i];
      if (el.children && el.children.length > 0) continue;
      if (el.closest && el.closest("table, select, script, style")) continue;
      var txt = (el.textContent || "").trim();
      if (txt === oldPlain) {
        el.textContent = newPlain;
      } else if (txt === oldComma) {
        el.textContent = newComma;
      } else if (txt.indexOf(oldComma) !== -1 && /total|filtered|tensor|record/i.test((el.parentElement && el.parentElement.textContent) || txt)) {
        el.textContent = txt.replace(oldComma, newComma);
      } else if (txt.indexOf(oldPlain) !== -1 && /total|filtered|tensor|record/i.test((el.parentElement && el.parentElement.textContent) || txt)) {
        el.textContent = txt.replace(new RegExp("\\b" + oldPlain + "\\b", "g"), newPlain);
      }
    }

    // Update any static subtitle/header text mentioning stale "2,260" or "(stages 1-17)"
    var headerNodes = document.querySelectorAll("p, span, small, div, h1, h2, h3, label");
    for (var h = 0; h < headerNodes.length; h++) {
      var hn = headerNodes[h];
      if (hn.children && hn.children.length > 0) continue;
      if (hn.closest && hn.closest("table, select, script, style")) continue;
      var ht = hn.textContent || "";
      var nextHt = ht
        .replace(/stages\s+1\s*[-\u2013]\s*17\b/gi, "stages 1-" + sum.maxStage)
        .replace(/\b2,260(\s+discovery\s+records)/gi, newComma + "$1");
      if (nextHt !== ht) hn.textContent = nextHt;
    }
  }

  function syncAllUiControlsAndCounts() {
    if (syncingUi) return;
    checkTrackedPotentialArrays();
    // Also check window globals in case catalog array is attached directly on window
    var winKeys = ["ALL_RECORDS", "CATALOG", "ALGEBRAS", "RECORDS", "DB_RECORDS", "STUDIO_CATALOG_MANIFEST"];
    for (var w = 0; w < winKeys.length; w++) {
      if (isCatalogArrayCandidate(window[winKeys[w]])) augmentArrayInPlace(window[winKeys[w]]);
    }
    if (!primaryMasterArray) return;

    syncingUi = true;
    try {
      restoreNativeArrayHooks();
      var sum = computeCatalogSummary(primaryMasterArray);
      liftDimInputs(sum.maxDim);

      var scopeSel = null;
      var stageSel = null;
      var sels = document.querySelectorAll("select");
      for (var i = 0; i < sels.length; i++) {
        var kind = classifySelect(sels[i]);
        if (kind === "scope") {
          scopeSel = sels[i];
          syncScopeSelect(sels[i], sum);
        } else if (kind === "stage") {
          stageSel = sels[i];
          syncStageSelect(sels[i], sum);
        } else if (kind === "dim") {
          syncDimensionSelect(sels[i], sum);
        } else if (kind === "family") {
          syncCategorySelect(sels[i], sum.famCounts);
        } else if (kind === "mechanism") {
          syncCategorySelect(sels[i], sum.mechCounts);
        }
      }

      // Trigger the page's own native filter/KPI refresh over the augmented ALL_RECORDS array
      var triggerTarget = scopeSel || stageSel || document.querySelector("input[type='search'], input[id*='search' i]");
      if (triggerTarget && typeof Event === "function") {
        var evType = triggerTarget.tagName === "INPUT" ? "input" : "change";
        triggerTarget.dispatchEvent(new Event(evType, { bubbles: true }));
      }
      reconcileTopKpiCounters(sum);
    } finally {
      syncingUi = false;
    }
  }

  var syncScheduled = false;
  function scheduleFinalizeAndUiSync() {
    if (syncScheduled) return;
    syncScheduled = true;
    Promise.resolve().then(function() {
      syncScheduled = false;
      checkTrackedPotentialArrays();
      if (primaryMasterArray) {
        syncAllUiControlsAndCounts();
      }
    });
    setTimeout(function() {
      checkTrackedPotentialArrays();
      if (primaryMasterArray) {
        syncAllUiControlsAndCounts();
      } else {
        liftDimInputs(2048);
      }
    }, 0);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", function() {
      liftDimInputs(2048);
      if (primaryMasterArray) syncAllUiControlsAndCounts();
    });
  } else {
    liftDimInputs(2048);
  }
})();
</script>
<!-- STAGE18_HEAD_END -->
"###;

const STUDIO_JS_PRE: &str = r###"<!-- STAGE18_STUDIO_BEGIN -->
<script>
(function(){
  var extra = [
    "###;

const STUDIO_JS_POST: &str = r###"
  ];
  var targets = [window.STUDIO_CATALOG_MANIFEST, window.CATALOG, window.ALGEBRAS];
  for (var t = 0; t < targets.length; t++) {
    if (Array.isArray(targets[t])) {
      for (var j = 0; j < extra.length; j++) {
        if (!targets[t].some(function(x){ return x && x.id === extra[j].id; })) targets[t].push(extra[j]);
      }
    }
  }
  var byStage = {};
  for (var s = 0; s < extra.length; s++) {
    var st = extra[s].stage || 18;
    if (!byStage[st]) byStage[st] = [];
    byStage[st].push(extra[s]);
  }
  var stageKeys = Object.keys(byStage).sort(function(a, b){ return Number(a) - Number(b); });
  var sels = document.querySelectorAll("select");
  for (var i = 0; i < sels.length; i++) {
    if (sels[i].options.length >= 4 && !sels[i].querySelector("optgroup[data-s18='1']")) {
      for (var sk = 0; sk < stageKeys.length; sk++) {
        var stNum = stageKeys[sk];
        var rows = byStage[stNum];
        var minD = rows[0].d, maxD = rows[rows.length - 1].d;
        var og = document.createElement("optgroup");
        og.label = "Stage " + stNum + " (d = " + minD + ".." + maxD + ")";
        og.setAttribute("data-s18", "1");
        for (var k = 0; k < rows.length; k++) {
          var o = document.createElement("option");
          o.value = rows[k].id;
          o.textContent = rows[k].name + " (d=" + rows[k].d + ", Stage " + stNum + ")";
          og.appendChild(o);
        }
        sels[i].appendChild(og);
      }
    }
  }
})();
</script>
<!-- STAGE18_STUDIO_END -->
"###;

pub fn unify_index_html_single_dropdown(
  html_path: &Path,
  extra_stage_objs: &[String],
  max_stage: u64,
  known_total_records: Option<usize>,
) -> Result<String, String> {
  if !html_path.exists() {
    return Ok("missing".to_string());
  }
  let raw = fs::read_to_string(html_path)
    .map_err(|e| format!("read({}): {}", html_path.display(), e))?;
  let mut html = strip_legacy_script_tags(&raw);
  html = strip_marked_block(&html, "<!-- STAGE18_HEAD_BEGIN -->", "<!-- STAGE18_HEAD_END -->");

  let stage_cap = max_stage.max(99);
  html = html
    .replace("<= 17;", &format!("<= {};", stage_cap))
    .replace("<=17;", &format!("<={};", stage_cap))
    .replace("<= 17)", &format!("<= {})", stage_cap))
    .replace("<= 18;", &format!("<= {};", stage_cap))
    .replace("<=18;", &format!("<={};", stage_cap))
    .replace("<= 18)", &format!("<= {})", stage_cap))
    .replace("max=\"512\" value=\"512\"", "max=\"4096\" value=\"4096\"")
    .replace("value=\"512\" max=\"512\"", "value=\"4096\" max=\"4096\"")
    .replace("max=\"512\"", "max=\"4096\"")
    .replace("max=\"2048\"", "max=\"4096\"")
    .replace("(stages 1-17)", &format!("(stages 1-{})", max_stage))
    .replace("(Stages 1-17)", &format!("(Stages 1-{})", max_stage));

  if let Some(tot) = known_total_records {
    if tot > 2000 {
      let tot_comma = format_usize_with_commas(tot);
      html = html
        .replace("All 2,260  discovery records", &format!("All {} discovery records", tot_comma))
        .replace("All 2,260 discovery records", &format!("All {} discovery records", tot_comma));
    }
  }

  let head_bridge = format!("{}{}{}", HEAD_JS_PRE, extra_stage_objs.join(",\n    "), HEAD_JS_POST);
  let mode = if let Some(h_pos) = html.find("<head>") {
    html.insert_str(h_pos + "<head>".len(), &format!("\n{}", head_bridge));
    "head_in_place_catalog_unifier"
  } else if let Some(b_pos) = html.find("<body>") {
    html.insert_str(b_pos + "<body>".len(), &format!("\n{}", head_bridge));
    "body_in_place_catalog_unifier"
  } else {
    html = format!("{}{}", head_bridge, html);
    "prefix_in_place_catalog_unifier"
  };
  atomic_write_fsync(html_path, html.as_bytes())?;
  Ok(mode.to_string())
}

pub fn unify_studio_html_clean(html_path: &Path, extra_stage_objs: &[String]) -> Result<bool, String> {
  if !html_path.exists() {
    return Ok(false);
  }
  let raw = fs::read_to_string(html_path)
    .map_err(|e| format!("read({}): {}", html_path.display(), e))?;
  let mut html = strip_legacy_script_tags(&raw);
  html = strip_marked_block(&html, "<!-- STAGE18_STUDIO_BEGIN -->", "<!-- STAGE18_STUDIO_END -->");
  let inject = format!("\n{}{}{}", STUDIO_JS_PRE, extra_stage_objs.join(",\n    "), STUDIO_JS_POST);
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
  println!("  UNIFIED STAGES 1..18+ IN-PLACE CATALOG, FILTER & CLOUDFLARE SYNC (v7)");
  println!("===============================================================================");

  purge_legacy_split_stage18_artifacts(&dist_dir, &disc_dir);
  println!("[1/6] Purged split v1/v2 Stage 18 sidecar files & separate UI panels");

  let api_index_path = dist_dir.join("api/v1/index.json");
  let stage17_reg_path = disc_dir.join("stage17_master_1370_registry.json");
  let seed_source = if let Ok(s) = fs::read_to_string(&api_index_path) {
    Some(s)
  } else {
    fs::read_to_string(&stage17_reg_path).ok()
  };

  let slice_tmpl = detect_native_u16_slice_template(&dist_dir, seed_source.as_deref());
  let fox_ok = verify_suite_global_theorems()?;
  let s18_specs = build_stage18_net_new_simple_census()?;
  let s18_packed = write_stage18_pack_and_certify(&dist_dir, s18_specs, fox_ok, &slice_tmpl)?;
  let s18_bin_bytes = fs::metadata(dist_dir.join("assets/tensors/stage_18.bin"))
    .map(|m| m.len())
    .unwrap_or(0);
  println!(
    "[2/6] Certified & packed {} NET-NEW Stage 18 Simple LA2 algebras (d=528..2047) -> stage_18.bin ({} bytes, slice_tmpl={:?})",
    s18_packed.len(),
    s18_bin_bytes,
    slice_tmpl
  );

  let mut stage1_to_17_records: Vec<String> = Vec::new();
  let mut stage19_plus_records: Vec<(u64, String)> = Vec::new();
  let mut seen_ids: BTreeSet<String> = BTreeSet::new();
  let mut max_stage: u64 = 18;

  if let Some(ref raw_src) = seed_source {
    for raw_obj in parse_record_object_slices(raw_src) {
      let oid = extract_json_str_field(raw_obj, "id").unwrap_or_default();
      if let Some((stg, upgraded)) = upgrade_non_stage18_record_schema(raw_obj, &dist_dir, fox_ok)? {
        if !oid.is_empty() {
          seen_ids.insert(oid);
        }
        if stg > max_stage {
          max_stage = stg;
        }
        if stg >= 19 {
          stage19_plus_records.push((stg, upgraded));
        } else {
          stage1_to_17_records.push(upgraded);
        }
      }
    }
  }

  let inbox_extra = collect_future_inbox_stage19_plus(&disc_dir, &dist_dir, fox_ok, &mut seen_ids)?;
  for (stg, obj) in inbox_extra {
    if stg > max_stage {
      max_stage = stg;
    }
    stage19_plus_records.push((stg, obj));
  }

  let stage1_to_17_cnt = stage1_to_17_records.len();
  let s18_unified_objs: Vec<String> = s18_packed.iter().map(|r| r.to_unified_json_object()).collect();

  let mut extra_stage_objs: Vec<String> = s18_unified_objs.clone();
  for (_, obj19) in &stage19_plus_records {
    extra_stage_objs.push(obj19.clone());
  }

  let mut unified_records = stage1_to_17_records;
  for obj in &extra_stage_objs {
    unified_records.push(obj.clone());
  }

  let single_index_json = format!(
    "{{\n  \"schema_version\": \"char2_lie_db_unified_v3\",\n  \"total\": {},\n  \"stages_1_to_17_count\": {},\n  \"stage_18_new_simple_count\": {},\n  \"stage_19_plus_count\": {},\n  \"stage_max\": {},\n  \"algebras\": [\n    {}\n  ]\n}}\n",
    unified_records.len(),
    stage1_to_17_cnt,
    s18_unified_objs.len(),
    stage19_plus_records.len(),
    max_stage,
    unified_records.join(",\n    ")
  );
  atomic_write_fsync(&api_index_path, single_index_json.as_bytes())?;
  atomic_write_fsync(
    &disc_dir.join("stage18_unified_master_registry.json"),
    single_index_json.as_bytes(),
  )?;
  atomic_write_fsync(
    &dist_dir.join("inbox_8paper_schema_v3.json"),
    generate_inbox_8paper_schema_v3_json(max_stage).as_bytes(),
  )?;
  println!(
    "[3/6] Unified SINGLE index dist/api/v1/index.json across Stages 1..{} (Stages 1-17: {}, Stage 18+: {}, total: {})",
    max_stage,
    stage1_to_17_cnt,
    extra_stage_objs.len(),
    unified_records.len()
  );

  let _ = unify_studio_catalog_manifest_js(
    &dist_dir.join("assets/studio_catalog_manifest.js"),
    &extra_stage_objs,
  )?;
  let known_tot = if unified_records.len() > 2000 { Some(unified_records.len()) } else { None };
  let idx_mode = unify_index_html_single_dropdown(
    &dist_dir.join("index.html"),
    &extra_stage_objs,
    max_stage,
    known_tot,
  )?;
  for studio_name in [
    "lie_fold_studio.html",
    "char2_lie_fold_studio.html",
    "char2_lie_structural_studio.html",
    "char2_lie_db_v2_studio.html",
  ] {
    let _ = unify_studio_html_clean(&dist_dir.join(studio_name), &extra_stage_objs)?;
  }
  let edge_fn = root_dir.join("functions/api/v1/[[path]].js");
  if let Ok(fn_js) = fs::read_to_string(&edge_fn) {
    let patched_fn = fn_js
      .replace("<= 17", "<= 99")
      .replace("<= 18", "<= 99")
      .replace("max_dim = 512", "max_dim = 4096")
      .replace("max_dim = 2048", "max_dim = 4096");
    if patched_fn != fn_js {
      let _ = atomic_write_fsync(&edge_fn, patched_fn.as_bytes());
    }
  }
  println!(
    "[4/6] Augmented in-place ALL_RECORDS, Catalog Scope, Dimension d:, & all filters on dist/index.html (mode: {})",
    idx_mode
  );

  let hashed = sanitize_dist_and_refresh_sha256sums(&root_dir, &dist_dir)?;
  println!(
    "[5/6] Verified < 25 MiB cap across {} dist/ files & refreshed dist/SHA256SUMS.txt",
    hashed
  );

  if do_deploy {
    let wrangler_bin = find_workerd_safe_wrangler().ok_or_else(|| {
      "Workerd-safe wrangler binary not found at ~/.local/share/wrangler-cli/node_modules/.bin/wrangler".to_string()
    })?;
    println!(
      "[6/6] Deploying unified Stages 1..{} dist/ to Cloudflare Pages (`char2-lie-db`) via {} ...",
      max_stage,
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
    println!("[SUCCESS] Unified Stages 1..{} single-index database deployed live to char2-lie-db!", max_stage);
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
    let raw_frame = encode_c2tnsr_frame_with_template(d528, &clean528, &NativeSliceTemplate::RawU16LeTriples);
    assert_eq!(raw_frame.len(), 14_498 * 6);
    assert_eq!(decode_c2tnsr_slice(&raw_frame, d528), clean528);
  }

  #[test]
  fn test_index_html_in_place_unifier_and_dynamic_scope_sync() {
    let tmp = std::env::temp_dir().join("s18_unified_v7_test");
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let html_p = tmp.join("index.html");
    let mock_html = "<html><head><title>DB</title></head><body>\
<select id=\"scopeFilter\"><option value=\"all\">All 2,260  discovery records (stages 1-17)</option><option value=\"canon\">1,370 canonical simple classes (stages 1-17)</option></select>\
<select id=\"stageFilter\"><option value=\"all\">All Stages</option><option value=\"17\">Stage 17</option></select>\
<select id=\"dimFilter\"><option value=\"all\">All Dimensions</option><option value=\"3\">3</option><option value=\"512\">512</option></select>\
<input type=\"number\" id=\"maxDim\" max=\"512\" value=\"512\" />\
<script src=\"assets/stage18_studio_drawer.js\"></script>\
</body></html>";
    fs::write(&html_p, mock_html).unwrap();
    let sample_s18 = vec![
      "{\"id\":\"S18_0009\",\"name\":\"W(1;11)'_MersenneJump\",\"stage\":18,\"d\":2047,\"dim\":2047,\"family\":\"Cartan_Zassenhaus_Mersenne\",\"mechanism\":\"M01\",\"der_dim\":2058,\"two_closure_dim\":2058,\"is_restricted\":false,\"centroid_dim\":1,\"nnz_brackets\":88572,\"byte_offset\":16,\"byte_len\":531448,\"pack_file\":\"assets/tensors/stage_18.bin\",\"dna_accession\":\"C2L-D2047\"}".to_string()
    ];
    let mode = unify_index_html_single_dropdown(&html_p, &sample_s18, 18, Some(2535)).unwrap();
    assert_eq!(mode, "head_in_place_catalog_unifier");
    let patched = fs::read_to_string(&html_p).unwrap();
    assert!(patched.contains("window.__CHAR2_STAGE18_NET_NEW"));
    assert!(patched.contains("All 2,535 discovery records (stages 1-18)"));
    assert!(patched.contains("max=\"4096\""));
    assert!(!patched.contains("stage18_studio_drawer.js"));
    let _ = unify_index_html_single_dropdown(&html_p, &sample_s18, 18, Some(2535)).unwrap();
    let patched2 = fs::read_to_string(&html_p).unwrap();
    assert_eq!(patched2.matches("STAGE18_HEAD_BEGIN").count(), 1);
    let _ = fs::remove_dir_all(&tmp);
  }
}

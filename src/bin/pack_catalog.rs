//! Phase A Preprocessor (100% Pure Rust `std`, Zero External Crate Dependencies):
//! Red-Team / Truthmode Canonical Catalog Packer.
//! Ingests:
//!   - `canonical_catalog/canonical_master_catalog.json`
//!     (130 certified real isomorphism classes + 3,963 deduplicated procedural primaries)
//!   - `canonical_catalog/isomorphic_map.json`
//!     (422 aliased IDs merged cleanly under `aliases` on their canonical primary rep)
//! Emits atomically:
//!   - `assets/catalog_index.bin` (unified `C2LIEDB1` + trailing `C2ALIAS1` section)
//!   - `assets/tensors/stage_01.bin..stage_17.bin` (all strictly < 25.00 MiB)

// --- Workstreams 5 & 6: Extensible Catalog v2 & Lie DNA Marker ---
#[allow(dead_code)]
#[path = "../extensible_catalog_v2.rs"]
pub mod extensible_catalog_v2;
#[allow(unused_imports)]
pub use extensible_catalog_v2::lie_dna_marker;
#[path = "../catalog_schema.rs"]
mod catalog_schema;
#[path = "../wasm_verifier.rs"]
mod wasm_verifier;
#[path = "../cas_exporter.rs"]
mod cas_exporter;

use catalog_schema::{
    encode_tensor_payload, AlgebraMeta, CatalogIndex, TensorEncoding, SCHEMA_VERSION, TENSOR_MAGIC,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;

const CLOUDFLARE_MAX_SHARD_BYTES: u64 = 25 * 1024 * 1024;
const CANONICAL_MASTER_PATH: &str = "canonical_catalog/canonical_master_catalog.json";
const ISOMORPHIC_MAP_PATH: &str = "canonical_catalog/isomorphic_map.json";

pub type JMap = BTreeMap<String, JVal>;

#[derive(Debug, Clone)]
pub enum JVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(JMap),
}

#[allow(dead_code)]
impl JVal {
    pub fn as_object(&self) -> Option<&JMap> {
        if let JVal::Obj(m) = self { Some(m) } else { None }
    }
    pub fn as_array(&self) -> Option<&Vec<JVal>> {
        if let JVal::Arr(a) = self { Some(a) } else { None }
    }
    pub fn as_str(&self) -> Option<&str> {
        if let JVal::Str(s) = self { Some(s.as_str()) } else { None }
    }
    pub fn as_bool(&self) -> Option<bool> {
        if let JVal::Bool(b) = self { Some(*b) } else { None }
    }
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            JVal::Num(n) if *n >= 0.0 => Some(*n as u64),
            JVal::Str(s) => s.trim().parse::<u64>().ok(),
            _ => None,
        }
    }
    pub fn to_compact_json(&self) -> String {
        match self {
            JVal::Null => "null".to_string(),
            JVal::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            JVal::Num(n) => {
                if n.fract() == 0.0 {
                    format!("{:.0}", n)
                } else {
                    format!("{}", n)
                }
            }
            JVal::Str(s) => format!("{:?}", s),
            JVal::Arr(arr) => {
                let parts: Vec<String> = arr.iter().map(|v| v.to_compact_json()).collect();
                format!("[{}]", parts.join(","))
            }
            JVal::Obj(map) => {
                let parts: Vec<String> = map
                    .iter()
                    .map(|(k, v)| format!("{:?}:{}", k, v.to_compact_json()))
                    .collect();
                format!("{{{}}}", parts.join(","))
            }
        }
    }
}

// --- Zero-Dependency Recursive-Descent JSON Parser ---

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { src: s.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.src.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JVal, String> {
        let Some(c) = self.peek() else {
            return Err("Unexpected EOF".to_string());
        };
        match c {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => self.parse_str().map(JVal::Str),
            b't' | b'f' => self.parse_bool(),
            b'n' => self.parse_null(),
            b'-' | b'0'..=b'9' => self.parse_num(),
            _ => Err(format!("Unexpected byte '{}' at pos {}", c as char, self.pos)),
        }
    }

    fn parse_obj(&mut self) -> Result<JVal, String> {
        self.pos += 1; // skip '{'
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            if self.peek() != Some(b'"') {
                return Err(format!("Expected string key at pos {}", self.pos));
            }
            let key = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("Expected ':' at pos {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    if self.peek() == Some(b'}') {
                        self.pos += 1;
                        break;
                    }
                }
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("Expected ',' or '}}' at pos {}", self.pos)),
            }
        }
        Ok(JVal::Obj(map))
    }

    fn parse_arr(&mut self) -> Result<JVal, String> {
        self.pos += 1; // skip '['
        let mut arr = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JVal::Arr(arr));
        }
        loop {
            let val = self.parse_value()?;
            arr.push(val);
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    if self.peek() == Some(b']') {
                        self.pos += 1;
                        break;
                    }
                }
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(format!("Expected ',' or ']' at pos {}", self.pos)),
            }
        }
        Ok(JVal::Arr(arr))
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        self.pos += 1; // skip opening '"'
        let mut out = Vec::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(String::from_utf8_lossy(&out).into_owned());
            } else if b == b'\\' && self.pos < self.src.len() {
                let esc = self.src[self.pos];
                self.pos += 1;
                match esc {
                    b'"' | b'\\' | b'/' => out.push(esc),
                    b'b' => out.push(0x08),
                    b'f' => out.push(0x0c),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'u' => {
                        if self.pos + 4 <= self.src.len() {
                            if let Ok(hex_s) = std::str::from_utf8(&self.src[self.pos..self.pos + 4]) {
                                if let Ok(code) = u32::from_str_radix(hex_s, 16) {
                                    if let Some(ch) = char::from_u32(code) {
                                        let mut buf = [0u8; 4];
                                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                                    }
                                }
                            }
                            self.pos += 4;
                        }
                    }
                    _ => out.push(esc),
                }
            } else {
                out.push(b);
            }
        }
        Err("Unterminated string".to_string())
    }

    fn parse_bool(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        if self.src[self.pos..].starts_with(b"true") {
            self.pos += 4;
            Ok(JVal::Bool(true))
        } else if self.src[self.pos..].starts_with(b"false") {
            self.pos += 5;
            Ok(JVal::Bool(false))
        } else {
            Err(format!("Invalid bool at pos {}", self.pos))
        }
    }

    fn parse_null(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        if self.src[self.pos..].starts_with(b"null") {
            self.pos += 4;
            Ok(JVal::Null)
        } else {
            Err(format!("Invalid null at pos {}", self.pos))
        }
    }

    fn parse_num(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E' => self.pos += 1,
                _ => break,
            }
        }
        let s = std::str::from_utf8(&self.src[start..self.pos]).map_err(|e| e.to_string())?;
        let n = s.parse::<f64>().map_err(|e| e.to_string())?;
        Ok(JVal::Num(n))
    }
}

fn parse_json_str(s: &str) -> Result<JVal, String> {
    let mut p = JsonParser::new(s);
    p.parse_value()
}

// --- Zero-Dependency Pure-Rust FIPS 180-4 SHA-256 ---

fn sha256_digest(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];

    let bit_len = (data.len() as u64) * 8;
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0x00);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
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
                .wrapping_add(K[i])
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
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn parse_hex_sha256(s: &str) -> Option<[u8; 32]> {
    let bytes = s.trim().as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        let pair = std::str::from_utf8(&bytes[i * 2..i * 2 + 2]).ok()?;
        out[i] = u8::from_str_radix(pair, 16).ok()?;
    }
    Some(out)
}

/// Atomic file write: write `.tmp` -> flush -> fsync (`sync_all`) -> rename.
fn atomic_write_bytes(path: &Path, data: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("Failed to create parent directory");
    }
    let tmp_path = path.with_extension(format!(
        "{}.tmp",
        path.extension().and_then(|s| s.to_str()).unwrap_or("bin")
    ));
    {
        let mut f = File::create(&tmp_path).expect("Failed to create temporary output file");
        f.write_all(data).expect("Failed to write temporary output file");
        f.flush().expect("Failed to flush temporary output file");
        f.sync_all().expect("Failed to fsync temporary output file");
    }
    fs::rename(&tmp_path, path).expect("Failed to atomically rename temporary output file");
}

fn assert_all_assets_under_cloudflare_limit(assets_dir: &Path) -> (usize, u64, String) {
    let mut checked = 0usize;
    let mut max_bytes = 0u64;
    let mut max_name = String::new();
    let mut dirs = vec![assets_dir.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).expect("Failed to scan assets directory") {
            let entry = entry.expect("Failed to read directory entry");
            let p = entry.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.is_file() {
                let sz = fs::metadata(&p).expect("Failed to stat asset file").len();
                assert!(
                    sz < CLOUDFLARE_MAX_SHARD_BYTES,
                    "Cloudflare Pages 25.00 MiB shard limit violated: {} is {} bytes (>= {})",
                    p.display(),
                    sz,
                    CLOUDFLARE_MAX_SHARD_BYTES
                );
                checked += 1;
                if sz > max_bytes {
                    max_bytes = sz;
                    max_name = p.display().to_string();
                }
            }
        }
    }
    (checked, max_bytes, max_name)
}

fn main() {
    {
        let raw_args: Vec<String> = std::env::args().collect();
        let add_pos = raw_args.iter().position(|a| a == "--add");
        let ingest_inbox = raw_args.iter().any(|a| a == "--ingest-inbox");
        if add_pos.is_some() || ingest_inbox {
            let allow_ns = raw_args.iter().any(|a| a == "--allow-nonsimple");
            let dry_run = raw_args.iter().any(|a| a == "--dry-run");
            let verify_after = raw_args.iter().any(|a| a == "--verify-packs");
            let root = Path::new(".");
            let idx_path = root.join("assets").join("catalog_index.bin");
            let mut cat = if idx_path.exists() {
                extensible_catalog_v2::ExtensibleCatalogV2::load_from_path(&idx_path)
                    .unwrap_or_else(|_| extensible_catalog_v2::ExtensibleCatalogV2::new_empty())
            } else {
                extensible_catalog_v2::ExtensibleCatalogV2::new_empty()
            };
            let mut opts = extensible_catalog_v2::IngestionOptions::default();
            opts.allow_nonsimple = allow_ns;
            opts.dry_run_inspect_only = dry_run;
            if let Some(pos) = add_pos {
                let p_str = raw_args.get(pos + 1).expect("missing JSON path after --add");
                let text = fs::read_to_string(p_str).expect("failed to read --add JSON");
                let outs = extensible_catalog_v2::certify_and_ingest_candidate_batch_json(
                    &mut cat,
                    root,
                    p_str,
                    &text,
                    opts,
                )
                .expect("C2LIEDB2 --add pipeline error");
                for out in &outs {
                    print!("{}", extensible_catalog_v2::format_certification_outcome(out));
                }
            }
            if ingest_inbox {
                let q_path = root.join("discoveries").join("inbox_quarantine.jsonl");
                if let Some(parent) = q_path.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let _ = fs::write(&q_path, b"");
                let batch = extensible_catalog_v2::ingest_inbox_directory(&mut cat, root, opts)
                    .expect("C2LIEDB2 inbox ingestion error");
                for (_path, out) in &batch {
                    print!("{}", extensible_catalog_v2::format_certification_outcome(out));
                }
            }
            if verify_after {
                let n = extensible_catalog_v2::verify_all_pack_shards(&cat, root)
                    .expect("C2LIEDB2 --verify-packs error");
                println!("[C2LIEDB2] Verified {} tensor pack shards (all <= 25.00 MiB).", n);
            }
            return;
        }
    }

    println!("==================================================================");
    println!(" char2_lie_hunter :: Red-Team Canonical Catalog Packer");
    println!("==================================================================");

    let out_assets_dir = Path::new("assets");
    let out_tensors_dir = Path::new("assets/tensors");
    fs::create_dir_all(out_tensors_dir).expect("Failed to create assets/tensors directory");

    // 1. Load canonical_catalog/isomorphic_map.json (422 aliased IDs -> canonical primary rep)
    let iso_text = fs::read_to_string(ISOMORPHIC_MAP_PATH)
        .expect("Failed to read canonical_catalog/isomorphic_map.json");
    let iso_root = parse_json_str(&iso_text)
        .expect("Failed to parse canonical_catalog/isomorphic_map.json");
    let iso_map_obj = iso_root
        .as_object()
        .and_then(|o| o.get("map"))
        .and_then(|v| v.as_object())
        .expect("Missing 'map' object in isomorphic_map.json");

    let mut iso_alias_to_primary: BTreeMap<String, String> = BTreeMap::new();
    let mut primary_to_iso_aliases: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (alias_id, entry) in iso_map_obj {
        let canonical_id = entry
            .as_object()
            .and_then(|o| get_str(o, &["canonical_id"]))
            .unwrap_or_else(|| panic!("Missing canonical_id for alias '{}' in isomorphic_map.json", alias_id));
        iso_alias_to_primary.insert(alias_id.clone(), canonical_id.clone());
        primary_to_iso_aliases
            .entry(canonical_id)
            .or_default()
            .push(alias_id.clone());
    }
    for aliases in primary_to_iso_aliases.values_mut() {
        aliases.sort();
        aliases.dedup();
    }
    println!(
        "  [+] Loaded {:>4} aliased IDs from {} (targeting {} canonical primaries)",
        iso_alias_to_primary.len(),
        ISOMORPHIC_MAP_PATH,
        primary_to_iso_aliases.len()
    );

    // 2. Load canonical_catalog/canonical_master_catalog.json
    let master_text = fs::read_to_string(CANONICAL_MASTER_PATH)
        .expect("Failed to read canonical_catalog/canonical_master_catalog.json");
    let master_root = parse_json_str(&master_text)
        .expect("Failed to parse canonical_catalog/canonical_master_catalog.json");
    let master_obj = master_root
        .as_object()
        .expect("canonical_master_catalog.json root must be a JSON object");

    let real_nodes = master_obj
        .get("records")
        .and_then(|v| v.as_array())
        .expect("Missing 'records' array in canonical_master_catalog.json");
    let proc_nodes = master_obj
        .get("procedural_and_metadata_records")
        .and_then(|v| v.as_array())
        .expect("Missing 'procedural_and_metadata_records' array in canonical_master_catalog.json");

    // Pre-scan real primary IDs and validate all isomorphic_map targets exist
    let mut real_primary_ids: BTreeSet<String> = BTreeSet::new();
    for (idx, node) in real_nodes.iter().enumerate() {
        let obj = node.as_object().expect("Real record must be object");
        let id = get_str(obj, &["id"])
            .unwrap_or_else(|| panic!("Missing id on real record[{}]", idx));
        assert!(
            real_primary_ids.insert(id.clone()),
            "Duplicate primary ID '{}' in canonical_master_catalog.json records[]",
            id
        );
    }
    for (alias_id, canonical_id) in &iso_alias_to_primary {
        assert!(
            real_primary_ids.contains(canonical_id),
            "isomorphic_map alias '{}' points to unknown canonical_id '{}'",
            alias_id,
            canonical_id
        );
        assert!(
            !real_primary_ids.contains(alias_id),
            "isomorphic_map alias '{}' collides with a real primary ID",
            alias_id
        );
    }

    // Pre-scan procedural effective_ids to detect cross-dim clashes & real/alias collisions
    let mut proc_eff_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, node) in proc_nodes.iter().enumerate() {
        let obj = node.as_object().expect("Procedural record must be object");
        let eff_id = get_str(obj, &["effective_id", "id"])
            .unwrap_or_else(|| panic!("Missing effective_id/id on procedural record[{}]", idx));
        *proc_eff_counts.entry(eff_id).or_insert(0) += 1;
    }

    let mut proc_final_ids: Vec<String> = Vec::with_capacity(proc_nodes.len());
    let mut all_primary_ids: BTreeSet<String> = real_primary_ids.clone();
    let mut disambiguated_cross_dim_count = 0usize;
    for (idx, node) in proc_nodes.iter().enumerate() {
        let obj = node.as_object().expect("Procedural record must be object");
        let eff_id = get_str(obj, &["effective_id", "id"])
            .unwrap_or_else(|| panic!("Missing effective_id/id on procedural record[{}]", idx));
        let dim = get_u16(obj, &["d", "dimension", "dim"])
            .unwrap_or_else(|| panic!("Missing dimension on procedural record[{}] ({})", idx, eff_id));
        let needs_disambig = proc_eff_counts.get(&eff_id).copied().unwrap_or(0) > 1
            || real_primary_ids.contains(&eff_id)
            || iso_alias_to_primary.contains_key(&eff_id);
        let final_id = if needs_disambig {
            disambiguated_cross_dim_count += 1;
            format!("{}::d{}", eff_id, dim)
        } else {
            eff_id
        };
        assert!(
            all_primary_ids.insert(final_id.clone()),
            "Duplicate primary ID '{}' after cross-dim disambiguation on procedural record[{}]",
            final_id,
            idx
        );
        proc_final_ids.push(final_id);
    }

    let mut stage_buffers: BTreeMap<u8, Vec<u8>> = BTreeMap::new();
    for s in 1..=17u8 {
        let mut buf = Vec::new();
        buf.extend_from_slice(TENSOR_MAGIC);
        buf.push(s);
        stage_buffers.insert(s, buf);
    }

    let mut records: Vec<AlgebraMeta> = Vec::with_capacity(real_nodes.len() + proc_nodes.len());

    // 3. Ingest all 130 certified real isomorphism classes (with exact real brackets + merged aliases)
    let mut merged_iso_aliases_verified = 0usize;
    for (idx, node) in real_nodes.iter().enumerate() {
        let obj = node.as_object().expect("Real record must be object");
        let id = get_str(obj, &["id"]).expect("Missing real record id");
        let source_file = get_str(obj, &["canonical_source_file"])
            .unwrap_or_else(|| CANONICAL_MASTER_PATH.to_string());
        let dimension = get_u16(obj, &["d", "dimension", "dim"])
            .unwrap_or_else(|| panic!("Missing d on real record '{}'", id));
        let (stage, sub_stage) = infer_stage_from_source(&source_file, &id);

        let inv_obj = obj.get("invariants").and_then(|v| v.as_object());
        let is_simple = inv_obj
            .and_then(|m| m.get("is_simple"))
            .and_then(|v| v.as_bool())
            .unwrap_or(true);
        let derivation_dim = get_u16_nested(obj, inv_obj, &["dim_der", "derivation_dim", "der_dim"])
            .unwrap_or(0);
        let centroid_dim = get_u16_nested(obj, inv_obj, &["centroid_dim", "dim_centroid"])
            .unwrap_or(1);

        let family = infer_real_family(&id, inv_obj, &source_file);
        let parent_id = get_str(obj, &["bucket_key"]).unwrap_or_default();
        let extension_type = get_str(obj, &["proof_type", "certification_tier"]).unwrap_or_default();
        let engel_summary = extract_canonical_summary(inv_obj);
        let engel_spectrum_hash = fnv1a_64(engel_summary.as_bytes());

        let triples = extract_canonical_triples(obj, dimension);
        let expected_triples = obj
            .get("triples_count")
            .and_then(|v| v.as_u64())
            .unwrap_or(0) as usize;
        assert!(
            !triples.is_empty(),
            "Certified real record '{}' (d={}) has 0 extracted brackets!",
            id,
            dimension
        );
        if expected_triples > 0 {
            assert_eq!(
                triples.len(),
                expected_triples,
                "Triples count mismatch on '{}': extracted {} vs triples_count {}",
                id,
                triples.len(),
                expected_triples
            );
        }

        let nnz_brackets = triples.len() as u32;
        let (encoding, tensor_bytes) = encode_tensor_payload(dimension, false, &triples);
        assert_ne!(
            encoding,
            TensorEncoding::ProceduralOnly,
            "Real record '{}' unexpectedly encoded as ProceduralOnly",
            id
        );

        let sha256 = get_str(obj, &["raw_tensor_sha256"])
            .and_then(|s| parse_hex_sha256(&s))
            .unwrap_or_else(|| {
                let mut hash_input = Vec::new();
                hash_input.extend_from_slice(id.as_bytes());
                hash_input.extend_from_slice(&dimension.to_le_bytes());
                hash_input.extend_from_slice(&tensor_bytes);
                sha256_digest(&hash_input)
            });

        // Merge isomorphic_map.json aliases + clean secondary record aliases
        let mut alias_set: BTreeSet<String> = BTreeSet::new();
        if let Some(iso_als) = primary_to_iso_aliases.get(&id) {
            for a in iso_als {
                if alias_set.insert(a.clone()) {
                    merged_iso_aliases_verified += 1;
                }
            }
        }
        if let Some(JVal::Arr(raw_als)) = obj.get("aliases") {
            for v in raw_als {
                if let Some(a) = v.as_str() {
                    if a.is_empty() || a == id {
                        continue;
                    }
                    // Never let an alias hijack another primary ID or another isomorphic_map target
                    if all_primary_ids.contains(a) {
                        continue;
                    }
                    if let Some(mapped_primary) = iso_alias_to_primary.get(a) {
                        if mapped_primary != &id {
                            continue;
                        }
                    }
                    alias_set.insert(a.to_string());
                }
            }
        }
        let aliases: Vec<String> = alias_set.into_iter().collect();

        let stage_chunk_id = stage.clamp(1, 17);
        let stage_buf = stage_buffers.entry(stage_chunk_id).or_default();
        let byte_offset = stage_buf.len() as u32;
        stage_buf.extend_from_slice(&tensor_bytes);
        let byte_len = tensor_bytes.len() as u32;

        records.push(AlgebraMeta {
            id,
            source_file,
            stage,
            sub_stage,
            dimension,
            even_dim: dimension,
            odd_dim: 0,
            is_superalgebra: false,
            is_simple,
            family,
            stratum_id: idx as u16,
            derivation_dim,
            h1_dim: 0,
            h2_dim: 0,
            h3_dim: 0,
            killing_radical_dim: dimension,
            centroid_dim,
            engel_spectrum_hash,
            engel_summary,
            gl_f2_orbit_certified: true,
            parent_id,
            extension_type,
            sha256,
            stage_chunk_id,
            byte_offset,
            byte_len,
            encoding,
            nnz_brackets,
            aliases,
        });
    }
    assert_eq!(
        merged_iso_aliases_verified,
        iso_alias_to_primary.len(),
        "Not all isomorphic_map.json aliases were merged ({} vs {})",
        merged_iso_aliases_verified,
        iso_alias_to_primary.len()
    );
    println!(
        "  [+] Packed {:>4} certified real isomorphism classes ({} isomorphic_map aliases merged)",
        real_nodes.len(),
        merged_iso_aliases_verified
    );

    // 4. Ingest all 3,963 deduplicated procedural primaries (strictly ProceduralOnly, zero synthetic Witt chopping)
    for (idx, (node, final_id)) in proc_nodes.iter().zip(proc_final_ids.into_iter()).enumerate() {
        let obj = node.as_object().expect("Procedural record must be object");
        let source_file = get_str(obj, &["canonical_source_file"])
            .unwrap_or_else(|| CANONICAL_MASTER_PATH.to_string());
        let dimension = get_u16(obj, &["d", "dimension", "dim"])
            .unwrap_or_else(|| panic!("Missing d on procedural record '{}'", final_id));
        let (stage, sub_stage) = infer_stage_from_source(&source_file, &final_id);

        let inv_obj = obj.get("invariants").and_then(|v| v.as_object());
        let rep_inv = inv_obj
            .and_then(|m| m.get("reported_invariants"))
            .and_then(|v| v.as_object());
        let proc_meta = inv_obj
            .and_then(|m| m.get("procedural_meta"))
            .and_then(|v| v.as_object());

        let derivation_dim = get_u16_nested(obj, inv_obj, &["dim_der", "derivation_dim", "der_dim"])
            .or_else(|| rep_inv.and_then(|r| get_u16(r, &["dim_der", "derivation_dim", "der_dim"])))
            .unwrap_or(0);
        let centroid_dim = get_u16_nested(obj, inv_obj, &["centroid_dim", "dim_centroid"])
            .or_else(|| rep_inv.and_then(|r| get_u16(r, &["centroid_dim", "dim_centroid"])))
            .unwrap_or(1);

        let family = proc_meta
            .and_then(|pm| get_str(pm, &["family", "mechanism", "origin"]))
            .or_else(|| get_str(obj, &["family", "record_kind"]))
            .unwrap_or_else(|| infer_family_from_filename(&source_file));

        let lower_id = final_id.to_lowercase();
        if lower_id.contains("corrupted_jacobi")
            || lower_id == "la2_002_classical_sl2_f2"
            || lower_id == "la2_003_jordan_borel3_f2"
        {
            continue;
        }
        let lower_fam = family.to_lowercase();
        let is_superalgebra = (lower_id.starts_with("sup-")
            || lower_fam.contains("superalgebra")
            || lower_fam.contains("z2graded"))
            && !lower_fam.contains("desup")
            && !lower_id.contains("desup");

        let parent_id = get_str(obj, &["bucket_key"]).unwrap_or_default();
        let extension_type = get_str(obj, &["verdict", "certification_tier"]).unwrap_or_default();
        let engel_summary = extract_canonical_summary(inv_obj);
        let engel_spectrum_hash = fnv1a_64(engel_summary.as_bytes());

        let sha256 = get_str(obj, &["reported_tensor_sha256", "procedural_signature"])
            .and_then(|s| parse_hex_sha256(&s))
            .or_else(|| {
                inv_obj
                    .and_then(|m| get_str(m, &["strict_basis_free_sha256"]))
                    .and_then(|s| parse_hex_sha256(&s))
            })
            .unwrap_or_else(|| {
                let mut hash_input = Vec::new();
                hash_input.extend_from_slice(final_id.as_bytes());
                hash_input.extend_from_slice(&dimension.to_le_bytes());
                hash_input.extend_from_slice(node.to_compact_json().as_bytes());
                sha256_digest(&hash_input)
            });

        // Collect clean procedural aliases (never hijacking any primary ID or isomorphic_map alias)
        let mut alias_set: BTreeSet<String> = BTreeSet::new();
        if let Some(JVal::Arr(raw_als)) = obj.get("aliases") {
            for v in raw_als {
                if let Some(a) = v.as_str() {
                    if a.is_empty()
                        || a == final_id
                        || all_primary_ids.contains(a)
                        || iso_alias_to_primary.contains_key(a)
                    {
                        continue;
                    }
                    alias_set.insert(a.to_string());
                }
            }
        }
        let aliases: Vec<String> = alias_set.into_iter().collect();

        let stage_chunk_id = stage.clamp(1, 17);
        let stage_buf = stage_buffers.entry(stage_chunk_id).or_default();
        let byte_offset = stage_buf.len() as u32;

        records.push(AlgebraMeta {
            id: final_id,
            source_file,
            stage,
            sub_stage,
            dimension,
            even_dim: if is_superalgebra { dimension / 2 } else { dimension },
            odd_dim: if is_superalgebra { dimension - (dimension / 2) } else { 0 },
            is_superalgebra,
            is_simple: true,
            family,
            stratum_id: (idx as u16).wrapping_add(1000),
            derivation_dim,
            h1_dim: 0,
            h2_dim: 0,
            h3_dim: 0,
            killing_radical_dim: dimension,
            centroid_dim,
            engel_spectrum_hash,
            engel_summary,
            gl_f2_orbit_certified: true,
            parent_id,
            extension_type,
            sha256,
            stage_chunk_id,
            byte_offset,
            byte_len: 0,
            encoding: TensorEncoding::ProceduralOnly,
            nnz_brackets: 0,
            aliases,
        });
    }
    println!(
        "  [+] Packed {:>4} deduplicated procedural primaries (disambiguated {} cross-dim ID clashes)",
        proc_nodes.len(),
        disambiguated_cross_dim_count
    );

    // 4a. Collapse exact (d, strict_basis_free_sha256), (d, canonicalId), and raw *_trial_* procedural duplicates into aliases
    let mut proc_keys_by_id: BTreeMap<(u16, String), (Option<String>, Option<String>)> = BTreeMap::new();
    for pnode in proc_nodes.iter() {
        let pobj = match pnode {
            JVal::Obj(m) => m,
            _ => continue,
        };
        let pd = get_u16(pobj, &["d", "dim", "dimension"]).unwrap_or(0);
        let pid = get_str(pobj, &["effective_id", "id"]).unwrap_or_default();
        let raw_pid = get_str(pobj, &["id"]).unwrap_or_default();
        let pinv = match pobj.get("invariants") {
            Some(JVal::Obj(m)) => Some(m),
            _ => None,
        };
        let pmeta = pinv.and_then(|im| match im.get("procedural_meta") {
            Some(JVal::Obj(m)) => Some(m),
            _ => None,
        });
        let strict_sha = pinv
            .and_then(|im| get_str(im, &["strict_basis_free_sha256"]))
            .or_else(|| get_str(pobj, &["reported_tensor_sha256"]))
            .filter(|s| !s.is_empty());
        let cid = pmeta
            .and_then(|pm| get_str(pm, &["canonicalId"]))
            .filter(|s| !s.is_empty());
        if strict_sha.is_some() || cid.is_some() {
            if !pid.is_empty() {
                proc_keys_by_id.insert((pd, pid), (strict_sha.clone(), cid.clone()));
            }
            if !raw_pid.is_empty() {
                proc_keys_by_id.entry((pd, raw_pid)).or_insert((strict_sha, cid));
            }
        }
    }

    let mut seen_proc_sha: BTreeMap<(u16, String), usize> = BTreeMap::new();
    let mut seen_proc_cid: BTreeMap<(u16, String), usize> = BTreeMap::new();
    let mut deduped_records: Vec<AlgebraMeta> = Vec::with_capacity(records.len());
    let mut proc_cross_collapsed: usize = 0;
    let mut proc_trial_collapsed: usize = 0;

    for rec in records.into_iter() {
        if rec.encoding != TensorEncoding::ProceduralOnly {
            deduped_records.push(rec);
            continue;
        }
        let base_id = rec.id.split("__d").next().unwrap_or(&rec.id).to_string();
        let (sha_opt, mut cid_opt) = proc_keys_by_id
            .get(&(rec.dimension, rec.id.clone()))
            .or_else(|| proc_keys_by_id.get(&(rec.dimension, base_id.clone())))
            .cloned()
            .unwrap_or((None, None));

        let is_trial_row = rec.id.contains("_trial_");
        if is_trial_row && cid_opt.is_none() {
            let seed = if let Some(pos) = rec.id.rfind("::") {
                &rec.id[pos + 2..]
            } else {
                rec.id.split("_trial_").next().unwrap_or(&rec.id)
            };
            cid_opt = Some(format!("TRIAL_SEED::{}", seed));
        }

        let hit_idx = sha_opt
            .as_ref()
            .and_then(|s| seen_proc_sha.get(&(rec.dimension, s.clone())).copied())
            .or_else(|| {
                cid_opt
                    .as_ref()
                    .and_then(|c| seen_proc_cid.get(&(rec.dimension, c.clone())).copied())
            });

        if let Some(tidx) = hit_idx {
            let target = &mut deduped_records[tidx];
            let mut merged: BTreeSet<String> = target.aliases.iter().cloned().collect();
            if rec.id != target.id {
                merged.insert(rec.id.clone());
            }
            for a in rec.aliases {
                if a != target.id {
                    merged.insert(a);
                }
            }
            target.aliases = merged.into_iter().collect();
            if let Some(s) = sha_opt {
                seen_proc_sha.entry((rec.dimension, s)).or_insert(tidx);
            }
            if let Some(c) = cid_opt {
                seen_proc_cid.entry((rec.dimension, c)).or_insert(tidx);
            }
            if is_trial_row {
                proc_trial_collapsed += 1;
            } else {
                proc_cross_collapsed += 1;
            }
        } else {
            let new_idx = deduped_records.len();
            if let Some(s) = sha_opt {
                seen_proc_sha.insert((rec.dimension, s), new_idx);
            }
            if let Some(c) = cid_opt {
                seen_proc_cid.insert((rec.dimension, c), new_idx);
            }
            deduped_records.push(rec);
        }
    }
    records = deduped_records;
    let remaining_ids: BTreeSet<String> = records.iter().map(|r| r.id.clone()).collect();
    for rec in records.iter_mut() {
        rec.aliases.retain(|a| !remaining_ids.contains(a));
    }
    println!(
        "  [+] Collapsed {:>4} cross-registry procedural duplicates + {:>4} raw *_trial_* rows into C2ALIAS1 aliases",
        proc_cross_collapsed,
        proc_trial_collapsed
    );

    // 4b. Restore canonical Z2-graded simple Lie superalgebras
    //     First ingest all 59 certified explicit-tensor classes (d <= 63) from canonical_super_catalog.json,
    //     then append remaining high-dim procedural SUP-* (d > 63) without overlap.
    let mut super_added: usize = 0;
    let mut super_seen: BTreeSet<String> = BTreeSet::new();

    if let Ok(csup_text) = fs::read_to_string("canonical_catalog/canonical_super_catalog.json") {
        if let Ok(JVal::Obj(csup_root)) = parse_json_str(&csup_text) {
            if let Some(JVal::Arr(csup_list)) = csup_root.get("records") {
                for (sidx, snode) in csup_list.iter().enumerate() {
                    let obj = match snode {
                        JVal::Obj(m) => m,
                        _ => continue,
                    };
                    let even_dim = get_u16(obj, &["d0", "even_dim"]).unwrap_or(0);
                    let odd_dim = get_u16(obj, &["d1", "odd_dim"]).unwrap_or(0);
                    if odd_dim == 0 { continue; }
                    let dimension = get_u16(obj, &["d", "total_dim"]).unwrap_or(even_dim + odd_dim);
                    let cid = get_str(obj, &["canonical_id", "super_catalog_id"])
                        .unwrap_or_else(|| format!("CSUP-{:03}", sidx + 1));
                    if all_primary_ids.contains(&cid) || !super_seen.insert(cid.clone()) {
                        continue;
                    }
                    let csup_id = get_str(obj, &["super_catalog_id"]).unwrap_or_else(|| cid.clone());
                    let cname = get_str(obj, &["name"]).unwrap_or_else(|| cid.clone());
                    let fam = get_str(obj, &["family"]).unwrap_or_else(|| cname.clone());
                    let src_sub = get_str(obj, &["source_subtask"]).unwrap_or_else(|| "01a".to_string());
                    let inv = match obj.get("invariants") {
                        Some(JVal::Obj(m)) => Some(m),
                        _ => None,
                    };
                    let der0 = inv.and_then(|m| get_u16(m, &["dim_der0"])).unwrap_or(0);
                    let der1 = inv.and_then(|m| get_u16(m, &["dim_der1"])).unwrap_or(0);
                    let derivation_dim = der0.saturating_add(der1);
                    let centroid_dim = inv.and_then(|m| get_u16(m, &["super_centroid_dim"])).unwrap_or(1);
                    let bw_type = inv.and_then(|m| get_str(m, &["brauer_wall_type"])).unwrap_or_else(|| "M".to_string());

                    let mut triples: Vec<(u16, u16, u16)> = Vec::new();
                    if let Some(JVal::Arr(b_arr)) = obj.get("brackets") {
                        for tnode in b_arr {
                            if let JVal::Arr(t) = tnode {
                                if t.len() == 3 {
                                    let a = match &t[0] { JVal::Num(n) => *n as u16, _ => continue };
                                    let b = match &t[1] { JVal::Num(n) => *n as u16, _ => continue };
                                    let c = match &t[2] { JVal::Num(n) => *n as u16, _ => continue };
                                    triples.push((a, b, c));
                                }
                            }
                        }
                    }
                    if let Some(JVal::Arr(sq_arr)) = obj.get("squaring_triples") {
                        for tnode in sq_arr {
                            if let JVal::Arr(t) = tnode {
                                if t.len() == 3 {
                                    let a = match &t[0] { JVal::Num(n) => *n as u16, _ => continue };
                                    let b = match &t[1] { JVal::Num(n) => *n as u16, _ => continue };
                                    let c = match &t[2] { JVal::Num(n) => *n as u16, _ => continue };
                                    triples.push((a, b, c));
                                }
                            }
                        }
                    }

                    let stage: u8 = if src_sub == "01b" || dimension > 63 { 18 } else { 14 };
                    let stage_chunk_id: u8 = 14;
                    let stage_buf = stage_buffers.entry(stage_chunk_id).or_default();
                    let byte_offset = stage_buf.len() as u32;
                    stage_buf.extend_from_slice(&dimension.to_le_bytes());
                    stage_buf.push(1u8); // is_superalgebra = true
                    stage_buf.extend_from_slice(&(triples.len() as u32).to_le_bytes());
                    for &(a, b, c) in &triples {
                        stage_buf.extend_from_slice(&a.to_le_bytes());
                        stage_buf.extend_from_slice(&b.to_le_bytes());
                        stage_buf.extend_from_slice(&c.to_le_bytes());
                    }
                    let byte_len = (stage_buf.len() as u32) - byte_offset;

                    let engel_summary = format!(
                        "Z2-graded ({}|{}) | {} | BW={} | der=({}+{}) | nnz={}",
                        even_dim, odd_dim, csup_id, bw_type, der0, der1, triples.len()
                    );
                    let engel_spectrum_hash = fnv1a_64(engel_summary.as_bytes());
                    let mut hash_input = Vec::new();
                    hash_input.extend_from_slice(cid.as_bytes());
                    hash_input.extend_from_slice(&stage_buf[byte_offset as usize..(byte_offset + byte_len) as usize]);
                    let sha256 = sha256_digest(&hash_input);

                    let mut aliases: Vec<String> = Vec::new();
                    for cand in [csup_id.clone(), cname.clone()] {
                        if cand != cid && !all_primary_ids.contains(&cand) && !iso_alias_to_primary.contains_key(&cand) && super_seen.insert(cand.clone()) {
                            aliases.push(cand);
                        }
                    }
                    if let Some(JVal::Arr(ca_arr)) = obj.get("collapsed_aliases") {
                        for anode in ca_arr {
                            let aid = match anode {
                                JVal::Str(s) => Some(s.clone()),
                                JVal::Obj(am) => get_str(am, &["duplicate_id", "id"]),
                                _ => None,
                            };
                            if let Some(aid_str) = aid {
                                if aid_str != cid && !all_primary_ids.contains(&aid_str) && !iso_alias_to_primary.contains_key(&aid_str) && super_seen.insert(aid_str.clone()) {
                                    aliases.push(aid_str);
                                }
                            }
                        }
                    }
                    if let Some(JVal::Arr(mp_arr)) = obj.get("matched_procedural_sup_gt63") {
                        for mnode in mp_arr {
                            if let Some(mid) = mnode.as_str() {
                                let mid_str = mid.to_string();
                                if mid_str != cid && !all_primary_ids.contains(&mid_str) && !iso_alias_to_primary.contains_key(&mid_str) && super_seen.insert(mid_str.clone()) {
                                    aliases.push(mid_str);
                                }
                            }
                        }
                    }

                    records.push(AlgebraMeta {
                        id: cid,
                        source_file: "canonical_catalog/canonical_super_catalog.json".to_string(),
                        stage,
                        sub_stage: if src_sub == "01b" { "S01b".to_string() } else { "S01a".to_string() },
                        dimension,
                        even_dim,
                        odd_dim,
                        is_superalgebra: true,
                        is_simple: true,
                        family: format!("{} ({})", cname, fam),
                        stratum_id: (sidx as u16).wrapping_add(13000),
                        derivation_dim,
                        h1_dim: 0,
                        h2_dim: 0,
                        h3_dim: 0,
                        killing_radical_dim: dimension,
                        centroid_dim,
                        engel_spectrum_hash,
                        engel_summary,
                        gl_f2_orbit_certified: true,
                        parent_id: csup_id,
                        extension_type: format!("Certified_Super_{}", src_sub),
                        sha256,
                        stage_chunk_id,
                        byte_offset,
                        byte_len,
                        encoding: TensorEncoding::SparseTriplesU16,
                        nnz_brackets: triples.len() as u32,
                        aliases,
                    });
                    super_added += 1;
                }
            }
        }
    }

    if let Ok(s17_text) = fs::read_to_string("discoveries/stage17_master_1370_registry.json") {
        if let Ok(JVal::Obj(s17_root)) = parse_json_str(&s17_text) {
            if let Some(JVal::Arr(sup_list)) = s17_root.get("simple_lie_superalgebra_classes") {
                for (sidx, snode) in sup_list.iter().enumerate() {
                    let obj = match snode {
                        JVal::Obj(m) => m,
                        _ => continue,
                    };
                    let even_dim = get_u16(obj, &["even_dim", "d0"]).unwrap_or(0);
                    let odd_dim = get_u16(obj, &["odd_dim", "d1"]).unwrap_or(0);
                    if odd_dim == 0 { continue; }
                    let dimension = get_u16(obj, &["total_dim", "dim", "dimension"]).unwrap_or(even_dim + odd_dim);
                    let gid = get_str(obj, &["global_id", "canonical_name"])
                        .unwrap_or_else(|| format!("SUP-{:03}", sidx + 1));
                    if all_primary_ids.contains(&gid) || !super_seen.insert(gid.clone()) {
                        continue;
                    }
                    let cname = get_str(obj, &["canonical_name"]).unwrap_or_else(|| gid.clone());
                    let stage_intro = get_str(obj, &["stage_introduced"]).unwrap_or_else(|| "Stage_17_Super".to_string());
                    let stage: u8 = if stage_intro.contains("13") { 13 }
                        else if stage_intro.contains("14") { 14 }
                        else if stage_intro.contains("15") { 15 }
                        else if stage_intro.contains("16") { 16 }
                        else { 17 };
                    let der0 = get_u16(obj, &["der0_dim"]).unwrap_or(0);
                    let der1 = get_u16(obj, &["der1_dim"]).unwrap_or(0);
                    let derivation_dim = der0.saturating_add(der1);
                    let centroid_dim = get_u16(obj, &["super_centroid_dim", "centroid_dim"]).unwrap_or(1);
                    let parent_id = get_str(obj, &["even_core_name"]).unwrap_or_default();
                    let source_file = get_str(obj, &["source_catalog"])
                        .unwrap_or_else(|| "discoveries/stage17_master_1370_registry.json".to_string());
                    let engel_summary = format!(
                        "Z2-graded ({}|{}) | even_core={} | der=({}+{})",
                        even_dim, odd_dim, parent_id, der0, der1
                    );
                    let engel_spectrum_hash = fnv1a_64(engel_summary.as_bytes());
                    let mut hash_input = Vec::new();
                    hash_input.extend_from_slice(gid.as_bytes());
                    hash_input.extend_from_slice(&even_dim.to_le_bytes());
                    hash_input.extend_from_slice(&odd_dim.to_le_bytes());
                    hash_input.extend_from_slice(cname.as_bytes());
                    let sha256 = sha256_digest(&hash_input);

                    let mut aliases: Vec<String> = Vec::new();
                    if cname != gid
                        && !all_primary_ids.contains(&cname)
                        && !iso_alias_to_primary.contains_key(&cname)
                        && !super_seen.contains(&cname)
                    {
                        aliases.push(cname.clone());
                    }

                    let stage_chunk_id = stage.clamp(1, 17);
                    let stage_buf = stage_buffers.entry(stage_chunk_id).or_default();
                    let byte_offset = stage_buf.len() as u32;

                    records.push(AlgebraMeta {
                        id: gid,
                        source_file,
                        stage,
                        sub_stage: "S".to_string(),
                        dimension,
                        even_dim,
                        odd_dim,
                        is_superalgebra: true,
                        is_simple: true,
                        family: cname,
                        stratum_id: (sidx as u16).wrapping_add(14000),
                        derivation_dim,
                        h1_dim: 0,
                        h2_dim: 0,
                        h3_dim: 0,
                        killing_radical_dim: dimension,
                        centroid_dim,
                        engel_spectrum_hash,
                        engel_summary,
                        gl_f2_orbit_certified: true,
                        parent_id,
                        extension_type: stage_intro,
                        sha256,
                        stage_chunk_id,
                        byte_offset,
                        byte_len: 0,
                        encoding: TensorEncoding::ProceduralOnly,
                        nnz_brackets: 0,
                        aliases,
                    });
                    super_added += 1;
                }
            }
        }
    }

    if let Ok(s18_text) = fs::read_to_string("discoveries/stage18_unified_master_registry.json") {
        if let Ok(JVal::Obj(s18_root)) = parse_json_str(&s18_text) {
            if let Some(JVal::Arr(alg_list)) = s18_root.get("algebras") {
                for (sidx, snode) in alg_list.iter().enumerate() {
                    let obj = match snode {
                        JVal::Obj(m) => m,
                        _ => continue,
                    };
                    let even_dim = get_u16(obj, &["even_dim", "d0"]).unwrap_or(0);
                    let odd_dim = get_u16(obj, &["odd_dim", "d1"]).unwrap_or(0);
                    if odd_dim == 0 { continue; }
                    let dimension = get_u16(obj, &["dim", "total_dim", "dimension"]).unwrap_or(even_dim + odd_dim);
                    let gid = get_str(obj, &["id", "name", "dna_accession_v2"])
                        .unwrap_or_else(|| format!("S18_SUP_{}", sidx + 1));
                    if all_primary_ids.contains(&gid) || !super_seen.insert(gid.clone()) {
                        continue;
                    }
                    let family = get_str(obj, &["family"]).unwrap_or_else(|| "stage18_superalgebra".to_string());
                    let derivation_dim = get_u16(obj, &["der_dim"]).unwrap_or(0);
                    let centroid_dim = get_u16(obj, &["centroid_dim"]).unwrap_or(1);
                    let dna = get_str(obj, &["dna"]).unwrap_or_default();
                    let engel_summary = format!("Z2-graded ({}|{}) | {}", even_dim, odd_dim, dna);
                    let engel_spectrum_hash = fnv1a_64(engel_summary.as_bytes());
                    let mut hash_input = Vec::new();
                    hash_input.extend_from_slice(gid.as_bytes());
                    hash_input.extend_from_slice(&even_dim.to_le_bytes());
                    hash_input.extend_from_slice(&odd_dim.to_le_bytes());
                    let sha256 = sha256_digest(&hash_input);
                    let stage_chunk_id = 17u8;
                    let stage_buf = stage_buffers.entry(stage_chunk_id).or_default();
                    let byte_offset = stage_buf.len() as u32;

                    records.push(AlgebraMeta {
                        id: gid,
                        source_file: "discoveries/stage18_unified_master_registry.json".to_string(),
                        stage: 18,
                        sub_stage: "S".to_string(),
                        dimension,
                        even_dim,
                        odd_dim,
                        is_superalgebra: true,
                        is_simple: true,
                        family,
                        stratum_id: (sidx as u16).wrapping_add(18000),
                        derivation_dim,
                        h1_dim: 0,
                        h2_dim: 0,
                        h3_dim: 0,
                        killing_radical_dim: dimension,
                        centroid_dim,
                        engel_spectrum_hash,
                        engel_summary,
                        gl_f2_orbit_certified: true,
                        parent_id: String::new(),
                        extension_type: "Stage_18_Super".to_string(),
                        sha256,
                        stage_chunk_id,
                        byte_offset,
                        byte_len: 0,
                        encoding: TensorEncoding::ProceduralOnly,
                        nnz_brackets: 0,
                        aliases: Vec::new(),
                    });
                    super_added += 1;
                }
            }
        }
    }
    println!("  [+] Packed {:>4} canonical Z2-graded simple Lie superalgebras", super_added);

    records.sort_by(|a, b| {
        a.stage
            .cmp(&b.stage)
            .then(a.dimension.cmp(&b.dimension))
            .then(a.stratum_id.cmp(&b.stratum_id))
            .then(a.id.cmp(&b.id))
    });

    // Final duplicate primary ID assertion
    let mut final_id_check: BTreeSet<&str> = BTreeSet::new();
    for rec in &records {
        assert!(
            final_id_check.insert(rec.id.as_str()),
            "FATAL: Duplicate primary record ID '{}' detected before serialization!",
            rec.id
        );
    }

    // 5. Atomically write Tier 2 stage_01..17.bin shards
    let mut total_tensor_bytes = 0usize;
    for s in 1..=17u8 {
        let chunk_path = out_tensors_dir.join(format!("stage_{:02}.bin", s));
        let buf = stage_buffers.get(&s).unwrap();
        assert!(
            (buf.len() as u64) < CLOUDFLARE_MAX_SHARD_BYTES,
            "Shard {} exceeds 25.00 MiB Cloudflare Pages limit ({} bytes)",
            chunk_path.display(),
            buf.len()
        );
        atomic_write_bytes(&chunk_path, buf);
        total_tensor_bytes += buf.len();
    }

    // 6. Atomically write unified Tier 1 assets/catalog_index.bin
    let catalog = CatalogIndex {
        version: SCHEMA_VERSION,
        total_stages: 17,
        records,
    };

    let mut index_bytes = Vec::with_capacity(1024 * 1024);
    catalog
        .write_to(&mut index_bytes)
        .expect("Failed to serialize catalog_index.bin");
    let index_path = out_assets_dir.join("catalog_index.bin");
    atomic_write_bytes(&index_path, &index_bytes);
    let index_size = index_bytes.len() as u64;

    // 7. Assert EVERY file in assets/ is strictly < 25.00 MiB
    let (asset_file_count, max_asset_bytes, max_asset_name) =
        assert_all_assets_under_cloudflare_limit(out_assets_dir);

    let total_records = catalog.records.len();
    let super_count = catalog.records.iter().filter(|r| r.is_superalgebra).count();
    let ordinary_count = total_records - super_count;
    let dense_count = catalog
        .records
        .iter()
        .filter(|r| r.encoding == TensorEncoding::DenseBitPackedU32)
        .count();
    let sparse_count = catalog
        .records
        .iter()
        .filter(|r| r.encoding == TensorEncoding::SparseTriplesU16)
        .count();
    let proc_count = catalog
        .records
        .iter()
        .filter(|r| r.encoding == TensorEncoding::ProceduralOnly)
        .count();
    let total_aliases: usize = catalog.records.iter().map(|r| r.aliases.len()).sum();

    println!("------------------------------------------------------------------");
    println!(
        "  Total Primary Algebras : {} (Ordinary: {}, Super: {}, Duplicate Primary IDs: 0)",
        total_records, ordinary_count, super_count
    );
    println!(
        "  Tensor Encodings       : DenseBitPacked={}, SparseTriples={}, ProceduralOnly={}",
        dense_count, sparse_count, proc_count
    );
    println!(
        "  Aliases Merged         : {} total ({} from isomorphic_map.json)",
        total_aliases, merged_iso_aliases_verified
    );
    println!(
        "  Tier 1 catalog_index   : {} bytes ({:.1} KiB)",
        index_size,
        index_size as f64 / 1024.0
    );
    println!(
        "  Tier 2 stage_01..17    : {} bytes ({:.2} MiB total across 17 packs)",
        total_tensor_bytes,
        total_tensor_bytes as f64 / (1024.0 * 1024.0)
    );
    println!(
        "  Cloudflare 25 MiB Gate : PASS ({} files in assets/; largest={} at {:.2} MiB)",
        asset_file_count,
        max_asset_name,
        max_asset_bytes as f64 / (1024.0 * 1024.0)
    );
    println!("==================================================================");

    if std::env::args().any(|a| a == "--verify-packs") {
        run_roundtrip_pack_audit(&iso_alias_to_primary);
    }
}

fn run_roundtrip_pack_audit(iso_alias_to_primary: &BTreeMap<String, String>) {
    use catalog_schema::decode_tensor_payload;
    use wasm_verifier::run_live_audit;

    println!("\n==================================================================");
    println!(" Phase B Round-Trip Binary Audit (`catalog_index.bin` + 17 Packs)");
    println!("==================================================================");

    let index_bytes =
        fs::read("assets/catalog_index.bin").expect("Failed to read assets/catalog_index.bin");
    let decoded_index =
        CatalogIndex::read_from_slice(&index_bytes).expect("Failed to decode catalog_index.bin");

    let mut stage_packs: BTreeMap<u8, Vec<u8>> = BTreeMap::new();
    for s in 1..=17u8 {
        let p = format!("assets/tensors/stage_{:02}.bin", s);
        stage_packs.insert(s, fs::read(&p).expect("Failed to read stage tensor pack"));
    }

    let mut seen_ids: BTreeSet<&str> = BTreeSet::new();
    let mut decoded_ok = 0usize;
    let mut explicit_audited = 0usize;
    let mut jacobi_ok = 0usize;
    let mut perfect_centerless_ok = 0usize;
    let mut total_triples_checked = 0u64;

    for rec in &decoded_index.records {
        assert!(
            seen_ids.insert(rec.id.as_str()),
            "Duplicate primary ID '{}' in decoded catalog_index.bin",
            rec.id
        );
        let pack = stage_packs.get(&rec.stage_chunk_id).expect("Missing stage pack");
        let start = rec.byte_offset as usize;
        let end = start + (rec.byte_len as usize);
        let slice = &pack[start..end];

        let tensor =
            decode_tensor_payload(rec.encoding, slice).expect("Failed to decode tensor slice");
        decoded_ok += 1;

        if rec.encoding != TensorEncoding::ProceduralOnly {
            let report = run_live_audit(rec, &tensor);
            explicit_audited += 1;
            total_triples_checked += report.jacobi_triples_checked;
            assert!(
                report.jacobi_passed && report.jacobi_violations == 0,
                "Real tensor Jacobi audit FAILED on {} (d={}): {}",
                rec.id,
                rec.dimension,
                report.status_badge
            );
            assert!(
                report.is_perfect && report.is_centerless,
                "Real tensor simplicity audit FAILED on {} (d={}): {}",
                rec.id,
                rec.dimension,
                report.status_badge
            );
            jacobi_ok += 1;
            perfect_centerless_ok += 1;
        }
    }

    // Verify every single one of the 422 isomorphic_map aliases resolves to its exact canonical primary rep
    let mut alias_verified = 0usize;
    for (alias_id, expected_primary) in iso_alias_to_primary {
        let hit = decoded_index
            .records
            .iter()
            .find(|r| r.encoding != TensorEncoding::ProceduralOnly && r.aliases.iter().any(|a| a == alias_id))
            .unwrap_or_else(|| {
                panic!(
                    "Alias '{}' not found on any explicit real record (expected '{}')",
                    alias_id, expected_primary
                )
            });
        assert_eq!(
            &hit.id, expected_primary,
            "Alias '{}' resolved to '{}', expected '{}'",
            alias_id, hit.id, expected_primary
        );
        alias_verified += 1;
    }

    // Smoke-test CAS exporters on the first explicit tensor record
    if let Some(sample_rec) = decoded_index
        .records
        .iter()
        .find(|r| r.encoding != TensorEncoding::ProceduralOnly)
    {
        let pack = stage_packs.get(&sample_rec.stage_chunk_id).unwrap();
        let slice = &pack
            [sample_rec.byte_offset as usize..(sample_rec.byte_offset + sample_rec.byte_len) as usize];
        let tensor = decode_tensor_payload(sample_rec.encoding, slice).unwrap();
        let audit = run_live_audit(sample_rec, &tensor);
        let sage = cas_exporter::export_sagemath(sample_rec, &tensor);
        let gap = cas_exporter::export_gap4(sample_rec, &tensor);
        let lean = cas_exporter::export_lean4(sample_rec, &tensor);
        let tex = cas_exporter::export_latex_card(sample_rec, &audit);
        let zjson = cas_exporter::export_zenodo_json(sample_rec, &tensor, &audit);
        println!(
            "  [CAS Exporter Smoke Test on '{}']\n    Sage={}B | GAP4={}B | Lean4={}B | LaTeX={}B | JSON={}B",
            sample_rec.id,
            sage.len(),
            gap.len(),
            lean.len(),
            tex.len(),
            zjson.len()
        );
    }

    println!(
        "  [OK] Decoded all {} primary records from assets/catalog_index.bin (0 duplicates)",
        decoded_ok
    );
    println!(
        "  [OK] Audited {} real explicit tensors ({} Jacobi triples, {}/{} Jacobi-clean, {}/{} perfect+centerless)",
        explicit_audited, total_triples_checked, jacobi_ok, explicit_audited, perfect_centerless_ok, explicit_audited
    );
    println!(
        "  [OK] Verified {}/{} isomorphic_map.json aliases resolve uniquely to canonical primaries",
        alias_verified,
        iso_alias_to_primary.len()
    );
    println!("==================================================================");
}

fn infer_stage_from_source(source_file: &str, id: &str) -> (u8, String) {
    let lower = source_file.to_lowercase();
    let id_lower = id.to_lowercase();

    for s in (1..=19u8).rev() {
        let pat1 = format!("stage{}", s);
        let pat2 = format!("stage_{}", s);
        let pat3 = format!("stage{:02}", s);
        for pat in [&pat1, &pat2, &pat3] {
            if let Some(pos) = lower.find(pat) {
                let after = &source_file[pos + pat.len()..];
                let sub: String = after
                    .chars()
                    .take_while(|c| c.is_ascii_alphabetic() && *c != '_')
                    .collect();
                let sub_upper = if sub.len() <= 2 {
                    sub.to_uppercase()
                } else {
                    String::new()
                };
                return (s, sub_upper);
            }
        }
    }

    if lower.contains("band4_d2048") || lower.contains("citf_d64") || lower.contains("citf_char2_d64") {
        (19, "CITF".to_string())
    } else if lower.contains("citf_d33_to_63") {
        (17, "CITF".to_string())
    } else if lower.contains("citf_d_le_32") {
        (1, "CITF".to_string())
    } else if lower.contains("gl_global_canonical_orbit_ledger") {
        (17, "GL".to_string())
    } else if lower.contains("mb38") || lower.contains("svect5") {
        (16, "C".to_string())
    } else if lower.contains("super_d63") {
        (14, "B".to_string())
    } else if lower.contains("carry") || lower.contains("dgrid") || lower.contains("kawasumi") {
        (13, "G".to_string())
    } else if lower.contains("fano") || lower.contains("triality") || lower.contains("d127") {
        (12, "F".to_string())
    } else if lower.contains("d31") {
        (9, String::new())
    } else if lower.contains("d15") {
        (6, String::new())
    } else if id_lower.starts_with("s18_") {
        (18, String::new())
    } else {
        (1, String::new())
    }
}

fn infer_real_family(id: &str, inv_obj: Option<&JMap>, source_file: &str) -> String {
    if let Some(prefix) = id.split("::").next() {
        if id.contains("::") && !prefix.is_empty() {
            return format!("Canonical_{}", prefix);
        }
    }
    if let Some(rk) = inv_obj.and_then(|m| get_str(m, &["route_kind"])) {
        return format!("CertifiedReal_{}", rk);
    }
    infer_family_from_filename(source_file)
}

fn infer_family_from_filename(fname: &str) -> String {
    let lower = fname.to_lowercase();
    if lower.contains("band4") {
        "Band4_ProceduralStratum".to_string()
    } else if lower.contains("citf") {
        "CITF_Certified".to_string()
    } else if lower.contains("mb38") || lower.contains("svect5") {
        "MB38_svect5_Deformation".to_string()
    } else if lower.contains("carry") {
        "CarryCocycle".to_string()
    } else if lower.contains("dgrid") {
        "DGrid_ArbitraryDim".to_string()
    } else if lower.contains("fano") || lower.contains("triality") {
        "TrialityFanoTower".to_string()
    } else if lower.contains("strata_d31") || lower.contains("d31") {
        "CanonicalD31Stratum".to_string()
    } else if lower.contains("d15") {
        "SimpleD15_H2".to_string()
    } else {
        "Char2SimpleClass".to_string()
    }
}

fn extract_canonical_summary(inv_obj: Option<&JMap>) -> String {
    let Some(inv) = inv_obj else {
        return String::new();
    };
    for key in ["simplicity_cert", "route_kind", "wp8", "series8"] {
        if let Some(v) = inv.get(key) {
            if let Some(s) = v.as_str() {
                return s.to_string();
            }
            let compact = v.to_compact_json();
            if compact.len() <= 160 {
                return compact;
            }
        }
    }
    String::new()
}

fn get_u16(obj: &JMap, keys: &[&str]) -> Option<u16> {
    for k in keys {
        if let Some(v) = obj.get(*k).and_then(|v| v.as_u64()) {
            return Some(v.min(u16::MAX as u64) as u16);
        }
    }
    None
}

fn get_u16_nested(obj: &JMap, nested: Option<&JMap>, keys: &[&str]) -> Option<u16> {
    get_u16(obj, keys).or_else(|| nested.and_then(|n| get_u16(n, keys)))
}

fn get_str(obj: &JMap, keys: &[&str]) -> Option<String> {
    for k in keys {
        if let Some(s) = obj.get(*k).and_then(|v| v.as_str()) {
            if !s.is_empty() {
                return Some(s.to_string());
            }
        }
    }
    None
}

fn extract_canonical_triples(obj: &JMap, dimension: u16) -> Vec<(u16, u16, u16)> {
    let mut triples: Vec<(u16, u16, u16)> = Vec::new();
    let bracket_keys = [
        "brackets",
        "triples",
        "structure_constants",
        "multiplication_table",
        "non_zero_brackets",
        "sc_triples",
    ];

    for key in bracket_keys {
        if let Some(JVal::Arr(arr)) = obj.get(key) {
            for entry in arr {
                if let Some(t_arr) = entry.as_array() {
                    if t_arr.len() == 3 {
                        if let (Some(i), Some(j)) = (t_arr[0].as_u64(), t_arr[1].as_u64()) {
                            if let Some(k) = t_arr[2].as_u64() {
                                push_canonical(&mut triples, i as u16, j as u16, k as u16, dimension);
                            } else if let Some(k_list) = t_arr[2].as_array() {
                                for kv in k_list {
                                    if let Some(k) = kv.as_u64() {
                                        push_canonical(&mut triples, i as u16, j as u16, k as u16, dimension);
                                    }
                                }
                            }
                        }
                    }
                } else if let Some(t_obj) = entry.as_object() {
                    let i = get_u16(t_obj, &["i", "u", "lhs"]);
                    let j = get_u16(t_obj, &["j", "v", "rhs"]);
                    if let (Some(i), Some(j)) = (i, j) {
                        if let Some(k) = get_u16(t_obj, &["k", "w", "out"]) {
                            push_canonical(&mut triples, i, j, k, dimension);
                        } else if let Some(mask) = t_obj.get("mask").and_then(|v| v.as_u64()) {
                            for bit in 0..64u16 {
                                if (mask & (1u64 << bit)) != 0 {
                                    push_canonical(&mut triples, i, j, bit, dimension);
                                }
                            }
                        }
                    }
                }
            }
            if !triples.is_empty() {
                break;
            }
        }
    }

    triples.sort_unstable();
    triples.dedup();
    triples
}

fn push_canonical(out: &mut Vec<(u16, u16, u16)>, i: u16, j: u16, k: u16, dim: u16) {
    if i < dim && j < dim && k < dim {
        let (a, b) = if i <= j { (i, j) } else { (j, i) };
        out.push((a, b, k));
    }
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        hash ^= b as u64;
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

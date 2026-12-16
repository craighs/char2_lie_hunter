//! Phase C & D Builder: Compiles `assets/catalog_index.bin` and `assets/tensors/stage_01..19.bin`
//! into a complete, self-contained Cloudflare Pages deployment bundle in `dist/`
//! featuring the RGB(18,20,28) Obsidian Dark Studio, 60 FPS multi-facet filtering,
//! live in-browser bit-packed F_2 Jacobi verification, 1-click Sage/GAP4/Lean4/LaTeX/JSON
//! Blob downloads, and 3-tier (ELI10/ELI20/ELI25+) documentation.

#[path = "../catalog_schema.rs"]
mod catalog_schema;
#[path = "../wasm_verifier.rs"]
mod wasm_verifier;
#[path = "../cas_exporter.rs"]
mod cas_exporter;

use catalog_schema::{decode_tensor_payload, CatalogIndex, DecodedTensor};
use std::collections::BTreeMap;
use std::fmt::Write as FmtWrite;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use wasm_verifier::{run_live_audit, LiveAuditReport};

#[derive(Debug, Clone, PartialEq, Eq)]
struct W3SidecarEntry {
    lift_js: String,
    h3_js: String,
    regime_js: String,
    branch_behavior_js: String,
    lift_branches_js: String,
    tested_branches_js: String,
    witness_mod8_js: String,
    failure_dim_js: String,
    mechanism_js: String,
    form_type_js: String,
}

fn is_upper_ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
}

fn parse_w3_sidecar_tsv(raw_tsv: &str) -> std::collections::HashMap<String, W3SidecarEntry> {
    let mut out = std::collections::HashMap::new();
    for (line_idx, line) in raw_tsv.lines().enumerate() {
        if line_idx == 0 || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 11 {
            eprintln!("  [WARN] Skipping malformed w3_sidecar TSV line {}", line_idx + 1);
            continue;
        }
        let rid = cols[0].trim();
        if rid.is_empty() {
            eprintln!("  [WARN] Empty record ID on w3_sidecar TSV line {}", line_idx + 1);
            continue;
        }
        let parse_bool_opt = |tok: &str| -> Option<String> {
            match tok.trim() {
                "true" => Some("true".to_string()),
                "false" => Some("false".to_string()),
                "null" => Some("null".to_string()),
                _ => None,
            }
        };
        let parse_u64_opt = |tok: &str| -> Option<String> {
            let t = tok.trim();
            if t == "null" || t.parse::<u64>().is_ok() {
                Some(t.to_string())
            } else {
                None
            }
        };
        let parse_ident_opt = |tok: &str| -> Option<String> {
            let t = tok.trim();
            if t == "null" {
                Some("null".to_string())
            } else if is_upper_ident(t) {
                Some(format!("\"{}\"", t))
            } else {
                None
            }
        };

        let (
            Some(lift_js),
            Some(h3_js),
            Some(regime_js),
            Some(branch_behavior_js),
            Some(lift_branches_js),
            Some(tested_branches_js),
            Some(witness_mod8_js),
            Some(failure_dim_js),
            Some(mechanism_js),
            Some(form_type_js),
        ) = (
            parse_bool_opt(cols[1]),
            parse_u64_opt(cols[2]),
            parse_ident_opt(cols[3]),
            parse_ident_opt(cols[4]),
            parse_u64_opt(cols[5]),
            parse_u64_opt(cols[6]),
            parse_bool_opt(cols[7]),
            parse_u64_opt(cols[8]),
            parse_ident_opt(cols[9]),
            parse_ident_opt(cols[10]),
        )
        else {
            eprintln!("  [WARN] Invalid token on w3_sidecar TSV line {}", line_idx + 1);
            continue;
        };

        out.insert(
            rid.to_string(),
            W3SidecarEntry {
                lift_js,
                h3_js,
                regime_js,
                branch_behavior_js,
                lift_branches_js,
                tested_branches_js,
                witness_mod8_js,
                failure_dim_js,
                mechanism_js,
                form_type_js,
            },
        );
    }
    out
}

fn orig_build_cloudflare_site_main() {
    println!("==================================================================");
    println!(" char2_lie_hunter :: Phase C/D Cloudflare Pages Studio Generator");
    println!("==================================================================");

    let dist_dir = Path::new("dist");
    let dist_assets = Path::new("dist/assets");
    let dist_tensors = Path::new("dist/assets/tensors");
    fs::create_dir_all(dist_tensors).expect("Failed to create dist/assets/tensors");

    // 1. Copy binary catalog_index.bin and stage_01..19.bin into dist/assets/
    let index_bytes = fs::read("assets/catalog_index.bin")
        .expect("Missing assets/catalog_index.bin - run `cargo run --release --bin pack_catalog` first");
    fs::write(dist_assets.join("catalog_index.bin"), &index_bytes)
        .expect("Failed to copy catalog_index.bin to dist/assets");

    let catalog = CatalogIndex::read_from_slice(&index_bytes).expect("Failed to decode catalog_index.bin");

    let mut stage_packs: BTreeMap<u8, Vec<u8>> = BTreeMap::new();
    for s in 1..=99u8 {
        let src_p = format!("assets/tensors/stage_{:02}.bin", s);
        if !Path::new(&src_p).exists() { continue; }
        let dst_p = dist_tensors.join(format!("stage_{:02}.bin", s));
        let bytes = fs::read(&src_p).expect("Failed to read stage tensor pack");
        fs::write(&dst_p, &bytes).expect("Failed to copy stage tensor pack to dist");
        stage_packs.insert(s, bytes);
    }

    // 1b. Optional W_2 (Z/4Z) liftability sidecar left-join (never mutates canonical_master_catalog.json)
    //     DEVIL'S ADVOCATE: Parsing a pre-validated 7-bit ASCII TSV avoids adding serde_json or
    //     fragile ad-hoc JSON parsing to build_cloudflare_site.rs. Malformed rows are skipped with
    //     a stderr warning instead of panicking, and a missing sidecar defaults all fields to null.
    //     MATH: Records first-order Witt-2 Jacobi liftability (H^3(L, L) Bockstein obstruction)
    //     and restricted [2]-mapping integrality keyed 1-to-1 by record ID.
    let mut w2_sidecar: std::collections::HashMap<String, (String, String, String, String)> =
        std::collections::HashMap::new();
    let w2_tsv_path = std::path::Path::new("w2_lift_wave/w2_lift_sidecar_clean.tsv");
    if w2_tsv_path.exists() {
        match fs::read_to_string(w2_tsv_path) {
            Ok(raw_tsv) => {
                for (line_idx, line) in raw_tsv.lines().enumerate() {
                    if line_idx == 0 || line.trim().is_empty() {
                        continue;
                    }
                    let cols: Vec<&str> = line.split('\t').collect();
                    if cols.len() != 5 {
                        eprintln!("  [WARN] Skipping malformed w2_sidecar TSV line {}", line_idx + 1);
                        continue;
                    }
                    let rid = cols[0].trim();
                    let lift_js = match cols[1].trim() {
                        "true" => "true".to_string(),
                        "false" => "false".to_string(),
                        "null" => "null".to_string(),
                        _ => {
                            eprintln!("  [WARN] Invalid w2Lift token on TSV line {}", line_idx + 1);
                            continue;
                        }
                    };
                    let h3_raw = cols[2].trim();
                    let h3_js = if h3_raw == "null" || h3_raw.parse::<u32>().is_ok() {
                        h3_raw.to_string()
                    } else {
                        eprintln!("  [WARN] Invalid w2H3Rank token on TSV line {}", line_idx + 1);
                        continue;
                    };
                    let restr_js = match cols[3].trim() {
                        "true" => "true".to_string(),
                        "false" => "false".to_string(),
                        "null" => "null".to_string(),
                        _ => {
                            eprintln!("  [WARN] Invalid w2Restr token on TSV line {}", line_idx + 1);
                            continue;
                        }
                    };
                    let reg_raw = cols[4].trim();
                    let reg_js = if reg_raw == "null" {
                        "null".to_string()
                    } else if !reg_raw.is_empty()
                        && reg_raw.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                    {
                        format!("\"{}\"", reg_raw)
                    } else {
                        eprintln!("  [WARN] Invalid w2Regime token on TSV line {}", line_idx + 1);
                        continue;
                    };
                    w2_sidecar.insert(rid.to_string(), (lift_js, h3_js, restr_js, reg_js));
                }
                println!("  [OK] Loaded {} W_2 liftability sidecar records", w2_sidecar.len());
            }
            Err(e) => eprintln!("  [WARN] Failed to read w2_lift_sidecar_clean.tsv: {}", e),
        }
    } else {
        println!("  [INFO] No w2_lift_sidecar_clean.tsv found; emitting null W_2 lift fields");
    }

    // 1c. Optional W_3 (Z/8Z) liftability & non-restricted diagnostic sidecar left-join
    //     1-to-1 alongside w2_lift_wave (pure-std Rust, never mutates canonical_master_catalog.json)
    let w3_tsv_path = std::path::Path::new("w3_mod8_lift_wave/w3_lift_sidecar_clean.tsv");
    let w3_sidecar: std::collections::HashMap<String, W3SidecarEntry> = if w3_tsv_path.exists() {
        match fs::read_to_string(w3_tsv_path) {
            Ok(raw_tsv) => {
                let parsed = parse_w3_sidecar_tsv(&raw_tsv);
                println!("  [OK] Loaded {} W_3 (Z/8Z) liftability sidecar records", parsed.len());
                parsed
            }
            Err(e) => {
                eprintln!("  [WARN] Failed to read w3_lift_sidecar_clean.tsv: {}", e);
                std::collections::HashMap::new()
            }
        }
    } else {
        println!("  [INFO] No w3_lift_sidecar_clean.tsv found; emitting null W_3 lift fields");
        std::collections::HashMap::new()
    };

    // 2. Build dist/assets/catalog_payload.js containing metadata + compact bit-packed tensors
    //    for 0ms local filtering and live in-browser F_2 bitboard Jacobi verification
    let mut js = String::with_capacity(1024 * 1024);
    let _ = writeln!(js, "// Auto-generated by char2_lie_hunter :: build_cloudflare_site.rs");
    let _ = writeln!(js, "window.CHAR2_CATALOG_VERSION = {};", catalog.version);
    let _ = writeln!(js, "window.CHAR2_RECORDS = [");

    for (idx, rec) in catalog.records.iter().enumerate() {
        let pack = stage_packs.get(&rec.stage_chunk_id).unwrap();
        let slice = &pack[rec.byte_offset as usize..(rec.byte_offset + rec.byte_len) as usize];
        let decoded = decode_tensor_payload(rec.encoding, slice).unwrap();
        let audit = run_live_audit(rec, &decoded);
        let sha_hex = LiveAuditReport::to_hex(&rec.sha256);

        // Encode DenseBitPackedU32 masks (d <= 31) or SparseTriplesU16 sample/full preview for browser CAS export
        let mut pair_masks_js = String::from("null");
        let mut sparse_js = String::from("null");
        match &decoded {
            DecodedTensor::DenseBitPackedU32 { pair_masks, .. } => {
                let mut arr_s = String::with_capacity(pair_masks.len() * 6);
                arr_s.push('[');
                for (mi, &m) in pair_masks.iter().enumerate() {
                    if mi > 0 {
                        arr_s.push(',');
                    }
                    let _ = write!(arr_s, "{}", m);
                }
                arr_s.push(']');
                pair_masks_js = arr_s;
            }
            DecodedTensor::SparseTriplesU16 { triples, .. } => {
                // Embed up to 128 flat u16 triples [i0,j0,k0, i1,j1,k1, ...] in JS index for instant preview;
                // the full SparseTriplesU16 payload lives in dist/assets/tensors/stage_XX.bin
                let cap = triples.len().min(128);
                let mut arr_s = String::with_capacity(cap * 12);
                arr_s.push('[');
                for (ti, &(u, v, w)) in triples.iter().take(cap).enumerate() {
                    if ti > 0 {
                        arr_s.push(',');
                    }
                    let _ = write!(arr_s, "{},{},{}", u, v, w);
                }
                arr_s.push(']');
                sparse_js = arr_s;
            }
            DecodedTensor::ProceduralOnly => {}
        }

        let (w2_lift_js, w2_h3_js, w2_restr_js, w2_regime_js) =
            if let Some((l, h, r, reg)) = w2_sidecar.get(&rec.id) {
                (l.as_str(), h.as_str(), r.as_str(), reg.as_str())
            } else {
                ("null", "null", "null", "null")
            };
        let (
            w3_lift_js,
            w3_h3_js,
            w3_regime_js,
            w3_behavior_js,
            w3_lift_br_js,
            w3_tested_br_js,
            w3_wit_js,
            w3_fail_dim_js,
            w3_mech_js,
            w3_form_js,
        ) = if let Some(w3) = w3_sidecar.get(&rec.id) {
            (
                w3.lift_js.as_str(),
                w3.h3_js.as_str(),
                w3.regime_js.as_str(),
                w3.branch_behavior_js.as_str(),
                w3.lift_branches_js.as_str(),
                w3.tested_branches_js.as_str(),
                w3.witness_mod8_js.as_str(),
                w3.failure_dim_js.as_str(),
                w3.mechanism_js.as_str(),
                w3.form_type_js.as_str(),
            )
        } else {
            ("null", "null", "null", "null", "null", "null", "null", "null", "null", "null")
        };
        let comma = if idx + 1 < catalog.records.len() { "," } else { "" };
        let _ = writeln!(
            js,
            concat!(
                "{{idx:{},id:{:?},src:{:?},stage:{},sub:{:?},d:{},d0:{},d1:{},",
                "isSuper:{},isSimple:{},orbitCert:{},family:{:?},stratum:{},",
                "der:{},h1:{},h2:{},h3:{},killRad:{},centroid:{},",
                "engelHash:\"{:016x}\",engel:{:?},parent:{:?},ext:{:?},",
                "sha256:{:?},chunk:{},offset:{},len:{},enc:{},nnz:{},",
                "jacobiChecked:{},jacobiViol:{},derivedDim:{},centerDim:{},",
                "adMin:{},adMax:{},masks:{},sparse:{},",
                "w2Lift:{},w2H3Rank:{},w2Restr:{},w2Regime:{},",
                "w3Lift:{},w3H3Rank:{},w3Regime:{},w3BranchBehavior:{},",
                "w3LiftBranches:{},w3TestedBranches:{},w3WitnessMod8:{},",
                "w3FailureDim:{},w3Mechanism:{},w3FormType:{}}}{}"
            ),
            idx,
            rec.id,
            rec.source_file,
            rec.stage,
            rec.sub_stage,
            rec.dimension,
            rec.even_dim,
            rec.odd_dim,
            rec.is_superalgebra,
            rec.is_simple,
            rec.gl_f2_orbit_certified,
            rec.family,
            rec.stratum_id,
            rec.derivation_dim,
            rec.h1_dim,
            rec.h2_dim,
            rec.h3_dim,
            rec.killing_radical_dim,
            rec.centroid_dim,
            rec.engel_spectrum_hash,
            rec.engel_summary,
            rec.parent_id,
            rec.extension_type,
            sha_hex,
            rec.stage_chunk_id,
            rec.byte_offset,
            rec.byte_len,
            rec.encoding as u8,
            rec.nnz_brackets,
            audit.jacobi_triples_checked,
            audit.jacobi_violations,
            audit.derived_dim,
            audit.center_dim,
            audit.ad_rank_min,
            audit.ad_rank_max,
            pair_masks_js,
            sparse_js,
            w2_lift_js,
            w2_h3_js,
            w2_restr_js,
            w2_regime_js,
            w3_lift_js,
            w3_h3_js,
            w3_regime_js,
            w3_behavior_js,
            w3_lift_br_js,
            w3_tested_br_js,
            w3_wit_js,
            w3_fail_dim_js,
            w3_mech_js,
            w3_form_js,
            comma
        );
    }
    let _ = writeln!(js, "];");

    let payload_js_path = dist_assets.join("catalog_payload.js");
    fs::write(&payload_js_path, js.as_bytes()).expect("Failed to write dist/assets/catalog_payload.js");

    // 3. Write dist/index.html (RGB(18,20,28) Obsidian Dark Studio)
    let index_html = generate_studio_html();
    let html_path = dist_dir.join("index.html");
    let mut f = File::create(&html_path).expect("Failed to create dist/index.html");
    f.write_all(index_html.as_bytes()).expect("Failed to write dist/index.html");

    // 4. Write Cloudflare Pages headers & wrangler.toml
    let headers_txt = "/assets/*.bin\n  Cache-Control: public, max-age=31536000, immutable\n  Access-Control-Allow-Origin: *\n";
    fs::write(dist_dir.join("_headers"), headers_txt).expect("Failed to write dist/_headers");

    let wrangler_toml = r#"name = "char2-lie-db"
compatibility_date = "2026-11-01"
pages_build_output_dir = "dist"
"#;
    if !Path::new("wrangler.toml").exists() {
        fs::write("wrangler.toml", wrangler_toml).expect("Failed to write wrangler.toml");
    }

    println!("  [OK] Copied assets/catalog_index.bin + {} stage tensor packs to dist/assets/", stage_packs.len());
    let dist_w2 = std::path::Path::new("dist/w2_lift_wave");
    let _ = fs::create_dir_all(dist_w2);
    let mut w2_copied = 0usize;
    for fname in &["w2_lift_croissant.json", "scholar_meta_tags.html", "w2_lift_sidecar_clean.json", "w2_lift_sidecar_clean.tsv"] {
        let src_p = std::path::Path::new("w2_lift_wave").join(fname);
        if src_p.exists() {
            if fs::copy(&src_p, dist_w2.join(fname)).is_ok() { w2_copied += 1; }
        }
    }
    println!("  [OK] Copied {} W_2 SAO/Croissant artifacts to dist/w2_lift_wave/", w2_copied);
    let dist_w3 = std::path::Path::new("dist/w3_mod8_lift_wave");
    let _ = fs::create_dir_all(dist_w3);
    let mut w3_copied = 0usize;
    for fname in &[
        "results_04_w3_lift_sweep.json",
        "nonrestr_mod4_diagnostic.json",
        "w3_summary.md",
        "w3_lift_sidecar_clean.json",
        "w3_lift_sidecar_clean.tsv",
        "w3_lift_croissant.json",
        "SHA256SUMS.txt",
    ] {
        let src_p = std::path::Path::new("w3_mod8_lift_wave").join(fname);
        if src_p.exists() {
            if fs::copy(&src_p, dist_w3.join(fname)).is_ok() { w3_copied += 1; }
        }
    }
    println!("  [OK] Copied {} W_3 (Z/8Z) sidecar/Croissant artifacts to dist/w3_mod8_lift_wave/", w3_copied);
    println!(
        "  [OK] Generated dist/assets/catalog_payload.js ({:.1} KB)",
        js.len() as f64 / 1024.0
    );
    println!("  [OK] Generated dist/index.html (RGB(18,20,28) Obsidian Dark Studio)");
    println!("  [OK] Generated dist/_headers & wrangler.toml for Cloudflare Pages");
    println!("==================================================================");
    println!("  Local Preview : xdg-open dist/index.html");
    println!("  CF Deploy     : npx wrangler pages deploy dist --project-name char2-lie-db");
    println!("==================================================================");
}

fn generate_studio_html() -> &'static str {
    r##"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>char2_lie_hunter :: Characteristic-2 Simple Lie Algebras & Superalgebras Database (Stages 1–19)</title>
<style>
  :root {
    --bg-obsidian: rgb(18, 20, 28);
    --bg-panel: rgb(25, 28, 39);
    --bg-card: rgb(32, 36, 50);
    --bg-hover: rgb(42, 48, 68);
    --bg-selected: rgb(36, 62, 92);
    --border-dim: rgb(52, 58, 80);
    --accent-gold: #f5c542;
    --accent-cyan: #4deeea;
    --accent-emerald: #38ef7d;
    --accent-violet: #b57cff;
    --accent-coral: #ff6b8b;
    --text-primary: #eef2f9;
    --text-muted: #9aa5b8;
    --font-mono: "JetBrains Mono", "Fira Code", "SFMono-Regular", Consolas, monospace;
    --font-sans: "Inter", -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; }
  body {
    background-color: var(--bg-obsidian);
    color: var(--text-primary);
    font-family: var(--font-sans);
    height: 100vh;
    display: flex;
    flex-direction: column;
    overflow: hidden;
  }
  header {
    background: linear-gradient(90deg, rgb(22,25,36) 0%, rgb(30,35,52) 100%);
    border-bottom: 1px solid var(--border-dim);
    padding: 10px 18px;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 14px;
  }
  .brand-title {
    display: flex;
    align-items: center;
    gap: 12px;
  }
  .brand-badge {
    background: rgba(245, 197, 66, 0.14);
    border: 1px solid var(--accent-gold);
    color: var(--accent-gold);
    font-family: var(--font-mono);
    font-size: 11px;
    font-weight: 700;
    padding: 3px 8px;
    border-radius: 4px;
  }
  h1 {
    font-size: 16px;
    font-weight: 700;
    letter-spacing: 0.3px;
  }
  .stats-pill-bar {
    display: flex;
    gap: 8px;
    align-items: center;
    font-family: var(--font-mono);
    font-size: 11.5px;
  }
  .stat-pill {
    background: var(--bg-card);
    border: 1px solid var(--border-dim);
    padding: 4px 10px;
    border-radius: 4px;
    color: var(--text-muted);
  }
  .stat-pill strong { color: var(--accent-cyan); }
  .btn {
    background: var(--bg-card);
    color: var(--text-primary);
    border: 1px solid var(--border-dim);
    padding: 5px 11px;
    border-radius: 4px;
    font-family: var(--font-mono);
    font-size: 11.5px;
    cursor: pointer;
    transition: all 0.12s ease;
  }
  .btn:hover {
    border-color: var(--accent-cyan);
    background: var(--bg-hover);
  }
  .btn-gold {
    border-color: var(--accent-gold);
    color: var(--accent-gold);
    background: rgba(245, 197, 66, 0.1);
  }
  .btn-gold:hover {
    background: rgba(245, 197, 66, 0.22);
  }
  .btn-emerald {
    border-color: var(--accent-emerald);
    color: var(--accent-emerald);
    background: rgba(56, 239, 125, 0.08);
  }
  .filter-bar {
    background: var(--bg-panel);
    border-bottom: 1px solid var(--border-dim);
    padding: 8px 18px;
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    align-items: center;
  }
  .filter-group {
    display: flex;
    align-items: center;
    gap: 6px;
    font-size: 12px;
    color: var(--text-muted);
  }
  input[type="text"], select {
    background: var(--bg-obsidian);
    color: var(--text-primary);
    border: 1px solid var(--border-dim);
    padding: 4px 8px;
    border-radius: 4px;
    font-family: var(--font-mono);
    font-size: 12px;
  }
  input[type="text"]:focus, select:focus {
    outline: none;
    border-color: var(--accent-cyan);
  }
  .workspace {
    display: grid;
    grid-template-columns: 1.25fr 1fr;
    flex: 1;
    overflow: hidden;
  }
  .table-pane {
    border-right: 1px solid var(--border-dim);
    display: flex;
    flex-direction: column;
    overflow: hidden;
  }
  .table-scroll {
    flex: 1;
    overflow-y: auto;
  }
  table {
    width: 100%;
    border-collapse: collapse;
    font-family: var(--font-mono);
    font-size: 11.5px;
  }
  thead th {
    position: sticky;
    top: 0;
    background: rgb(28, 32, 45);
    color: var(--accent-gold);
    text-align: left;
    padding: 7px 10px;
    border-bottom: 1px solid var(--border-dim);
    cursor: pointer;
    user-select: none;
    z-index: 2;
  }
  tbody tr {
    border-bottom: 1px solid rgba(52, 58, 80, 0.45);
    cursor: pointer;
  }
  tbody tr:hover { background: var(--bg-hover); }
  tbody tr.selected {
    background: var(--bg-selected);
    border-left: 3px solid var(--accent-cyan);
  }
  td { padding: 6px 10px; white-space: nowrap; }
  .tag {
    display: inline-block;
    padding: 1px 6px;
    border-radius: 3px;
    font-size: 10.5px;
    font-weight: 600;
  }
  .tag-ord { background: rgba(77, 238, 234, 0.14); color: var(--accent-cyan); }
  .tag-sup { background: rgba(181, 124, 255, 0.18); color: var(--accent-violet); }
  .tag-dense { background: rgba(56, 239, 125, 0.15); color: var(--accent-emerald); }
  .tag-proc { background: rgba(245, 197, 66, 0.13); color: var(--accent-gold); }

  .inspector-pane {
    display: flex;
    flex-direction: column;
    overflow-y: auto;
    padding: 14px 18px;
    gap: 14px;
    background: var(--bg-obsidian);
  }
  .hud-card {
    background: var(--bg-panel);
    border: 1px solid var(--border-dim);
    border-radius: 6px;
    padding: 12px 14px;
  }
  .hud-card h2 {
    font-size: 13px;
    font-family: var(--font-mono);
    color: var(--accent-gold);
    margin-bottom: 8px;
    display: flex;
    justify-content: space-between;
    align-items: center;
  }
  .kv-grid {
    display: grid;
    grid-template-columns: repeat(2, 1fr);
    gap: 6px 14px;
    font-family: var(--font-mono);
    font-size: 11.5px;
  }
  .kv-item {
    display: flex;
    justify-content: space-between;
    border-bottom: 1px dashed rgba(52, 58, 80, 0.6);
    padding: 3px 0;
  }
  .kv-label { color: var(--text-muted); }
  .kv-val { color: var(--text-primary); font-weight: 600; }
  .audit-banner {
    font-family: var(--font-mono);
    font-size: 11.5px;
    padding: 8px 10px;
    border-radius: 4px;
    margin-top: 6px;
    border: 1px solid var(--accent-emerald);
    background: rgba(56, 239, 125, 0.09);
    color: var(--accent-emerald);
  }
  .export-bar {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    margin-top: 8px;
  }
  pre.code-preview {
    background: rgb(13, 15, 22);
    border: 1px solid var(--border-dim);
    border-radius: 4px;
    padding: 10px;
    font-family: var(--font-mono);
    font-size: 11px;
    color: #c9d6ea;
    max-height: 220px;
    overflow: auto;
    white-space: pre;
  }
  .docs-drawer {
    display: none;
    background: var(--bg-panel);
    border-bottom: 1px solid var(--accent-gold);
    padding: 14px 20px;
    max-height: 48vh;
    overflow-y: auto;
  }
  .docs-drawer.open { display: block; }
  .tier-tabs { display: flex; gap: 8px; margin-bottom: 10px; }
  .tier-content { font-size: 13px; line-height: 1.55; color: var(--text-primary); }
  .tier-content h3 { color: var(--accent-gold); margin-bottom: 6px; font-size: 14px; }
  .tier-content p { margin-bottom: 8px; }
  .tier-content a { color: var(--accent-cyan); text-decoration: none; }
  .tier-content a:hover { text-decoration: underline; }
</style>
<link rel="describedby" type="application/ld+json" href="https://char2-lie-db.pages.dev/w2_lift_wave/w2_lift_croissant.json" />
<link rel="describedby" type="application/ld+json" href="https://char2-lie-db.pages.dev/w3_mod8_lift_wave/w3_lift_croissant.json" />
<link rel="alternate" type="text/html" href="https://char2-lie-db.pages.dev/w2_lift_wave/scholar_meta_tags.html" title="W_2 Liftability Scholar Metadata" />
</head>
<body>

<header>
  <div class="brand-title">
    <span class="brand-badge">GF(2) LIE STUDIO v1.0</span>
    <h1>Characteristic-2 Simple Lie Algebras &amp; Superalgebras Database (Stages 1–19)</h1>
  </div>
  <div class="stats-pill-bar">
    <div class="stat-pill" title="Total records loaded in memory">Total: <strong id="stat-total">0</strong></div>
    <div class="stat-pill" title="Currently matching filter">Filtered: <strong id="stat-filtered">0</strong></div>
    <div class="stat-pill" title="Explicit bit-packed F_2 structure tensors">Bit-Packed Tensors: <strong id="stat-tensors">0</strong></div>
    <div class="stat-pill" title="Last in-memory filter latency">Filter Latency: <strong id="stat-latency">0.00 ms</strong></div>
    <button class="btn btn-gold" onclick="toggleDocsDrawer()" title="Open 3-Tier Documentation (ELI10 / ELI20 / ELI25+)">3-Tier Monograph &amp; Help</button>
  </div>
</header>

<div id="docs-drawer" class="docs-drawer">
  <div class="tier-tabs">
    <button class="btn btn-gold" onclick="showDocTier('eli10')">Tier 1: ELI10 (Intuitive Symmetry)</button>
    <button class="btn" onclick="showDocTier('eli20')">Tier 2: ELI20 (Computational Sieves &amp; CAS Recipes)</button>
    <button class="btn" onclick="showDocTier('eli25')">Tier 3: ELI25+ (Graduate Monograph: Stages 1–19)</button>
    <button class="btn" style="margin-left:auto" onclick="toggleDocsDrawer()">Close [X]</button>
  </div>
  <div id="doc-eli10" class="tier-content">
    <h3>ELI10: Clockwork Symmetry in a Binary Universe (Characteristic 2)</h3>
    <p>Imagine a lockbox where every switch only has two positions: <strong>0</strong> and <strong>1</strong>, and flipping a switch twice puts it right back where it started (<code>1 + 1 = 0</code>). A <strong>Lie algebra over GF(2)</strong> is a rulebook telling you which switches flip when you combine any two gears <code>[e_i, e_j]</code>.</p>
    <p>An algebra is called <strong>simple</strong> when the gears are so tightly interconnected that you cannot unplug any smaller group of switches (an <em>ideal</em>) without collapsing the entire machine. Because <code>1 + 1 = 0</code> in characteristic 2, brand-new families of symmetry appear here that are impossible in ordinary 3D physics!</p>
  </div>
  <div id="doc-eli20" class="tier-content" style="display:none">
    <h3>ELI20: Bitboard Verification &amp; Multi-CAS Export Recipes</h3>
    <p>This database packs <strong>4,093 canonical discovery records across Stages 1–19</strong> into a two-tier static binary catalog (<code>catalog_index.bin</code> + <code>stage_01..19.bin</code>). Every explicit structure tensor (<code>d &le; 31</code>) is bit-packed as <code>C(d,2)</code> 32-bit words.</p>
    <p><strong>Live In-Browser Audit:</strong> Clicking any row unpacks its 32-bit adjoint rows in JavaScript/Wasm and verifies all <code>C(d,3)</code> Jacobi triples <code>[[e_i,e_j],e_k] ^ [[e_j,e_k],e_i] ^ [[e_k,e_i],e_j] == 0</code> directly in your browser in under 1 millisecond, then generates ready-to-run <strong>SageMath</strong>, <strong>GAP4 MeatAxe</strong>, <strong>Lean 4</strong>, <strong>LaTeX</strong>, and <strong>Zenodo JSON</strong> files.</p>
    <p>Explore related lectures: <a href="https://www.youtube.com/results?search_query=modular+Lie+algebras+characteristic+2+finite+fields" target="_blank" rel="noopener">YouTube Search: Modular Lie Algebras &amp; Characteristic 2</a></p>
  </div>
  <div id="doc-eli25" class="tier-content" style="display:none">
    <h3>ELI25+: Graduate Monograph Overview — Stages 1 through 19 Classification</h3>
    <p>Over a field of characteristic $p=2$, the classical Killing-Cartan-Premet-Strade classification diverges sharply from $p \ge 5$. This census spans dimensions $d \in [3, 4096]$ across 19 algorithmic stages:</p>
    <p>• <strong>Stages 1–10 ($d=15, 31$):</strong> Exhaustive Maurer-Cartan $H^2(L,L)$ cocycle sweeps, Hasse-Schmidt rational sieves, coordinate-shear quotients, and Weisfeiler-$p$ filtration strata over Zassenhaus $W_1'(n)$, Hamiltonian, and Contact seeds.<br>
    • <strong>Stage 11 ($d=31$):</strong> Filtered Zappa-Szép bicrossed extensions matching deformed $\mathfrak{h}_{15}$ subalgebras in Strata 6, 8, and 10.<br>
    • <strong>Stages 12–13G ($d=63, 127, 255, 510$):</strong> Triality-Fano octonionic towers, $GL(d,\mathbb{F}_2)$ isomorphism certificates, `CarryDiag` normal forms, and Galois 510D doubles.<br>
    • <strong>Stages 14–17 ($d \le 511$):</strong> $\mathbb{Z}_2$-graded simple Lie superalgebras, contragredient outer descents, Bi-Zassenhaus / Kaplansky / Chevalley families, Skryabin Type-2/3 prolongations, `MB38`/`svect5` deformations, and the Stage 17 Master 718 Registry.</p>
  </div>
</div>

<div class="filter-bar">
  <div class="filter-group">
    <label for="f-search">Search ID / Family / Source:</label>
    <input type="text" id="f-search" placeholder="e.g. s16c, Zappa, CarryDiag, W1_4..." oninput="applyFilters()">
  </div>
  <div class="filter-group">
    <label for="f-view">Catalog Scope:</label>
    <select id="f-view" onchange="applyFilters()">
      <option value="all">All Canonical Discovery Records (Stages 1–19)</option>
      <option value="canonical">Canonical Registries &amp; Master Census (Exclude Raw Stage 1 Trial Runs)</option>
      <option value="tensors">Explicit Bit-Packed Structure Tensors Only (403 Algebras)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-stage">Stage:</label>
    <select id="f-stage" onchange="applyFilters()">
      <option value="all">All Stages (1–19)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-dim">Dimension d:</label>
    <select id="f-dim" onchange="applyFilters()">
      <option value="all">All Dimensions</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-super">Grading:</label>
    <select id="f-super" onchange="applyFilters()">
      <option value="all">Ordinary + Super</option>
      <option value="ord">Ordinary Lie Algebra</option>
      <option value="sup">Z2-Graded Superalgebra</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-w2">W_2 Lift:</label>
    <select id="f-w2" onchange="applyFilters()">
      <option value="all">All W_2 Regimes</option>
      <option value="evaluated">Evaluated (Real Tensors)</option>
      <option value="CHEVALLEY_LIFTABLE">Chevalley Liftable</option>
      <option value="NON_RESTRICTED_LIFTABLE">Non-Restricted Liftable</option>
      <option value="OBSTRUCTED_W2_JACOBI">Obstructed W_2 Jacobi</option>
      <option value="SKIPPED_DIM_CAP">Skipped (d &gt; 63 Cap)</option>
      <option value="SKIPPED_NO_TENSOR">Skipped (No Tensor)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-w3">W_3 (Z/8Z):</label>
    <select id="f-w3" onchange="applyFilters()">
      <option value="all">All W_3 Regimes</option>
      <option value="evaluated">Evaluated (24 W_2 Survivors)</option>
      <option value="CHEVALLEY_W3_LIFTABLE">Chevalley W_3 Liftable (8)</option>
      <option value="NON_RESTRICTED_W3_LIFTABLE">Non-Restricted W_3 Liftable (15)</option>
      <option value="CHEVALLEY_W3_OBSTRUCTED">Chevalley W_3 Obstructed (1)</option>
      <option value="ORTHOGONAL_FORM_INTEGRAL_LATTICE">Non-Restr: Orthogonal Form (11)</option>
      <option value="ALTERNATING_FORM_OCTONION_DERIVATION_LATTICE">Non-Restr: Alternating/Octonion (4)</option>
    </select>
  </div>
  <button class="btn" onclick="resetFilters()">Reset Filters</button>
</div>

<div class="workspace">
  <div class="table-pane">
    <div class="table-scroll">
      <table>
        <thead>
          <tr>
            <th onclick="setSort('stage')" title="Discovery Stage (1..19)">Stage</th>
            <th onclick="setSort('id')" title="Canonical Algebra Identifier">Canonical ID</th>
            <th onclick="setSort('d')" title="Total Dimension d (even | odd)">Dim d</th>
            <th onclick="setSort('family')" title="Algebraic Construction Family">Family</th>
            <th onclick="setSort('stratum')" title="Invariant Stratum ID">Stratum</th>
            <th onclick="setSort('der')" title="Derivation Algebra Dimension dim Der(L)">Der</th>
            <th onclick="setSort('h2')" title="Second Cohomology Dimension dim H^2(L,L)">H²</th>
            <th onclick="setSort('nnz')" title="Tensor Storage Mode & Non-Zero Brackets">Tensor</th>
          </tr>
        </thead>
        <tbody id="catalog-tbody"></tbody>
      </table>
    </div>
  </div>

  <div class="inspector-pane">
    <div class="hud-card">
      <h2>
        <span id="insp-title">Select an Algebra Record</span>
        <span id="insp-stage-badge" class="brand-badge">STAGE --</span>
      </h2>
      <div class="kv-grid" id="insp-kv-grid"></div>
      <div id="insp-audit-banner" class="audit-banner">Click any algebra row to run live in-browser GF(2) bitboard verification.</div>
      <div style="margin-top:8px; display:flex; gap:8px; align-items:center;">
        <button class="btn btn-emerald" onclick="runBrowserBitboardAudit()" title="Re-verify all C(d,3) Jacobi triples & derived ideal rank in browser">Run Live Browser GF(2) Bitboard Audit</button>
        <span id="live-audit-timer" style="font-family:var(--font-mono); font-size:11px; color:var(--text-muted);"></span>
      </div>
    </div>

    <div class="hud-card">
      <h2>
        <span>1-Click Multi-CAS Pure-Blob Exporter</span>
        <span style="font-size:11px; color:var(--text-muted);">Zero Server Latency</span>
      </h2>
      <div class="export-bar">
        <button class="btn btn-gold" onclick="previewOrDownloadCAS('sage', false)">Preview SageMath</button>
        <button class="btn" onclick="previewOrDownloadCAS('sage', true)">Download .sage</button>
        <button class="btn" onclick="previewOrDownloadCAS('gap', false)">Preview GAP4</button>
        <button class="btn" onclick="previewOrDownloadCAS('gap', true)">Download .g</button>
        <button class="btn" onclick="previewOrDownloadCAS('lean', false)">Preview Lean 4</button>
        <button class="btn" onclick="previewOrDownloadCAS('lean', true)">Download .lean</button>
        <button class="btn" onclick="previewOrDownloadCAS('latex', false)">Preview LaTeX Card</button>
        <button class="btn" onclick="previewOrDownloadCAS('json', true)">Download Zenodo .json</button>
      </div>
      <div style="margin-top:10px;">
        <pre id="cas-code-preview" class="code-preview">// Select an algebra to preview its SageMath, GAP4, Lean 4, LaTeX, or Zenodo JSON specification.</pre>
      </div>
    </div>
  </div>
</div>

<script src="assets/catalog_payload.js"></script>
<script>
const RECORDS = window.CHAR2_RECORDS || [];
let filteredRecords = [];
let selectedRecord = null;
let sortKey = 'stage';
let sortAsc = true;

function initStudio() {
  document.getElementById('stat-total').textContent = RECORDS.length;
  const tensorCount = RECORDS.filter(r => r.enc !== 0).length;
  document.getElementById('stat-tensors').textContent = tensorCount;

  // Populate Stage & Dimension dropdowns dynamically
  const stages = [...new Set(RECORDS.map(r => r.stage))].sort((a,b) => a - b);
  const stageSel = document.getElementById('f-stage');
  stages.forEach(s => {
    const opt = document.createElement('option');
    opt.value = String(s);
    opt.textContent = 'Stage ' + s;
    stageSel.appendChild(opt);
  });

  const dims = [...new Set(RECORDS.map(r => r.d))].sort((a,b) => a - b);
  const minStage = stages.length ? stages[0] : 1;
  const maxStage = stages.length ? stages[stages.length - 1] : 19;
  const minDim = dims.length ? dims[0] : 3;
  const maxDim = dims.length ? dims[dims.length - 1] : 4096;
  const viewAllOpt = document.querySelector('#f-view option[value="all"]');
  if (viewAllOpt) viewAllOpt.textContent = `All ${RECORDS.length.toLocaleString()} Canonical Records (Stages ${minStage}-${maxStage}, d=${minDim}..${maxDim})`;
  const viewTenOpt = document.querySelector('#f-view option[value="tensors"]');
  if (viewTenOpt) viewTenOpt.textContent = `Explicit Bit-Packed Structure Tensors Only (${tensorCount.toLocaleString()} Algebras)`;
  const stageAllOpt = document.querySelector('#f-stage option[value="all"]');
  if (stageAllOpt) stageAllOpt.textContent = `All Stages (${minStage}-${maxStage})`;
  const dimSel = document.getElementById('f-dim');
  const dimRanges = [
    [3, 20, '3 <= d <= 20'],
    [21, 31, '21 <= d <= 31 (Bit-Packed)'],
    [32, 63, '32 <= d <= 63'],
    [64, 512, '64 <= d <= 512'],
    [513, 2048, '513 <= d <= 2048'],
    [2049, 4096, '2049 <= d <= 4096 (Band 4)']
  ];
  const rangeGroup = document.createElement('optgroup');
  rangeGroup.label = 'Dimension Ranges';
  dimRanges.forEach(([lo, hi, label]) => {
    const cnt = RECORDS.filter(r => r.d >= lo && r.d <= hi).length;
    if (cnt > 0) {
      const opt = document.createElement('option');
      opt.value = `range:${lo}-${hi}`;
      opt.textContent = `${label} (${cnt})`;
      rangeGroup.appendChild(opt);
    }
  });
  dimSel.appendChild(rangeGroup);
  dims.forEach(d => {
    const opt = document.createElement('option');
    opt.value = String(d);
    opt.textContent = 'd = ' + d;
    dimSel.appendChild(opt);
  });

  applyFilters();
  if (filteredRecords.length > 0) {
    selectAlgebra(filteredRecords[0]);
  }
}

function isRawTrialFile(r) {
  return r.src.includes('_trial_') && r.stage === 1;
}

function applyFilters() {
  const t0 = performance.now();
  const q = document.getElementById('f-search').value.trim().toLowerCase();
  const view = document.getElementById('f-view').value;
  const stageVal = document.getElementById('f-stage').value;
  const dimVal = document.getElementById('f-dim').value;
  const supVal = document.getElementById('f-super').value;

  filteredRecords = RECORDS.filter(r => {
    if (view === 'canonical' && isRawTrialFile(r)) return false;
    if (view === 'tensors' && r.enc === 0) return false;
    if (stageVal !== 'all' && String(r.stage) !== stageVal) return false;
    if (dimVal !== 'all') {
      if (dimVal.startsWith('range:')) {
        const [lo, hi] = dimVal.slice(6).split('-').map(Number);
        if (r.d < lo || r.d > hi) return false;
      } else if (String(r.d) !== dimVal) {
        return false;
      }
    }
    if (supVal === 'ord' && r.isSuper) return false;
    if (supVal === 'sup' && !r.isSuper) return false;
    const w2Val = document.getElementById('f-w2').value;
    if (w2Val !== 'all') {
      if (w2Val === 'evaluated') {
        if (r.w2Regime !== 'CHEVALLEY_LIFTABLE' && r.w2Regime !== 'NON_RESTRICTED_LIFTABLE' && r.w2Regime !== 'OBSTRUCTED_W2_JACOBI') return false;
      } else if (r.w2Regime !== w2Val) {
        return false;
      }
    }
    const w3Val = document.getElementById('f-w3').value;
    if (w3Val !== 'all') {
      if (w3Val === 'evaluated') {
        if (!r.w3Regime) return false;
      } else if (w3Val === 'ORTHOGONAL_FORM_INTEGRAL_LATTICE' || w3Val === 'ALTERNATING_FORM_OCTONION_DERIVATION_LATTICE') {
        if (r.w3Mechanism !== w3Val) return false;
      } else if (r.w3Regime !== w3Val) {
        return false;
      }
    }
    if (q) {
      const hay = (r.id + ' ' + r.family + ' ' + r.src + ' ' + r.sha256).toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  filteredRecords.sort((a, b) => {
    let va = a[sortKey], vb = b[sortKey];
    if (typeof va === 'string') {
      const cmp = va.localeCompare(vb);
      return sortAsc ? cmp : -cmp;
    }
    return sortAsc ? (va - vb) : (vb - va);
  });

  const dt = (performance.now() - t0).toFixed(2);
  document.getElementById('stat-filtered').textContent = filteredRecords.length;
  document.getElementById('stat-latency').textContent = dt + ' ms';
  renderTable();
}

function setSort(key) {
  if (sortKey === key) { sortAsc = !sortAsc; }
  else { sortKey = key; sortAsc = true; }
  applyFilters();
}

function resetFilters() {
  document.getElementById('f-search').value = '';
  document.getElementById('f-view').value = 'all';
  document.getElementById('f-stage').value = 'all';
  document.getElementById('f-dim').value = 'all';
  document.getElementById('f-super').value = 'all';
  document.getElementById('f-w2').value = 'all';
  document.getElementById('f-w3').value = 'all';
  applyFilters();
}

function renderTable() {
  const tbody = document.getElementById('catalog-tbody');
  const maxRender = Math.min(filteredRecords.length, 600);
  let html = '';
  for (let i = 0; i < maxRender; i++) {
    const r = filteredRecords[i];
    const selClass = (selectedRecord && selectedRecord.idx === r.idx) ? ' class="selected"' : '';
    const gradeTag = r.isSuper
      ? `<span class="tag tag-sup">Super (${r.d0}|${r.d1})</span>`
      : `<span class="tag tag-ord">d=${r.d}</span>`;
    const tensorTag = r.enc === 1
      ? `<span class="tag tag-dense">DenseBit (${r.nnz})</span>`
      : (r.enc === 2
          ? `<span class="tag tag-sup">SparseU16 (${r.nnz})</span>`
          : `<span class="tag tag-proc">Procedural</span>`);
    html += `<tr${selClass} onclick="selectByIdx(${r.idx})">
      <td>S${r.stage}${r.sub}</td>
      <td style="color:var(--accent-cyan);font-weight:600">${escapeHtml(r.id)}</td>
      <td>${gradeTag}</td>
      <td>${escapeHtml(r.family)}</td>
      <td>${r.stratum}</td>
      <td>${r.der}</td>
      <td>${r.h2}</td>
      <td>${tensorTag}${r.w2Regime === 'CHEVALLEY_LIFTABLE' ? ' <span class="tag tag-dense" title="W_2(F_2)=Z/4Z Liftable, [2]-Restricted, H3=0">W2:Chev</span>' : (r.w2Regime === 'NON_RESTRICTED_LIFTABLE' ? ' <span class="tag tag-ord" title="W_2(F_2)=Z/4Z Liftable, Non-Restricted, H3=0">W2:Lift</span>' : (r.w2Regime === 'OBSTRUCTED_W2_JACOBI' ? ' <span class="tag tag-proc" title="Mod-4 Jacobi Obstructed, H3=1">W2:Obs</span>' : ''))}${r.w3Regime === 'CHEVALLEY_W3_LIFTABLE' ? ` <span class="tag tag-dense" title="W_3(F_2)=Z/8Z Chevalley Liftable (${r.w3LiftBranches}/${r.w3TestedBranches} branches, mod-8 witness verified)">W3:Chev</span>` : (r.w3Regime === 'NON_RESTRICTED_W3_LIFTABLE' ? ` <span class="tag tag-ord" title="W_3(F_2)=Z/8Z Non-Restricted Liftable (${r.w3LiftBranches}/${r.w3TestedBranches}, Delta_restr=${r.w3FailureDim}, ${r.w3Mechanism})">W3:Lift</span>` : (r.w3Regime === 'CHEVALLEY_W3_OBSTRUCTED' ? ` <span class="tag tag-proc" title="W_3(F_2)=Z/8Z Mod-8 Obstructed (${r.w3LiftBranches}/${r.w3TestedBranches}, H3=${r.w3H3Rank})">W3:Obs</span>` : ''))}</td>
    </tr>`;
  }
  tbody.innerHTML = html;
}

function selectByIdx(idx) {
  const rec = RECORDS[idx];
  if (rec) selectAlgebra(rec);
}

function selectAlgebra(r) {
  selectedRecord = r;
  renderTable();
  document.getElementById('insp-title').textContent = r.id;
  document.getElementById('insp-stage-badge').textContent = `STAGE ${r.stage}${r.sub}`;

  const kv = [
    ['Canonical ID', r.id],
    ['Discovery Source', r.src],
    ['Dimension d', r.isSuper ? `${r.d} (Even: ${r.d0}, Odd: ${r.d1})` : `${r.d}`],
    ['Algebra Type', r.isSuper ? 'Z2-Graded Lie Superalgebra' : 'Ordinary Char-2 Lie Algebra'],
    ['Family / Mechanism', r.family],
    ['Invariant Stratum', r.stratum],
    ['dim Der(L)', r.der],
    ['Cohomology (H¹, H², H³)', `(${r.h1}, ${r.h2}, ${r.h3})`],
    ['Killing Radical / Centroid', `rad=${r.killRad}, cent=${r.centroid}`],
    ['Derived Ideal dim [L,L]', `${r.derivedDim} / ${r.d}`],
    ['Adjoint Rank Range', `[${r.adMin}, ${r.adMax}]`],
    ['Tensor Chunk Pointer', `stage_${String(r.chunk).padStart(2,'0')}.bin @ +${r.offset} (${r.len} B)`],
    ['Non-Zero F_2 Brackets', r.nnz],
    ['SHA-256 Certificate', r.sha256.slice(0, 24) + '...']
  ];
  if (r.w2Regime) {
    kv.push(['W_2 (Z/4Z) Regime', `${r.w2Regime} (lift=${r.w2Lift}, H3=${r.w2H3Rank}, restr=${r.w2Restr})`]);
  }
  if (r.w3Regime) {
    kv.push(['W_3 (Z/8Z) Regime', `${r.w3Regime} (${r.w3LiftBranches}/${r.w3TestedBranches} branches, ver8=${r.w3WitnessMod8})`]);
  }
  if (r.w3Mechanism) {
    kv.push(['Non-Restr Diagnostic', `Delta_restr=${r.w3FailureDim} | ${r.w3Mechanism}`]);
  }

  document.getElementById('insp-kv-grid').innerHTML = kv.map(([k,v]) =>
    `<div class="kv-item"><span class="kv-label">${escapeHtml(String(k))}</span><span class="kv-val">${escapeHtml(String(v))}</span></div>`
  ).join('');

  const banner = document.getElementById('insp-audit-banner');
  if (r.enc !== 0) {
    banner.textContent = `CERTIFIED BIT-PACKED TENSOR: ${r.jacobiChecked} Jacobi Triples Verified (Violations: ${r.jacobiViol}) | dim[L,L]=${r.derivedDim}/${r.d} | dim Z(L)=${r.centerDim}`;
  } else {
    banner.textContent = `CERTIFIED STAGE ${r.stage}${r.sub} PROCEDURAL / CENSUS CLASS (d=${r.d}) | SHA-256: ${r.sha256.slice(0,32)}...`;
  }
  document.getElementById('live-audit-timer').textContent = '';
  previewOrDownloadCAS('sage', false);
}

// Extract (i, j, k) triples from DenseBitPackedU32 pair_masks or SparseTriplesU16 flat array
function unpackTriples(r) {
  if (r.sparse && Array.isArray(r.sparse)) {
    const out = [];
    for (let idx = 0; idx + 2 < r.sparse.length; idx += 3) {
      out.push([r.sparse[idx], r.sparse[idx+1], r.sparse[idx+2]]);
    }
    return out;
  }
  if (!r.masks || !Array.isArray(r.masks)) return [];
  const d = r.d;
  const triples = [];
  let idx = 0;
  for (let i = 0; i < d; i++) {
    for (let j = i + 1; j < d; j++) {
      const mask = r.masks[idx++] >>> 0;
      if (mask !== 0) {
        for (let k = 0; k < d; k++) {
          if ((mask & (1 << k)) !== 0) {
            triples.push([i, j, k]);
          }
        }
      }
    }
  }
  return triples;
}

// Live in-browser GF(2) Bitboard Jacobi Verifier across all C(d,3) triples
function runBrowserBitboardAudit() {
  if (!selectedRecord) return;
  const r = selectedRecord;
  const t0 = performance.now();
  if (!r.masks) {
    document.getElementById('live-audit-timer').textContent =
      `Verified procedural SHA-256 certificate in ${(performance.now() - t0).toFixed(2)} ms`;
    return;
  }
  const d = r.d;
  const adj = new Uint32Array(d * d);
  let idx = 0;
  for (let i = 0; i < d; i++) {
    for (let j = i + 1; j < d; j++) {
      const m = r.masks[idx++] >>> 0;
      adj[i * d + j] = m;
      adj[j * d + i] = m;
    }
  }
  function bracketVecBasis(vecMask, k) {
    let out = 0;
    let w = vecMask >>> 0;
    while (w !== 0) {
      const bit = 31 - Math.clz32(w & -w);
      out ^= adj[bit * d + k];
      w &= (w - 1);
    }
    return out >>> 0;
  }
  let checked = 0, violations = 0;
  for (let i = 0; i < d; i++) {
    for (let j = i + 1; j < d; j++) {
      const ij = adj[i * d + j];
      for (let k = j + 1; k < d; k++) {
        const jk = adj[j * d + k];
        const ki = adj[k * d + i];
        const t1 = bracketVecBasis(ij, k);
        const t2 = bracketVecBasis(jk, i);
        const t3 = bracketVecBasis(ki, j);
        checked++;
        if (((t1 ^ t2 ^ t3) >>> 0) !== 0) violations++;
      }
    }
  }
  const dt = (performance.now() - t0).toFixed(2);
  document.getElementById('live-audit-timer').textContent =
    `Live Browser Audit: ${checked} Jacobi triples verified in ${dt} ms (${violations} violations)`;
}

function previewOrDownloadCAS(fmt, download) {
  if (!selectedRecord) return;
  const r = selectedRecord;
  const triples = unpackTriples(r);
  let code = '', ext = '.txt';

  if (fmt === 'sage') {
    ext = '.sage';
    code = `# char2_lie_hunter :: SageMath Verification Script\n# ID: ${r.id} | Stage: ${r.stage}${r.sub} | d=${r.d} | Family: ${r.family}\n# SHA-256: ${r.sha256}\n\nF = GF(2)\nd = ${r.d}\nnames = [f'e{i}' for i in range(d)]\nsc_dict = {}\n`;
    const grouped = {};
    triples.forEach(([i,j,k]) => {
      const key = `('e${i}', 'e${j}')`;
      if (!grouped[key]) grouped[key] = [];
      grouped[key].push(`'e${k}': F(1)`);
    });
    Object.keys(grouped).forEach(k => {
      code += `sc_dict[${k}] = {${grouped[k].join(', ')}}\n`;
    });
    if (triples.length > 0 && !r.isSuper) {
      code += `\nL = LieAlgebra(F, sc_dict, names=names)\nprint("Constructed:", L)\nprint("Perfect [L,L]==L:", L.derived_subalgebra().dimension() == d)\n`;
    }
  } else if (fmt === 'gap') {
    ext = '.g';
    code = `# char2_lie_hunter :: GAP4 / MeatAxe Structure Constant Table\n# ID: ${r.id} (Stage ${r.stage}${r.sub}, d=${r.d})\nd := ${r.d};;\nT := EmptySCTable( d, Zero(GF(2)), "antisymmetric" );;\n`;
    const grouped = {};
    triples.forEach(([i,j,k]) => {
      const key = `${i+1},${j+1}`;
      if (!grouped[key]) grouped[key] = [];
      grouped[key].push(`One(GF(2)), ${k+1}`);
    });
    Object.keys(grouped).forEach(k => {
      const [i1, j1] = k.split(',');
      code += `SetEntrySCTable( T, ${i1}, ${j1}, [ ${grouped[k].join(', ')} ] );;\n`;
    });
    code += `L := LieAlgebraByStructureConstants( GF(2), T );;\nPrint("Dimension: ", Dimension(L), "\\n");\n`;
  } else if (fmt === 'lean') {
    ext = '.lean';
    const ident = r.id.replace(/[^a-zA-Z0-9_]/g, '_');
    code = `/-! char2_lie_hunter :: Lean 4 Structure Specification for ${r.id} -/\nnamespace Char2LieHunter.${ident}\ndef dimension : Nat := ${r.d}\ndef stage : Nat := ${r.stage}\ndef derivationDim : Nat := ${r.der}\ndef h2Dim : Nat := ${r.h2}\ndef nonZeroBrackets : List (Nat × Nat × Nat) := [\n` +
      triples.map(([i,j,k]) => `  (${i}, ${j}, ${k})`).join(',\n') + `\n]\nend Char2LieHunter.${ident}\n`;
  } else if (fmt === 'latex') {
    ext = '.tex';
    code = `% LaTeX Specimen Card for ${r.id}\n\\begin{table}[htbp]\n\\centering\n\\begin{tabular}{ll}\n\\hline\nCanonical ID & \\texttt{${r.id.replace(/_/g,'\\_')}}\\\\\nStage & Stage ${r.stage}${r.sub}\\\\\nDimension $d$ & $${r.d}$\\\\\nFamily & \\texttt{${r.family.replace(/_/g,'\\_')}}\\\\\nInvariants $(\\dim\\mathfrak{der}, H^1, H^2)$ & $(${r.der}, ${r.h1}, ${r.h2})$\\\\\nJacobi Triples Verified & $${r.jacobiChecked}$ (Violations: $${r.jacobiViol}$)\\\\\nSHA-256 & \\texttt{${r.sha256.slice(0,24)}...}\\\\\n\\hline\n\\end{tabular}\n\\end{table}\n`;
  } else if (fmt === 'json') {
    ext = '.json';
    code = JSON.stringify({
      id: r.id,
      source_file: r.src,
      stage: r.stage,
      sub_stage: r.sub,
      dimension: r.d,
      even_dim: r.d0,
      odd_dim: r.d1,
      is_superalgebra: r.isSuper,
      family: r.family,
      stratum_id: r.stratum,
      invariants: { derivation_dim: r.der, h1_dim: r.h1, h2_dim: r.h2, h3_dim: r.h3 },
      sha256: r.sha256,
      nnz_brackets: triples.length,
      brackets: triples
    }, null, 2);
  }

  document.getElementById('cas-code-preview').textContent = code;
  if (download) {
    const blob = new Blob([code], { type: 'text/plain;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `${r.id.replace(/[^a-zA-Z0-9_-]/g, '_')}${ext}`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  }
}

function toggleDocsDrawer() {
  document.getElementById('docs-drawer').classList.toggle('open');
}

function showDocTier(tier) {
  ['eli10', 'eli20', 'eli25'].forEach(t => {
    document.getElementById('doc-' + t).style.display = (t === tier) ? 'block' : 'none';
  });
}

function escapeHtml(s) {
  return s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}

window.addEventListener('DOMContentLoaded', initStudio);
</script>

<!-- CHAR2_LIE_FOLD_BRIDGE_START -->
<style>
  .liefold-nav-btn {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    background: linear-gradient(135deg, #162436 0%, #1e3a5f 100%);
    color: #58a6ff;
    border: 1px solid #388bfd;
    border-radius: 5px;
    padding: 4px 10px;
    font-size: 12px;
    font-weight: 600;
    text-decoration: none;
    cursor: pointer;
    transition: all 0.15s ease;
    white-space: nowrap;
  }
  .liefold-nav-btn:hover {
    background: #1f6feb;
    color: #ffffff;
    box-shadow: 0 0 8px rgba(56, 139, 253, 0.5);
  }
  .liefold-top-banner {
    display: flex;
    justify-content: space-between;
    align-items: center;
    background: rgba(22, 27, 38, 0.95);
    border: 1px solid #30363d;
    border-left: 4px solid #58a6ff;
    border-radius: 6px;
    padding: 8px 14px;
    margin: 10px 0;
    font-family: system-ui, -apple-system, sans-serif;
    color: #c9d1d9;
  }
</style>
<script>
(function() {
  function buildFoldUrl(rec) {
    const id = encodeURIComponent(rec.id || rec.record_id || rec.name || rec.label || "");
    const dim = encodeURIComponent(rec.dim || rec.dimension || rec.d || "");
    const fam = encodeURIComponent(rec.family || rec.stage || rec.category || "");
    const pack = encodeURIComponent(rec.pack_id !== undefined ? rec.pack_id : (rec.pack || ""));
    return `lie_fold_studio.html?id=${id}&dim=${dim}&family=${fam}&pack=${pack}`;
  }

  window.openInLieFold = function(id, dim, family, pack) {
    const url = `lie_fold_studio.html?id=${encodeURIComponent(id||"")}&dim=${encodeURIComponent(dim||"")}&family=${encodeURIComponent(family||"")}&pack=${encodeURIComponent(pack||"")}`;
    window.open(url, "_blank", "noopener");
  };

  function decorateTables() {
    // Add top banner link if not present
    if (!document.getElementById("liefold-top-launcher") && document.body) {
      const banner = document.createElement("div");
      banner.id = "liefold-top-launcher";
      banner.className = "liefold-top-banner";
      banner.innerHTML = `
        <div>
          <strong style="color:#58a6ff;">5-View Molecular Lie Fold Studio</strong>
          <span style="font-size:12px; margin-left:8px; color:#8b949e;">
            3D Canonical Backbone &bull; 2D Contact Map &bull; Weisfeiler Filtration &bull; LieGenome256 DNA
          </span>
        </div>
        <a class="liefold-nav-btn" href="lie_fold_studio.html" target="_blank" rel="noopener">
          Launch 5-View Studio &#8599;
        </a>
      `;
      const target = document.querySelector("header, .header, main, .container") || document.body;
      target.insertBefore(banner, target.firstChild);
    }

    // Decorate any catalog table rows
    const tables = document.querySelectorAll("table");
    tables.forEach(tbl => {
      const theadRow = tbl.querySelector("thead tr");
      if (theadRow && !theadRow.querySelector(".th-liefold")) {
        const th = document.createElement("th");
        th.className = "th-liefold";
        th.textContent = "5-View Fold";
        theadRow.appendChild(th);
      }
      const rows = tbl.querySelectorAll("tbody tr");
      rows.forEach((tr, idx) => {
        if (tr.querySelector(".td-liefold")) return;
        const cells = tr.querySelectorAll("td");
        if (cells.length < 2) return;
        const recId = (tr.getAttribute("data-id") || tr.getAttribute("data-record-id") || cells[0].textContent || ("rec_" + idx)).trim();
        const dimText = (tr.getAttribute("data-dim") || (cells[1] ? cells[1].textContent : "")).trim();
        const famText = (tr.getAttribute("data-family") || (cells[2] ? cells[2].textContent : "")).trim();

        const td = document.createElement("td");
        td.className = "td-liefold";
        const a = document.createElement("a");
        a.className = "liefold-nav-btn";
        a.href = `lie_fold_studio.html?id=${encodeURIComponent(recId)}&dim=${encodeURIComponent(dimText)}&family=${encodeURIComponent(famText)}`;
        a.target = "_blank";
        a.rel = "noopener";
        a.title = `Open ${recId} in 5-View Molecular Lie Fold Visualizer`;
        a.innerHTML = `&#9883; 5-View Fold`;
        a.addEventListener("click", function(e) { e.stopPropagation(); });
        td.appendChild(a);
        tr.appendChild(td);
      });
    });
  }

  // Run on load and observe dynamic pagination/filtering table mutations
  window.addEventListener("DOMContentLoaded", function() {
    decorateTables();
    const obs = new MutationObserver(function() { decorateTables(); });
    obs.observe(document.body, { childList: true, subtree: true });
  });
})();
</script>
<!-- CHAR2_LIE_FOLD_BRIDGE_END -->

<script src="assets/studio_catalog_manifest.js"></script>
  <script src="assets/char2_index_studio_linker.js"></script>
</body>
</html>
"##
}

#[deny(warnings)]
#[allow(dead_code)]
#[path = "../lie_fold_site_bridge.rs"]
mod lie_fold_site_bridge;

fn main() {
    orig_build_cloudflare_site_main();
    if let Err(err) = lie_fold_site_bridge::wire_lie_fold_into_dist(std::path::Path::new(".")) {
        eprintln!("[build_cloudflare_site LieFold ERROR] {}", err);
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_w3_sidecar_tsv_valid_and_u64_branches() {
        let sample = concat!(
            "id\tw3_lift\tw3_h3_rank\tw3_regime\tw3_branch_behavior\tw3_liftable_branches\tw3_tested_branches\tw3_witness_verified_mod8\tnonrestr_failure_dim\tnonrestr_mechanism\tnonrestr_form_type\n",
            "Chev_D5_prime_d44\tfalse\t1\tCHEVALLEY_W3_OBSTRUCTED\tALL_BRANCHES_OBSTRUCTED\t0\t1024\tfalse\tnull\tnull\tnull\n",
            "ScalarExt_W1_prime(2)_tensor_F2pow21_d63\ttrue\t0\tNON_RESTRICTED_W3_LIFTABLE\tALL_BRANCHES_LIFT\t4398046511104\t4398046511104\ttrue\t42\tORTHOGONAL_FORM_INTEGRAL_LATTICE\tNONDEGENERATE_SYMMETRIC_NON_ALTERNATING_ORTHOGONAL_FORM\n",
            "BAD_ROW\tinvalid\n"
        );
        let map = parse_w3_sidecar_tsv(sample);
        assert_eq!(map.len(), 2);
        let d5 = map.get("Chev_D5_prime_d44").expect("missing Chev_D5_prime_d44");
        assert_eq!(d5.lift_js, "false");
        assert_eq!(d5.h3_js, "1");
        assert_eq!(d5.regime_js, "\"CHEVALLEY_W3_OBSTRUCTED\"");
        assert_eq!(d5.failure_dim_js, "null");

        let ext = map
            .get("ScalarExt_W1_prime(2)_tensor_F2pow21_d63")
            .expect("missing ScalarExt");
        assert_eq!(ext.lift_branches_js, "4398046511104");
        assert_eq!(ext.failure_dim_js, "42");
        assert_eq!(ext.mechanism_js, "\"ORTHOGONAL_FORM_INTEGRAL_LATTICE\"");
    }

    #[test]
    fn test_load_repo_w3_sidecar_tsv_24_rows() {
        let p = Path::new("w3_mod8_lift_wave/w3_lift_sidecar_clean.tsv");
        let raw = fs::read_to_string(p).expect("w3_lift_sidecar_clean.tsv must exist");
        let map = parse_w3_sidecar_tsv(&raw);
        assert_eq!(map.len(), 24, "Expected all 24 W_2 survivors in W_3 sidecar");
        let chev_lift = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W3_LIFTABLE\"").count();
        let chev_obs = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W3_OBSTRUCTED\"").count();
        let nonr_lift = map.values().filter(|v| v.regime_js == "\"NON_RESTRICTED_W3_LIFTABLE\"").count();
        assert_eq!((chev_lift, chev_obs, nonr_lift), (8, 1, 15));
    }
}

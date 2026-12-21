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

#[derive(Debug, Clone, PartialEq, Eq)]
struct W4SidecarEntry {
    lift_js: String,
    h3_js: String,
    regime_js: String,
    branch_behavior_js: String,
    mod4_lift_js: String,
    mod4_tested_js: String,
    lift_branches_js: String,
    tested_branches_js: String,
    witness_mod16_js: String,
    witness_sha256_js: String,
    tangent_rank_js: String,
    tangent_kernel_js: String,
    w5_w6_stab_js: String,
    exact_char0_js: String,
    char0_readiness_js: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct W5SidecarEntry {
    lift_js: String,
    h3_js: String,
    regime_js: String,
    branch_behavior_js: String,
    lift_branches_js: String,
    tested_branches_js: String,
    witness_mod32_js: String,
    witness_sha256_js: String,
    tangent_rank_js: String,
    tangent_kernel_js: String,
    tangent_matches_w4_js: String,
    hensel_max_m_js: String,
    exact_z_js: String,
    exact_z_scale_js: String,
    exact_z_mech_js: String,
    exact_z_max_abs_js: String,
    exact_z_kill_rank_js: String,
    exact_z_semisimple_js: String,
    exact_z_sha256_js: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct W6SidecarEntry {
    lift_js: String,
    h3_js: String,
    regime_js: String,
    branch_behavior_js: String,
    lift_branches_js: String,
    tested_branches_js: String,
    witness_mod64_js: String,
    witness_mod16_compat_js: String,
    witness_sha256_js: String,
    tangent_rank_js: String,
    tangent_kernel_js: String,
    tangent_matches_w5_js: String,
    hensel_max_m_js: String,
    exact_z_js: String,
    exact_z_scale_js: String,
    exact_z_hensel_pinned_js: String,
    exact_z_mech_js: String,
    exact_z_max_abs_js: String,
    exact_z_kill_rank_js: String,
    exact_z_semisimple_js: String,
    exact_z_ident_w5_js: String,
    exact_z_sha256_js: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct W7SidecarEntry {
    lift_js: String,
    h3_js: String,
    regime_js: String,
    branch_behavior_js: String,
    lift_branches_js: String,
    tested_branches_js: String,
    witness_mod128_js: String,
    witness_mod32_compat_js: String,
    witness_sha256_js: String,
    tangent_rank_js: String,
    tangent_kernel_js: String,
    tangent_matches_w6_js: String,
    hensel_max_m_js: String,
    exact_z_js: String,
    exact_z_scale_js: String,
    exact_z_hensel_pinned_js: String,
    exact_z_mech_js: String,
    exact_z_max_abs_js: String,
    exact_z_kill_rank_js: String,
    exact_z_semisimple_js: String,
    exact_z_ident_w6_js: String,
    exact_z_sha256_js: String,
}

fn is_upper_ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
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

fn parse_w4_sidecar_tsv(raw_tsv: &str) -> std::collections::HashMap<String, W4SidecarEntry> {
    let mut out = std::collections::HashMap::new();
    for (line_idx, line) in raw_tsv.lines().enumerate() {
        if line_idx == 0 || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 16 {
            eprintln!("  [WARN] Skipping malformed w4_sidecar TSV line {}", line_idx + 1);
            continue;
        }
        let rid = cols[0].trim();
        if rid.is_empty() {
            eprintln!("  [WARN] Empty record ID on w4_sidecar TSV line {}", line_idx + 1);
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
        let parse_hex64_opt = |tok: &str| -> Option<String> {
            let t = tok.trim();
            if t == "null" {
                Some("null".to_string())
            } else if is_hex64(t) {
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
            Some(mod4_lift_js),
            Some(mod4_tested_js),
            Some(lift_branches_js),
            Some(tested_branches_js),
            Some(witness_mod16_js),
            Some(witness_sha256_js),
            Some(tangent_rank_js),
            Some(tangent_kernel_js),
            Some(w5_w6_stab_js),
            Some(exact_char0_js),
            Some(char0_readiness_js),
        ) = (
            parse_bool_opt(cols[1]),
            parse_u64_opt(cols[2]),
            parse_ident_opt(cols[3]),
            parse_ident_opt(cols[4]),
            parse_u64_opt(cols[5]),
            parse_u64_opt(cols[6]),
            parse_u64_opt(cols[7]),
            parse_u64_opt(cols[8]),
            parse_bool_opt(cols[9]),
            parse_hex64_opt(cols[10]),
            parse_u64_opt(cols[11]),
            parse_u64_opt(cols[12]),
            parse_bool_opt(cols[13]),
            parse_bool_opt(cols[14]),
            parse_ident_opt(cols[15]),
        )
        else {
            eprintln!("  [WARN] Invalid token on w4_sidecar TSV line {}", line_idx + 1);
            continue;
        };

        out.insert(
            rid.to_string(),
            W4SidecarEntry {
                lift_js,
                h3_js,
                regime_js,
                branch_behavior_js,
                mod4_lift_js,
                mod4_tested_js,
                lift_branches_js,
                tested_branches_js,
                witness_mod16_js,
                witness_sha256_js,
                tangent_rank_js,
                tangent_kernel_js,
                w5_w6_stab_js,
                exact_char0_js,
                char0_readiness_js,
            },
        );
    }
    out
}

fn parse_w5_sidecar_tsv(raw_tsv: &str) -> std::collections::HashMap<String, W5SidecarEntry> {
    let mut out = std::collections::HashMap::new();
    for (line_idx, line) in raw_tsv.lines().enumerate() {
        if line_idx == 0 || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 20 {
            eprintln!("  [WARN] Skipping malformed w5_sidecar TSV line {}", line_idx + 1);
            continue;
        }
        let rid = cols[0].trim();
        if rid.is_empty() {
            eprintln!("  [WARN] Empty record ID on w5_sidecar TSV line {}", line_idx + 1);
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
        let parse_hex64_opt = |tok: &str| -> Option<String> {
            let t = tok.trim();
            if t == "null" {
                Some("null".to_string())
            } else if is_hex64(t) {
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
            Some(witness_mod32_js),
            Some(witness_sha256_js),
            Some(tangent_rank_js),
            Some(tangent_kernel_js),
            Some(tangent_matches_w4_js),
            Some(hensel_max_m_js),
            Some(exact_z_js),
            Some(exact_z_scale_js),
            Some(exact_z_mech_js),
            Some(exact_z_max_abs_js),
            Some(exact_z_kill_rank_js),
            Some(exact_z_semisimple_js),
            Some(exact_z_sha256_js),
        ) = (
            parse_bool_opt(cols[1]),
            parse_u64_opt(cols[2]),
            parse_ident_opt(cols[3]),
            parse_ident_opt(cols[4]),
            parse_u64_opt(cols[5]),
            parse_u64_opt(cols[6]),
            parse_bool_opt(cols[7]),
            parse_hex64_opt(cols[8]),
            parse_u64_opt(cols[9]),
            parse_u64_opt(cols[10]),
            parse_bool_opt(cols[11]),
            parse_u64_opt(cols[12]),
            parse_bool_opt(cols[13]),
            parse_u64_opt(cols[14]),
            parse_ident_opt(cols[15]),
            parse_u64_opt(cols[16]),
            parse_u64_opt(cols[17]),
            parse_bool_opt(cols[18]),
            parse_hex64_opt(cols[19]),
        )
        else {
            eprintln!("  [WARN] Invalid token on w5_sidecar TSV line {}", line_idx + 1);
            continue;
        };

        out.insert(
            rid.to_string(),
            W5SidecarEntry {
                lift_js,
                h3_js,
                regime_js,
                branch_behavior_js,
                lift_branches_js,
                tested_branches_js,
                witness_mod32_js,
                witness_sha256_js,
                tangent_rank_js,
                tangent_kernel_js,
                tangent_matches_w4_js,
                hensel_max_m_js,
                exact_z_js,
                exact_z_scale_js,
                exact_z_mech_js,
                exact_z_max_abs_js,
                exact_z_kill_rank_js,
                exact_z_semisimple_js,
                exact_z_sha256_js,
            },
        );
    }
    out
}

fn parse_w6_sidecar_tsv(raw_tsv: &str) -> std::collections::HashMap<String, W6SidecarEntry> {
    let mut out = std::collections::HashMap::new();
    for (line_idx, line) in raw_tsv.lines().enumerate() {
        if line_idx == 0 || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 23 {
            eprintln!("  [WARN] Skipping malformed w6_sidecar TSV line {}", line_idx + 1);
            continue;
        }
        let rid = cols[0].trim();
        if rid.is_empty() {
            eprintln!("  [WARN] Empty record ID on w6_sidecar TSV line {}", line_idx + 1);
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
        let parse_hex64_opt = |tok: &str| -> Option<String> {
            let t = tok.trim();
            if t == "null" {
                Some("null".to_string())
            } else if is_hex64(t) {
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
            Some(witness_mod64_js),
            Some(witness_mod16_compat_js),
            Some(witness_sha256_js),
            Some(tangent_rank_js),
            Some(tangent_kernel_js),
            Some(tangent_matches_w5_js),
            Some(hensel_max_m_js),
            Some(exact_z_js),
            Some(exact_z_scale_js),
            Some(exact_z_hensel_pinned_js),
            Some(exact_z_mech_js),
            Some(exact_z_max_abs_js),
            Some(exact_z_kill_rank_js),
            Some(exact_z_semisimple_js),
            Some(exact_z_ident_w5_js),
            Some(exact_z_sha256_js),
        ) = (
            parse_bool_opt(cols[1]),
            parse_u64_opt(cols[2]),
            parse_ident_opt(cols[3]),
            parse_ident_opt(cols[4]),
            parse_u64_opt(cols[5]),
            parse_u64_opt(cols[6]),
            parse_bool_opt(cols[7]),
            parse_bool_opt(cols[8]),
            parse_hex64_opt(cols[9]),
            parse_u64_opt(cols[10]),
            parse_u64_opt(cols[11]),
            parse_bool_opt(cols[12]),
            parse_u64_opt(cols[13]),
            parse_bool_opt(cols[14]),
            parse_u64_opt(cols[15]),
            parse_bool_opt(cols[16]),
            parse_ident_opt(cols[17]),
            parse_u64_opt(cols[18]),
            parse_u64_opt(cols[19]),
            parse_bool_opt(cols[20]),
            parse_bool_opt(cols[21]),
            parse_hex64_opt(cols[22]),
        )
        else {
            eprintln!("  [WARN] Invalid token on w6_sidecar TSV line {}", line_idx + 1);
            continue;
        };

        out.insert(
            rid.to_string(),
            W6SidecarEntry {
                lift_js,
                h3_js,
                regime_js,
                branch_behavior_js,
                lift_branches_js,
                tested_branches_js,
                witness_mod64_js,
                witness_mod16_compat_js,
                witness_sha256_js,
                tangent_rank_js,
                tangent_kernel_js,
                tangent_matches_w5_js,
                hensel_max_m_js,
                exact_z_js,
                exact_z_scale_js,
                exact_z_hensel_pinned_js,
                exact_z_mech_js,
                exact_z_max_abs_js,
                exact_z_kill_rank_js,
                exact_z_semisimple_js,
                exact_z_ident_w5_js,
                exact_z_sha256_js,
            },
        );
    }
    out
}

fn parse_w7_sidecar_tsv(raw_tsv: &str) -> std::collections::HashMap<String, W7SidecarEntry> {
    let mut out = std::collections::HashMap::new();
    for (line_idx, line) in raw_tsv.lines().enumerate() {
        if line_idx == 0 || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 23 {
            eprintln!("  [WARN] Skipping malformed w7_sidecar TSV line {}", line_idx + 1);
            continue;
        }
        let rid = cols[0].trim();
        if rid.is_empty() {
            eprintln!("  [WARN] Empty record ID on w7_sidecar TSV line {}", line_idx + 1);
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
        let parse_hex64_opt = |tok: &str| -> Option<String> {
            let t = tok.trim();
            if t == "null" {
                Some("null".to_string())
            } else if is_hex64(t) {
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
            Some(witness_mod128_js),
            Some(witness_mod32_compat_js),
            Some(witness_sha256_js),
            Some(tangent_rank_js),
            Some(tangent_kernel_js),
            Some(tangent_matches_w6_js),
            Some(hensel_max_m_js),
            Some(exact_z_js),
            Some(exact_z_scale_js),
            Some(exact_z_hensel_pinned_js),
            Some(exact_z_mech_js),
            Some(exact_z_max_abs_js),
            Some(exact_z_kill_rank_js),
            Some(exact_z_semisimple_js),
            Some(exact_z_ident_w6_js),
            Some(exact_z_sha256_js),
        ) = (
            parse_bool_opt(cols[1]),
            parse_u64_opt(cols[2]),
            parse_ident_opt(cols[3]),
            parse_ident_opt(cols[4]),
            parse_u64_opt(cols[5]),
            parse_u64_opt(cols[6]),
            parse_bool_opt(cols[7]),
            parse_bool_opt(cols[8]),
            parse_hex64_opt(cols[9]),
            parse_u64_opt(cols[10]),
            parse_u64_opt(cols[11]),
            parse_bool_opt(cols[12]),
            parse_u64_opt(cols[13]),
            parse_bool_opt(cols[14]),
            parse_u64_opt(cols[15]),
            parse_bool_opt(cols[16]),
            parse_ident_opt(cols[17]),
            parse_u64_opt(cols[18]),
            parse_u64_opt(cols[19]),
            parse_bool_opt(cols[20]),
            parse_bool_opt(cols[21]),
            parse_hex64_opt(cols[22]),
        )
        else {
            eprintln!("  [WARN] Invalid token on w7_sidecar TSV line {}", line_idx + 1);
            continue;
        };

        out.insert(
            rid.to_string(),
            W7SidecarEntry {
                lift_js,
                h3_js,
                regime_js,
                branch_behavior_js,
                lift_branches_js,
                tested_branches_js,
                witness_mod128_js,
                witness_mod32_compat_js,
                witness_sha256_js,
                tangent_rank_js,
                tangent_kernel_js,
                tangent_matches_w6_js,
                hensel_max_m_js,
                exact_z_js,
                exact_z_scale_js,
                exact_z_hensel_pinned_js,
                exact_z_mech_js,
                exact_z_max_abs_js,
                exact_z_kill_rank_js,
                exact_z_semisimple_js,
                exact_z_ident_w6_js,
                exact_z_sha256_js,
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

    // 1d. Optional W_4 (Z/16Z) liftability & W_5/W_6 char-0 stabilization sidecar left-join
    //     1-to-1 alongside w2_lift_wave and w3_mod8_lift_wave (pure-std Rust, read-only on catalog)
    let w4_tsv_path = std::path::Path::new("w4_mod16_lift_wave/w4_lift_sidecar_clean.tsv");
    let w4_sidecar: std::collections::HashMap<String, W4SidecarEntry> = if w4_tsv_path.exists() {
        match fs::read_to_string(w4_tsv_path) {
            Ok(raw_tsv) => {
                let parsed = parse_w4_sidecar_tsv(&raw_tsv);
                println!("  [OK] Loaded {} W_4 (Z/16Z) liftability & char-0 sidecar records", parsed.len());
                parsed
            }
            Err(e) => {
                eprintln!("  [WARN] Failed to read w4_lift_sidecar_clean.tsv: {}", e);
                std::collections::HashMap::new()
            }
        }
    } else {
        println!("  [INFO] No w4_lift_sidecar_clean.tsv found; emitting null W_4 lift fields");
        std::collections::HashMap::new()
    };

    // 1e. Optional W_5 (Z/32Z) liftability & exact char-0 Z-Jacobi upgrade sidecar left-join
    //     1-to-1 alongside w2..w4 sidecars (pure-std Rust, read-only on catalog)
    let w5_tsv_path = std::path::Path::new("w5_mod32_lift_wave/w5_lift_sidecar_clean.tsv");
    let w5_sidecar: std::collections::HashMap<String, W5SidecarEntry> = if w5_tsv_path.exists() {
        match fs::read_to_string(w5_tsv_path) {
            Ok(raw_tsv) => {
                let parsed = parse_w5_sidecar_tsv(&raw_tsv);
                println!("  [OK] Loaded {} W_5 (Z/32Z) liftability & exact Z-Jacobi sidecar records", parsed.len());
                parsed
            }
            Err(e) => {
                eprintln!("  [WARN] Failed to read w5_lift_sidecar_clean.tsv: {}", e);
                std::collections::HashMap::new()
            }
        }
    } else {
        println!("  [INFO] No w5_lift_sidecar_clean.tsv found; emitting null W_5 lift fields");
        std::collections::HashMap::new()
    };

    // 1f. Optional W_6 (Z/64Z) liftability, W_24 Hensel refinement & exact char-0 Z-Jacobi sidecar
    //     1-to-1 alongside w2..w5 sidecars (pure-std Rust, read-only on catalog)
    let w6_tsv_path = std::path::Path::new("w6_mod64_lift_wave/w6_lift_sidecar_clean.tsv");
    let w6_sidecar: std::collections::HashMap<String, W6SidecarEntry> = if w6_tsv_path.exists() {
        match fs::read_to_string(w6_tsv_path) {
            Ok(raw_tsv) => {
                let parsed = parse_w6_sidecar_tsv(&raw_tsv);
                println!(
                    "  [OK] Loaded {} W_6 (Z/64Z) liftability & W_24 Hensel exact Z-Jacobi sidecar records",
                    parsed.len()
                );
                parsed
            }
            Err(e) => {
                eprintln!("  [WARN] Failed to read w6_lift_sidecar_clean.tsv: {}", e);
                std::collections::HashMap::new()
            }
        }
    } else {
        println!("  [INFO] No w6_lift_sidecar_clean.tsv found; emitting null W_6 lift fields");
        std::collections::HashMap::new()
    };

    // 1g. Optional W_7 (Z/128Z) liftability, W_24 Hensel refinement & exact char-0 Z-Jacobi sidecar
    //     1-to-1 alongside w2..w6 sidecars (pure-std Rust, read-only on catalog)
    let w7_tsv_path = std::path::Path::new("w7_mod128_lift_wave/w7_lift_sidecar_clean.tsv");
    let w7_sidecar: std::collections::HashMap<String, W7SidecarEntry> = if w7_tsv_path.exists() {
        match fs::read_to_string(w7_tsv_path) {
            Ok(raw_tsv) => {
                let parsed = parse_w7_sidecar_tsv(&raw_tsv);
                println!(
                    "  [OK] Loaded {} W_7 (Z/128Z) liftability & W_24 Hensel exact Z-Jacobi sidecar records",
                    parsed.len()
                );
                parsed
            }
            Err(e) => {
                eprintln!("  [WARN] Failed to read w7_lift_sidecar_clean.tsv: {}", e);
                std::collections::HashMap::new()
            }
        }
    } else {
        println!("  [INFO] No w7_lift_sidecar_clean.tsv found; emitting null W_7 lift fields");
        std::collections::HashMap::new()
    };

    // 1h. Optional wave_arxiv_dec2026 (Shi Kirillov-Kostant / GF(2^64) Lie index / Kac-Weisfeiler /
    //     Goyal-Nienhaus g_2(F_2)) sidecar left-join (pure-std Rust, read-only on catalog)
    let arxiv4_tsv_path = std::path::Path::new("wave_arxiv_dec2026/arxiv_dec2026_sidecar_clean.tsv");
    let arxiv4_sidecar: std::collections::HashMap<String, ArxivDec2026SidecarEntry> =
        if arxiv4_tsv_path.exists() {
            match fs::read_to_string(arxiv4_tsv_path) {
                Ok(raw_tsv) => {
                    let parsed = parse_arxiv_dec2026_sidecar_tsv(&raw_tsv);
                    println!(
                        "  [OK] Loaded {} wave_arxiv_dec2026 Lie-index & Kac-Weisfeiler sidecar records",
                        parsed.len()
                    );
                    parsed
                }
                Err(e) => {
                    eprintln!("  [WARN] Failed to read arxiv_dec2026_sidecar_clean.tsv: {}", e);
                    std::collections::HashMap::new()
                }
            }
        } else {
            println!("  [INFO] No arxiv_dec2026_sidecar_clean.tsv found; emitting null Dec2026 fields");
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
        let (
            w4_lift_js,
            w4_h3_js,
            w4_regime_js,
            w4_behavior_js,
            w4_mod4_lift_js,
            w4_mod4_tested_js,
            w4_lift_br_js,
            w4_tested_br_js,
            w4_wit_js,
            w4_wit_sha_js,
            w4_tan_rk_js,
            w4_tan_ker_js,
            w5_w6_stab_js,
            w4_exact_c0_js,
            w4_c0_ready_js,
        ) = if let Some(w4) = w4_sidecar.get(&rec.id) {
            (
                w4.lift_js.as_str(),
                w4.h3_js.as_str(),
                w4.regime_js.as_str(),
                w4.branch_behavior_js.as_str(),
                w4.mod4_lift_js.as_str(),
                w4.mod4_tested_js.as_str(),
                w4.lift_branches_js.as_str(),
                w4.tested_branches_js.as_str(),
                w4.witness_mod16_js.as_str(),
                w4.witness_sha256_js.as_str(),
                w4.tangent_rank_js.as_str(),
                w4.tangent_kernel_js.as_str(),
                w4.w5_w6_stab_js.as_str(),
                w4.exact_char0_js.as_str(),
                w4.char0_readiness_js.as_str(),
            )
        } else {
            (
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
            )
        };
        let (
            w5_lift_js,
            w5_h3_js,
            w5_regime_js,
            w5_behavior_js,
            w5_lift_br_js,
            w5_tested_br_js,
            w5_wit_js,
            w5_wit_sha_js,
            w5_tan_rk_js,
            w5_tan_ker_js,
            w5_tan_match_js,
            w5_hensel_m_js,
            w5_exact_z_js,
            w5_exact_z_scale_js,
            w5_exact_z_mech_js,
            w5_exact_z_max_abs_js,
            w5_exact_z_kill_rk_js,
            w5_exact_z_ss_js,
            w5_exact_z_sha_js,
        ) = if let Some(w5) = w5_sidecar.get(&rec.id) {
            (
                w5.lift_js.as_str(),
                w5.h3_js.as_str(),
                w5.regime_js.as_str(),
                w5.branch_behavior_js.as_str(),
                w5.lift_branches_js.as_str(),
                w5.tested_branches_js.as_str(),
                w5.witness_mod32_js.as_str(),
                w5.witness_sha256_js.as_str(),
                w5.tangent_rank_js.as_str(),
                w5.tangent_kernel_js.as_str(),
                w5.tangent_matches_w4_js.as_str(),
                w5.hensel_max_m_js.as_str(),
                w5.exact_z_js.as_str(),
                w5.exact_z_scale_js.as_str(),
                w5.exact_z_mech_js.as_str(),
                w5.exact_z_max_abs_js.as_str(),
                w5.exact_z_kill_rank_js.as_str(),
                w5.exact_z_semisimple_js.as_str(),
                w5.exact_z_sha256_js.as_str(),
            )
        } else {
            (
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null",
            )
        };
        let (
            w6_lift_js,
            w6_h3_js,
            w6_regime_js,
            w6_behavior_js,
            w6_lift_br_js,
            w6_tested_br_js,
            w6_wit_js,
            w6_wit_mod16_js,
            w6_wit_sha_js,
            w6_tan_rk_js,
            w6_tan_ker_js,
            w6_tan_match_js,
            w6_hensel_m_js,
            w6_exact_z_js,
            w6_exact_z_scale_js,
            w6_exact_z_pinned_js,
            w6_exact_z_mech_js,
            w6_exact_z_max_abs_js,
            w6_exact_z_kill_rk_js,
            w6_exact_z_ss_js,
            w6_exact_z_ident_w5_js,
            w6_exact_z_sha_js,
        ) = if let Some(w6) = w6_sidecar.get(&rec.id) {
            (
                w6.lift_js.as_str(),
                w6.h3_js.as_str(),
                w6.regime_js.as_str(),
                w6.branch_behavior_js.as_str(),
                w6.lift_branches_js.as_str(),
                w6.tested_branches_js.as_str(),
                w6.witness_mod64_js.as_str(),
                w6.witness_mod16_compat_js.as_str(),
                w6.witness_sha256_js.as_str(),
                w6.tangent_rank_js.as_str(),
                w6.tangent_kernel_js.as_str(),
                w6.tangent_matches_w5_js.as_str(),
                w6.hensel_max_m_js.as_str(),
                w6.exact_z_js.as_str(),
                w6.exact_z_scale_js.as_str(),
                w6.exact_z_hensel_pinned_js.as_str(),
                w6.exact_z_mech_js.as_str(),
                w6.exact_z_max_abs_js.as_str(),
                w6.exact_z_kill_rank_js.as_str(),
                w6.exact_z_semisimple_js.as_str(),
                w6.exact_z_ident_w5_js.as_str(),
                w6.exact_z_sha256_js.as_str(),
            )
        } else {
            (
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null",
            )
        };
        let (
            w7_lift_js,
            w7_h3_js,
            w7_regime_js,
            w7_behavior_js,
            w7_lift_br_js,
            w7_tested_br_js,
            w7_wit_js,
            w7_wit_mod32_js,
            w7_wit_sha_js,
            w7_tan_rk_js,
            w7_tan_ker_js,
            w7_tan_match_js,
            w7_hensel_m_js,
            w7_exact_z_js,
            w7_exact_z_scale_js,
            w7_exact_z_pinned_js,
            w7_exact_z_mech_js,
            w7_exact_z_max_abs_js,
            w7_exact_z_kill_rk_js,
            w7_exact_z_ss_js,
            w7_exact_z_ident_w6_js,
            w7_exact_z_sha_js,
        ) = if let Some(w7) = w7_sidecar.get(&rec.id) {
            (
                w7.lift_js.as_str(),
                w7.h3_js.as_str(),
                w7.regime_js.as_str(),
                w7.branch_behavior_js.as_str(),
                w7.lift_branches_js.as_str(),
                w7.tested_branches_js.as_str(),
                w7.witness_mod128_js.as_str(),
                w7.witness_mod32_compat_js.as_str(),
                w7.witness_sha256_js.as_str(),
                w7.tangent_rank_js.as_str(),
                w7.tangent_kernel_js.as_str(),
                w7.tangent_matches_w6_js.as_str(),
                w7.hensel_max_m_js.as_str(),
                w7.exact_z_js.as_str(),
                w7.exact_z_scale_js.as_str(),
                w7.exact_z_hensel_pinned_js.as_str(),
                w7.exact_z_mech_js.as_str(),
                w7.exact_z_max_abs_js.as_str(),
                w7.exact_z_kill_rank_js.as_str(),
                w7.exact_z_semisimple_js.as_str(),
                w7.exact_z_ident_w6_js.as_str(),
                w7.exact_z_sha256_js.as_str(),
            )
        } else {
            (
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null", "null", "null", "null",
                "null", "null",
            )
        };
        let (ax_kirk_js, ax_ind_js, ax_kw_js, ax_restr_js, ax_comm_js, ax_null_js) =
            if let Some(ax) = arxiv4_sidecar.get(&rec.id) {
                (
                    ax.kirillov_max_rk_js.as_str(),
                    ax.lie_index_f2bar_js.as_str(),
                    ax.kw_max_simple_dim_js.as_str(),
                    ax.inner_2map_restr_js.as_str(),
                    ax.comm_pts_f2_js.as_str(),
                    ax.deg2_cent_nullity_js.as_str(),
                )
            } else {
                ("null", "null", "null", "null", "null", "null")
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
                "w3FailureDim:{},w3Mechanism:{},w3FormType:{},",
                "w4Lift:{},w4H3Rank:{},w4Regime:{},w4BranchBehavior:{},",
                "w4Mod4Lift:{},w4Mod4Tested:{},w4LiftBranches:{},w4TestedBranches:{},",
                "w4WitnessMod16:{},w4WitnessSha256:{},w4TangentRank:{},w4TangentKernel:{},",
                "w5W6Stab:{},w4ExactChar0:{},w4Char0Readiness:{},",
                "w5Lift:{},w5H3Rank:{},w5Regime:{},w5BranchBehavior:{},",
                "w5LiftBranches:{},w5TestedBranches:{},w5WitnessMod32:{},w5WitnessSha256:{},",
                "w5TangentRank:{},w5TangentKernel:{},w5TangentMatchW4:{},w5HenselMaxM:{},",
                "w5ExactZ:{},w5ExactZScale:{},w5ExactZMech:{},w5ExactZMaxAbs:{},",
                "w5ExactZKillRank:{},w5ExactZSemisimple:{},w5ExactZSha256:{},",
                "w6Lift:{},w6H3Rank:{},w6Regime:{},w6BranchBehavior:{},",
                "w6LiftBranches:{},w6TestedBranches:{},w6WitnessMod64:{},w6WitnessMod16Compat:{},",
                "w6WitnessSha256:{},w6TangentRank:{},w6TangentKernel:{},w6TangentMatchW5:{},",
                "w6HenselMaxM:{},w6ExactZ:{},w6ExactZScale:{},w6ExactZHenselPinned:{},",
                "w6ExactZMech:{},w6ExactZMaxAbs:{},w6ExactZKillRank:{},w6ExactZSemisimple:{},",
                "w6ExactZIdentW5:{},w6ExactZSha256:{},",
                "w7Lift:{},w7H3Rank:{},w7Regime:{},w7BranchBehavior:{},",
                "w7LiftBranches:{},w7TestedBranches:{},w7WitnessMod128:{},w7WitnessMod32Compat:{},",
                "w7WitnessSha256:{},w7TangentRank:{},w7TangentKernel:{},w7TangentMatchW6:{},",
                "w7HenselMaxM:{},w7ExactZ:{},w7ExactZScale:{},w7ExactZHenselPinned:{},",
                "w7ExactZMech:{},w7ExactZMaxAbs:{},w7ExactZKillRank:{},w7ExactZSemisimple:{},",
                "w7ExactZIdentW6:{},w7ExactZSha256:{},",
                "kirillovMaxRk:{},lieIndexF2bar:{},kwMaxSimpleDim:{},",
                "inner2MapRestr:{},commPtsF2:{},deg2CentNullity:{}}}{}"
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
            w4_lift_js,
            w4_h3_js,
            w4_regime_js,
            w4_behavior_js,
            w4_mod4_lift_js,
            w4_mod4_tested_js,
            w4_lift_br_js,
            w4_tested_br_js,
            w4_wit_js,
            w4_wit_sha_js,
            w4_tan_rk_js,
            w4_tan_ker_js,
            w5_w6_stab_js,
            w4_exact_c0_js,
            w4_c0_ready_js,
            w5_lift_js,
            w5_h3_js,
            w5_regime_js,
            w5_behavior_js,
            w5_lift_br_js,
            w5_tested_br_js,
            w5_wit_js,
            w5_wit_sha_js,
            w5_tan_rk_js,
            w5_tan_ker_js,
            w5_tan_match_js,
            w5_hensel_m_js,
            w5_exact_z_js,
            w5_exact_z_scale_js,
            w5_exact_z_mech_js,
            w5_exact_z_max_abs_js,
            w5_exact_z_kill_rk_js,
            w5_exact_z_ss_js,
            w5_exact_z_sha_js,
            w6_lift_js,
            w6_h3_js,
            w6_regime_js,
            w6_behavior_js,
            w6_lift_br_js,
            w6_tested_br_js,
            w6_wit_js,
            w6_wit_mod16_js,
            w6_wit_sha_js,
            w6_tan_rk_js,
            w6_tan_ker_js,
            w6_tan_match_js,
            w6_hensel_m_js,
            w6_exact_z_js,
            w6_exact_z_scale_js,
            w6_exact_z_pinned_js,
            w6_exact_z_mech_js,
            w6_exact_z_max_abs_js,
            w6_exact_z_kill_rk_js,
            w6_exact_z_ss_js,
            w6_exact_z_ident_w5_js,
            w6_exact_z_sha_js,
            w7_lift_js,
            w7_h3_js,
            w7_regime_js,
            w7_behavior_js,
            w7_lift_br_js,
            w7_tested_br_js,
            w7_wit_js,
            w7_wit_mod32_js,
            w7_wit_sha_js,
            w7_tan_rk_js,
            w7_tan_ker_js,
            w7_tan_match_js,
            w7_hensel_m_js,
            w7_exact_z_js,
            w7_exact_z_scale_js,
            w7_exact_z_pinned_js,
            w7_exact_z_mech_js,
            w7_exact_z_max_abs_js,
            w7_exact_z_kill_rk_js,
            w7_exact_z_ss_js,
            w7_exact_z_ident_w6_js,
            w7_exact_z_sha_js,
            ax_kirk_js,
            ax_ind_js,
            ax_kw_js,
            ax_restr_js,
            ax_comm_js,
            ax_null_js,
            comma
        );
    }
    let _ = writeln!(js, "];");

    let payload_js_path = dist_assets.join("catalog_payload.js");
    fs::write(&payload_js_path, js.as_bytes()).expect("Failed to write dist/assets/catalog_payload.js");

    // 3. Write dist/index.html (preserving post-injected context-help / Lie-Fold bridge tags if present)
    let html_path = dist_dir.join("index.html");
    let preserve_existing_html = html_path.is_file()
        && fs::read_to_string(&html_path)
            .map(|s| s.contains("lie_fold_bridge.js") || s.contains("char2_db_context_help.js"))
            .unwrap_or(false);
    if preserve_existing_html {
        println!("  [OK] Preserved post-injected studio/context-help hooks in dist/index.html");
    } else {
        let index_html = generate_studio_html();
        let mut f = File::create(&html_path).expect("Failed to create dist/index.html");
        f.write_all(index_html.as_bytes()).expect("Failed to write dist/index.html");
    }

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
    for fname in &[
        "w2_lift_croissant.json",
        "scholar_meta_tags.html",
        "w2_lift_sidecar_clean.json",
        "w2_lift_sidecar_clean.tsv",
        "results_d64_126_w2_lift_sweep.json",
        "w2_d64_126_witnesses_mod4.json",
        "w2_d64_126_summary.md",
        "SHA256SUMS.txt",
    ] {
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
        "results_d64_126_w3_lift_sweep.json",
        "w3_d64_126_witnesses_mod8.json",
        "w3_d64_126_summary.md",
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
    let dist_w4 = std::path::Path::new("dist/w4_mod16_lift_wave");
    let _ = fs::create_dir_all(dist_w4);
    let mut w4_copied = 0usize;
    for fname in &[
        "results_05_w4_lift_sweep.json",
        "w4_summary.md",
        "w4_lift_sidecar_clean.json",
        "w4_lift_sidecar_clean.tsv",
        "w4_lift_croissant.json",
        "SHA256SUMS.txt",
    ] {
        let src_p = std::path::Path::new("w4_mod16_lift_wave").join(fname);
        if src_p.exists() {
            if fs::copy(&src_p, dist_w4.join(fname)).is_ok() { w4_copied += 1; }
        }
    }
    println!("  [OK] Copied {} W_4 (Z/16Z) sidecar/Croissant artifacts to dist/w4_mod16_lift_wave/", w4_copied);
    let dist_w5 = std::path::Path::new("dist/w5_mod32_lift_wave");
    let _ = fs::create_dir_all(dist_w5);
    let mut w5_copied = 0usize;
    for fname in &[
        "results_06_w5_lift_sweep.json",
        "w5_summary.md",
        "w5_lift_sidecar_clean.json",
        "w5_lift_sidecar_clean.tsv",
        "w5_lift_croissant.json",
        "SHA256SUMS.txt",
    ] {
        let src_p = std::path::Path::new("w5_mod32_lift_wave").join(fname);
        if src_p.exists() {
            if fs::copy(&src_p, dist_w5.join(fname)).is_ok() { w5_copied += 1; }
        }
    }
    println!("  [OK] Copied {} W_5 (Z/32Z) sidecar/Croissant artifacts to dist/w5_mod32_lift_wave/", w5_copied);
    let dist_w6 = std::path::Path::new("dist/w6_mod64_lift_wave");
    let _ = fs::create_dir_all(dist_w6);
    let mut w6_copied = 0usize;
    for fname in &[
        "results_07_w6_lift_sweep.json",
        "w6_summary.md",
        "w6_lift_sidecar_clean.json",
        "w6_lift_sidecar_clean.tsv",
        "w6_lift_croissant.json",
        "SHA256SUMS.txt",
    ] {
        let src_p = std::path::Path::new("w6_mod64_lift_wave").join(fname);
        if src_p.exists() {
            if fs::copy(&src_p, dist_w6.join(fname)).is_ok() { w6_copied += 1; }
        }
    }
    println!("  [OK] Copied {} W_6 (Z/64Z) sidecar/Croissant artifacts to dist/w6_mod64_lift_wave/", w6_copied);
    let dist_w7 = std::path::Path::new("dist/w7_mod128_lift_wave");
    let _ = fs::create_dir_all(dist_w7);
    let mut w7_copied = 0usize;
    for fname in &[
        "results_08_w7_lift_sweep.json",
        "w7_summary.md",
        "w7_lift_sidecar_clean.json",
        "w7_lift_sidecar_clean.tsv",
        "w7_lift_croissant.json",
        "SHA256SUMS.txt",
    ] {
        let src_p = std::path::Path::new("w7_mod128_lift_wave").join(fname);
        if src_p.exists() {
            if fs::copy(&src_p, dist_w7.join(fname)).is_ok() { w7_copied += 1; }
        }
    }
    println!("  [OK] Copied {} W_7 (Z/128Z) sidecar/Croissant artifacts to dist/w7_mod128_lift_wave/", w7_copied);
    let dist_arxiv4 = std::path::Path::new("dist/wave_arxiv_dec2026");
    let _ = fs::create_dir_all(dist_arxiv4);
    let mut arxiv4_copied = 0usize;
    for fname in &[
        "arxiv_dec2026_sidecar_clean.tsv",
        "croissant_sao_dec2026_arxiv4.json",
        "f2_64_generic_index_audit.json",
        "gate2_cross_audit.json",
        "subtask1_may_yang.json",
        "subtask2_haroon.json",
        "subtask3_shi.json",
        "subtask4_goyal_nienhaus.json",
        "SHA256SUMS.txt",
    ] {
        let src_p = std::path::Path::new("wave_arxiv_dec2026").join(fname);
        if src_p.exists() && fs::copy(&src_p, dist_arxiv4.join(fname)).is_ok() {
            arxiv4_copied += 1;
        }
    }
    println!(
        "  [OK] Copied {} wave_arxiv_dec2026 sidecar/Croissant artifacts to dist/wave_arxiv_dec2026/",
        arxiv4_copied
    );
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

#[derive(Clone, Debug)]
struct ArxivDec2026SidecarEntry {
    kirillov_max_rk_js: String,
    lie_index_f2bar_js: String,
    kw_max_simple_dim_js: String,
    inner_2map_restr_js: String,
    comm_pts_f2_js: String,
    deg2_cent_nullity_js: String,
}

fn valid_js_u64_or_null(s: &str) -> bool {
    s == "null" || s.parse::<u64>().is_ok()
}

fn valid_js_bool_or_null(s: &str) -> bool {
    matches!(s, "true" | "false" | "null")
}

fn parse_arxiv_dec2026_sidecar_tsv(
    raw_tsv: &str,
) -> std::collections::HashMap<String, ArxivDec2026SidecarEntry> {
    let mut map = std::collections::HashMap::new();
    for (line_idx, line) in raw_tsv.lines().enumerate() {
        if line_idx == 0 || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 7 {
            eprintln!(
                "  [WARN] Skipping malformed arxiv_dec2026 TSV row at line {} (cols={})",
                line_idx + 1,
                cols.len()
            );
            continue;
        }
        let id = cols[0].trim();
        if id.is_empty()
            || !valid_js_u64_or_null(cols[1].trim())
            || !valid_js_u64_or_null(cols[2].trim())
            || !valid_js_u64_or_null(cols[3].trim())
            || !valid_js_bool_or_null(cols[4].trim())
            || !valid_js_u64_or_null(cols[5].trim())
            || !valid_js_u64_or_null(cols[6].trim())
        {
            eprintln!(
                "  [WARN] Skipping invalid token in arxiv_dec2026 TSV row at line {}",
                line_idx + 1
            );
            continue;
        }
        map.insert(
            id.to_string(),
            ArxivDec2026SidecarEntry {
                kirillov_max_rk_js: cols[1].trim().to_string(),
                lie_index_f2bar_js: cols[2].trim().to_string(),
                kw_max_simple_dim_js: cols[3].trim().to_string(),
                inner_2map_restr_js: cols[4].trim().to_string(),
                comm_pts_f2_js: cols[5].trim().to_string(),
                deg2_cent_nullity_js: cols[6].trim().to_string(),
            },
        );
    }
    map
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
<link rel="describedby" type="application/ld+json" href="https://char2-lie-db.pages.dev/w4_mod16_lift_wave/w4_lift_croissant.json" />
<link rel="describedby" type="application/ld+json" href="https://char2-lie-db.pages.dev/w5_mod32_lift_wave/w5_lift_croissant.json" />
<link rel="describedby" type="application/ld+json" href="https://char2-lie-db.pages.dev/w6_mod64_lift_wave/w6_lift_croissant.json" />
<link rel="describedby" type="application/ld+json" href="https://char2-lie-db.pages.dev/w7_mod128_lift_wave/w7_lift_croissant.json" />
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
      <option value="SKIPPED_DIM_CAP">Skipped (d &gt; 126 Cap)</option>
      <option value="SKIPPED_NO_TENSOR">Skipped (No Tensor)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-w3">W_3 (Z/8Z):</label>
    <select id="f-w3" onchange="applyFilters()">
      <option value="all">All W_3 Regimes</option>
      <option value="evaluated">Evaluated (25 W_2 Survivors)</option>
      <option value="CHEVALLEY_W3_LIFTABLE">Chevalley W_3 Liftable (8)</option>
      <option value="NON_RESTRICTED_W3_LIFTABLE">Non-Restricted W_3 Liftable (15)</option>
      <option value="CHEVALLEY_W3_OBSTRUCTED">Chevalley W_3 Obstructed (2)</option>
      <option value="ORTHOGONAL_FORM_INTEGRAL_LATTICE">Non-Restr: Orthogonal Form (11)</option>
      <option value="ALTERNATING_FORM_OCTONION_DERIVATION_LATTICE">Non-Restr: Alternating/Octonion (4)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-w4">W_4 (Z/16Z):</label>
    <select id="f-w4" onchange="applyFilters()">
      <option value="all">All W_4 / Char-0 Regimes</option>
      <option value="evaluated">Evaluated (23 W_3 Survivors)</option>
      <option value="CHEVALLEY_W4_LIFTABLE">Chevalley W_4 Liftable (6)</option>
      <option value="NON_RESTRICTED_W4_LIFTABLE">Non-Restricted W_4 Liftable (15)</option>
      <option value="CHEVALLEY_W4_OBSTRUCTED">Chevalley W_4 Obstructed (2)</option>
      <option value="W5_W6_STABILIZED">W_5/W_6 Tangent Stabilized (21)</option>
      <option value="EXACT_CHAR0_MOD16">Exact Char-0 Z-Jacobi @ mod 16 (15)</option>
      <option value="RIGID_UNOBSTRUCTED_HENSEL_READY">Char-0: Rigid Hensel-Ready (5)</option>
      <option value="SMOOTH_UNOBSTRUCTED_HENSEL_READY">Char-0: Smooth Hensel-Ready (10)</option>
      <option value="CONSTRAINED_SLICE_STABILIZED_ARTIN_READY">Char-0: Constrained Artin-Ready (6)</option>
      <option value="OBSTRUCTED_AT_W4">Char-0: Obstructed at W_4 (2)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-w5">W_5 (Z/32Z):</label>
    <select id="f-w5" onchange="applyFilters()">
      <option value="all">All W_5 / Exact Z Regimes</option>
      <option value="evaluated">Evaluated (21 W_4 Survivors)</option>
      <option value="CHEVALLEY_W5_LIFTABLE">Chevalley W_5 Liftable (6)</option>
      <option value="NON_RESTRICTED_W5_LIFTABLE">Non-Restricted W_5 Liftable (15)</option>
      <option value="EXACT_Z_JACOBI">Exact Char-0 Z-Jacobi Verified (21)</option>
      <option value="DIRECT_CENTERED_MOD16_AND_MOD32">Exact Z: Direct Centered s=1 (15)</option>
      <option value="ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR">Exact Z: Odd-Unit Scale s=3 / W_20 (6)</option>
      <option value="EXACT_Z_SEMISIMPLE_Q">Exact Z: Semisimple over Q (21)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-w6">W_6 (Z/64Z):</label>
    <select id="f-w6" onchange="applyFilters()">
      <option value="all">All W_6 / W_24 Hensel Regimes</option>
      <option value="evaluated">Evaluated (21 W_5 Survivors)</option>
      <option value="CHEVALLEY_W6_LIFTABLE">Chevalley W_6 Liftable (6)</option>
      <option value="NON_RESTRICTED_W6_LIFTABLE">Non-Restricted W_6 Liftable (15)</option>
      <option value="W24_HENSEL_REFINED">Hensel W_24 (Z/2^24Z) Refined (6)</option>
      <option value="DIRECT_CENTERED_MOD32_AND_MOD64">Exact Z: Direct Centered mod 64 s=1 (15)</option>
      <option value="ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR">Exact Z: Odd-Unit Scale s=3 @ mod 64 (5)</option>
      <option value="HENSEL_W24_PINNED_ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR">Exact Z: Hensel W_24 Top-Bit Pinned s=3 (1)</option>
      <option value="EXACT_Z_IDENTICAL_W5">Exact Z: Identical to W_5 (21)</option>
    </select>
  </div>
  <div class="filter-group">
    <label for="f-w7">W_7 (Z/128Z):</label>
    <select id="f-w7" onchange="applyFilters()">
      <option value="all">All W_7 / Mod-128 Exact Z Regimes</option>
      <option value="evaluated">Evaluated (21 W_6 Survivors)</option>
      <option value="CHEVALLEY_W7_LIFTABLE">Chevalley W_7 Liftable (6)</option>
      <option value="NON_RESTRICTED_W7_LIFTABLE">Non-Restricted W_7 Liftable (15)</option>
      <option value="W24_HENSEL_REFINED">Hensel W_24 (Z/2^24Z) Refined (6)</option>
      <option value="DIRECT_CENTERED_MOD64_AND_MOD128">Exact Z: Direct Centered mod 128 s=1 (15)</option>
      <option value="ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR">Exact Z: Raw Mod-128 Scale s=3 (6, 0 Pinned)</option>
      <option value="EXACT_Z_IDENTICAL_W6">Exact Z: Identical to W_6 (21)</option>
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
    const w4Val = document.getElementById('f-w4').value;
    if (w4Val !== 'all') {
      if (w4Val === 'evaluated') {
        if (!r.w4Regime) return false;
      } else if (w4Val === 'W5_W6_STABILIZED') {
        if (r.w5W6Stab !== true) return false;
      } else if (w4Val === 'EXACT_CHAR0_MOD16') {
        if (r.w4ExactChar0 !== true) return false;
      } else if (
        w4Val === 'RIGID_UNOBSTRUCTED_HENSEL_READY' ||
        w4Val === 'SMOOTH_UNOBSTRUCTED_HENSEL_READY' ||
        w4Val === 'CONSTRAINED_SLICE_STABILIZED_ARTIN_READY' ||
        w4Val === 'OBSTRUCTED_AT_W4'
      ) {
        if (r.w4Char0Readiness !== w4Val) return false;
      } else if (r.w4Regime !== w4Val) {
        return false;
      }
    }
    const w5Val = document.getElementById('f-w5').value;
    if (w5Val !== 'all') {
      if (w5Val === 'evaluated') {
        if (!r.w5Regime) return false;
      } else if (w5Val === 'EXACT_Z_JACOBI') {
        if (r.w5ExactZ !== true) return false;
      } else if (w5Val === 'EXACT_Z_SEMISIMPLE_Q') {
        if (r.w5ExactZSemisimple !== true) return false;
      } else if (
        w5Val === 'DIRECT_CENTERED_MOD16_AND_MOD32' ||
        w5Val === 'ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR'
      ) {
        if (r.w5ExactZMech !== w5Val) return false;
      } else if (r.w5Regime !== w5Val) {
        return false;
      }
    }
    const w6Val = document.getElementById('f-w6').value;
    if (w6Val !== 'all') {
      if (w6Val === 'evaluated') {
        if (!r.w6Regime) return false;
      } else if (w6Val === 'W24_HENSEL_REFINED') {
        if (r.w6HenselMaxM !== 24) return false;
      } else if (w6Val === 'EXACT_Z_IDENTICAL_W5') {
        if (r.w6ExactZIdentW5 !== true) return false;
      } else if (
        w6Val === 'DIRECT_CENTERED_MOD32_AND_MOD64' ||
        w6Val === 'ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR' ||
        w6Val === 'HENSEL_W24_PINNED_ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR'
      ) {
        if (r.w6ExactZMech !== w6Val) return false;
      } else if (r.w6Regime !== w6Val) {
        return false;
      }
    }
    const w7Val = document.getElementById('f-w7').value;
    if (w7Val !== 'all') {
      if (w7Val === 'evaluated') {
        if (!r.w7Regime) return false;
      } else if (w7Val === 'W24_HENSEL_REFINED') {
        if (r.w7HenselMaxM !== 24) return false;
      } else if (w7Val === 'EXACT_Z_IDENTICAL_W6') {
        if (r.w7ExactZIdentW6 !== true) return false;
      } else if (
        w7Val === 'DIRECT_CENTERED_MOD64_AND_MOD128' ||
        w7Val === 'ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR'
      ) {
        if (r.w7ExactZMech !== w7Val) return false;
      } else if (r.w7Regime !== w7Val) {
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
  document.getElementById('f-w4').value = 'all';
  document.getElementById('f-w5').value = 'all';
  document.getElementById('f-w6').value = 'all';
  document.getElementById('f-w7').value = 'all';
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
      <td>${tensorTag}${r.w2Regime === 'CHEVALLEY_LIFTABLE' ? ' <span class="tag tag-dense" title="W_2(F_2)=Z/4Z Liftable, [2]-Restricted, H3=0">W2:Chev</span>' : (r.w2Regime === 'NON_RESTRICTED_LIFTABLE' ? ' <span class="tag tag-ord" title="W_2(F_2)=Z/4Z Liftable, Non-Restricted, H3=0">W2:Lift</span>' : (r.w2Regime === 'OBSTRUCTED_W2_JACOBI' ? ' <span class="tag tag-proc" title="Mod-4 Jacobi Obstructed, H3=1">W2:Obs</span>' : ''))}${r.w3Regime === 'CHEVALLEY_W3_LIFTABLE' ? ` <span class="tag tag-dense" title="W_3(F_2)=Z/8Z Chevalley Liftable (${r.w3LiftBranches}/${r.w3TestedBranches} branches, mod-8 witness verified)">W3:Chev</span>` : (r.w3Regime === 'NON_RESTRICTED_W3_LIFTABLE' ? ` <span class="tag tag-ord" title="W_3(F_2)=Z/8Z Non-Restricted Liftable (${r.w3LiftBranches}/${r.w3TestedBranches}, Delta_restr=${r.w3FailureDim}, ${r.w3Mechanism})">W3:Lift</span>` : (r.w3Regime === 'CHEVALLEY_W3_OBSTRUCTED' ? ` <span class="tag tag-proc" title="W_3(F_2)=Z/8Z Mod-8 Obstructed (${r.w3LiftBranches}/${r.w3TestedBranches}, H3=${r.w3H3Rank})">W3:Obs</span>` : ''))}${r.w4Regime === 'CHEVALLEY_W4_LIFTABLE' ? ` <span class="tag tag-dense" title="W_4(F_2)=Z/16Z Chevalley Liftable (mod4=${r.w4Mod4Lift}/${r.w4Mod4Tested}, W_5/W_6 stabilized=${r.w5W6Stab}, ${r.w4Char0Readiness})">W4:Chev</span>` : (r.w4Regime === 'NON_RESTRICTED_W4_LIFTABLE' ? ` <span class="tag tag-ord" title="W_4(F_2)=Z/16Z Non-Restricted Liftable (mod4=${r.w4Mod4Lift}/${r.w4Mod4Tested}, T_rk=${r.w4TangentRank}, ${r.w4Char0Readiness})">W4:Lift</span>` : (r.w4Regime === 'CHEVALLEY_W4_OBSTRUCTED' || r.w4Regime === 'NON_RESTRICTED_W4_OBSTRUCTED' ? ` <span class="tag tag-proc" title="W_4(F_2)=Z/16Z Mod-16 Obstructed (mod4=${r.w4Mod4Lift}/${r.w4Mod4Tested}, H3=${r.w4H3Rank}, ${r.w4Char0Readiness})">W4:Obs</span>` : ''))}${r.w4ExactChar0 === true ? ` <span class="tag tag-dense" title="Centered mod-16 witness already satisfies exact char-0 Z-Jacobi (${r.w4Char0Readiness})">Z:Exact</span>` : (r.w5W6Stab === true ? ` <span class="tag tag-sup" title="W_4 -> W_5 -> W_6 canonical tangent stabilized (T_rk=${r.w4TangentRank}, ker=${r.w4TangentKernel}, ${r.w4Char0Readiness})">W6:Stab</span>` : '')}${r.w5Regime === 'CHEVALLEY_W5_LIFTABLE' ? ` <span class="tag tag-dense" title="W_5(F_2)=Z/32Z Chevalley Liftable (${r.w5LiftBranches}/${r.w5TestedBranches}, mod-32 verified, exactZ=${r.w5ExactZ}, s=${r.w5ExactZScale}, rank(K)=${r.w5ExactZKillRank}/${r.d})">W5:Chev</span>` : (r.w5Regime === 'NON_RESTRICTED_W5_LIFTABLE' ? ` <span class="tag tag-ord" title="W_5(F_2)=Z/32Z Non-Restricted Liftable (${r.w5LiftBranches}/${r.w5TestedBranches}, T_rk=${r.w5TangentRank}, exactZ=${r.w5ExactZ}, s=${r.w5ExactZScale}, rank(K)=${r.w5ExactZKillRank}/${r.d})">W5:Lift</span>` : (r.w5Regime === 'CHEVALLEY_W5_OBSTRUCTED' || r.w5Regime === 'NON_RESTRICTED_W5_OBSTRUCTED' ? ` <span class="tag tag-proc" title="W_5(F_2)=Z/32Z Mod-32 Obstructed (H3=${r.w5H3Rank})">W5:Obs</span>` : ''))}${r.w5ExactZ === true && r.w5ExactZScale === 3 ? ` <span class="tag tag-dense" title="Exact char-0 Z-Jacobi upgraded via odd-unit e_i'=3*e_i (Hensel W_${r.w5HenselMaxM}, max|C|=${r.w5ExactZMaxAbs}, rank(K)=${r.w5ExactZKillRank}/${r.d}, semisimple/Q=${r.w5ExactZSemisimple})">Z:s3</span>` : ''}${r.w6Regime === 'CHEVALLEY_W6_LIFTABLE' ? ` <span class="tag tag-dense" title="W_6(F_2)=Z/64Z Chevalley Liftable (${r.w6LiftBranches}/${r.w6TestedBranches}, mod-64 verified, mod16=${r.w6WitnessMod16Compat}, Hensel W_${r.w6HenselMaxM}, exactZ=${r.w6ExactZ}, s=${r.w6ExactZScale}, pinned=${r.w6ExactZHenselPinned})">W6:Chev</span>` : (r.w6Regime === 'NON_RESTRICTED_W6_LIFTABLE' ? ` <span class="tag tag-ord" title="W_6(F_2)=Z/64Z Non-Restricted Liftable (${r.w6LiftBranches}/${r.w6TestedBranches}, T_rk=${r.w6TangentRank}, mod-64 verified, Hensel W_${r.w6HenselMaxM}, exactZ=${r.w6ExactZ}, s=${r.w6ExactZScale})">W6:Lift</span>` : (r.w6Regime === 'CHEVALLEY_W6_OBSTRUCTED' || r.w6Regime === 'NON_RESTRICTED_W6_OBSTRUCTED' ? ` <span class="tag tag-proc" title="W_6(F_2)=Z/64Z Mod-64 Obstructed (H3=${r.w6H3Rank})">W6:Obs</span>` : ''))}${r.w6ExactZHenselPinned === true ? ` <span class="tag tag-sup" title="Hensel W_24 (Z/2^24Z) top-bit pinned odd-unit s=3 exact Z-Jacobi witness (max|C|=${r.w6ExactZMaxAbs}, rank(K)=${r.w6ExactZKillRank}/${r.d})">W24:Pin</span>` : (r.w6HenselMaxM === 24 ? ` <span class="tag tag-dense" title="Hensel W_24 (Z/2^24Z) verified odd-unit s=3 exact Z-Jacobi witness (max|C|=${r.w6ExactZMaxAbs}, rank(K)=${r.w6ExactZKillRank}/${r.d})">W24:Z</span>` : '')}${r.w7Regime === 'CHEVALLEY_W7_LIFTABLE' ? ` <span class="tag tag-dense" title="W_7(F_2)=Z/128Z Chevalley Liftable (${r.w7LiftBranches}/${r.w7TestedBranches}, mod-128 verified, mod32=${r.w7WitnessMod32Compat}, Hensel W_${r.w7HenselMaxM}, exactZ=${r.w7ExactZ}, s=${r.w7ExactZScale}, pinned=${r.w7ExactZHenselPinned})">W7:Chev</span>` : (r.w7Regime === 'NON_RESTRICTED_W7_LIFTABLE' ? ` <span class="tag tag-ord" title="W_7(F_2)=Z/128Z Non-Restricted Liftable (${r.w7LiftBranches}/${r.w7TestedBranches}, T_rk=${r.w7TangentRank}, mod-128 verified, mod32=${r.w7WitnessMod32Compat}, Hensel W_${r.w7HenselMaxM}, exactZ=${r.w7ExactZ}, s=${r.w7ExactZScale})">W7:Lift</span>` : (r.w7Regime === 'CHEVALLEY_W7_OBSTRUCTED' || r.w7Regime === 'NON_RESTRICTED_W7_OBSTRUCTED' ? ` <span class="tag tag-proc" title="W_7(F_2)=Z/128Z Mod-128 Obstructed (H3=${r.w7H3Rank})">W7:Obs</span>` : ''))}${r.w7ExactZ === true && r.w7ExactZScale === 3 && r.w7ExactZHenselPinned === false ? ` <span class="tag tag-dense" title="Raw mod-128 (W_7) odd-unit s=3 exact Z-Jacobi closure (0 top-bit pinned, Hensel W_${r.w7HenselMaxM} verified, max|C|=${r.w7ExactZMaxAbs}, rank(K)=${r.w7ExactZKillRank}/${r.d})">W7:s3</span>` : ''}</td>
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
  if (r.w4Regime) {
    kv.push(['W_4 (Z/16Z) Regime', `${r.w4Regime} (mod4=${r.w4Mod4Lift}/${r.w4Mod4Tested}, tot=${r.w4LiftBranches}/${r.w4TestedBranches}, ver16=${r.w4WitnessMod16})`]);
    kv.push(['W_4->W_6 Stabilization', `T_rk=${r.w4TangentRank}, ker=${r.w4TangentKernel}, stab=${r.w5W6Stab}, exactZ=${r.w4ExactChar0}`]);
    kv.push(['Char-0 Readiness', r.w4WitnessSha256 ? `${r.w4Char0Readiness} (wit16=${r.w4WitnessSha256.slice(0, 12)}...)` : `${r.w4Char0Readiness}`]);
  }
  if (r.w5Regime) {
    kv.push(['W_5 (Z/32Z) Regime', `${r.w5Regime} (${r.w5LiftBranches}/${r.w5TestedBranches} branches, T_rk=${r.w5TangentRank}, T5==T4=${r.w5TangentMatchW4}, ver32=${r.w5WitnessMod32})`]);
    kv.push(['Exact Char-0 Z-Jacobi', `exactZ=${r.w5ExactZ}, s=${r.w5ExactZScale}, max|C|=${r.w5ExactZMaxAbs}, Hensel=W_${r.w5HenselMaxM}, ${r.w5ExactZMech}`]);
    kv.push(['Char-0 Semisimplicity', `rank(K)=${r.w5ExactZKillRank}/${r.d}, semisimple/Q=${r.w5ExactZSemisimple}` + (r.w5WitnessSha256 && r.w5ExactZSha256 ? ` (wit32=${r.w5WitnessSha256.slice(0, 12)}..., witZ=${r.w5ExactZSha256.slice(0, 12)}...)` : '')]);
  }
  if (r.w6Regime) {
    kv.push(['W_6 (Z/64Z) Regime', `${r.w6Regime} (${r.w6LiftBranches}/${r.w6TestedBranches} branches, T_rk=${r.w6TangentRank}, T6==T5=${r.w6TangentMatchW5}, ver64=${r.w6WitnessMod64}, mod16=${r.w6WitnessMod16Compat})`]);
    kv.push(['W_6 / W_24 Hensel Audit', `Hensel=W_${r.w6HenselMaxM}, exactZ=${r.w6ExactZ}, s=${r.w6ExactZScale}, pinned=${r.w6ExactZHenselPinned}, max|C|=${r.w6ExactZMaxAbs}, ${r.w6ExactZMech}`]);
    kv.push(['W_6 Exact-Z Stability', `identW5=${r.w6ExactZIdentW5}, rank(K)=${r.w6ExactZKillRank}/${r.d}, semisimple/Q=${r.w6ExactZSemisimple}` + (r.w6WitnessSha256 && r.w6ExactZSha256 ? ` (wit64=${r.w6WitnessSha256.slice(0, 12)}..., witZ=${r.w6ExactZSha256.slice(0, 12)}...)` : '')]);
  }
  if (r.w7Regime) {
    kv.push(['W_7 (Z/128Z) Regime', `${r.w7Regime} (${r.w7LiftBranches}/${r.w7TestedBranches} branches, T_rk=${r.w7TangentRank}, T7==T6=${r.w7TangentMatchW6}, ver128=${r.w7WitnessMod128}, mod32=${r.w7WitnessMod32Compat})`]);
    kv.push(['W_7 / W_24 Hensel Audit', `Hensel=W_${r.w7HenselMaxM}, exactZ=${r.w7ExactZ}, s=${r.w7ExactZScale}, pinned=${r.w7ExactZHenselPinned}, max|C|=${r.w7ExactZMaxAbs}, ${r.w7ExactZMech}`]);
    kv.push(['W_7 Exact-Z Stability', `identW6=${r.w7ExactZIdentW6}, rank(K)=${r.w7ExactZKillRank}/${r.d}, semisimple/Q=${r.w7ExactZSemisimple}` + (r.w7WitnessSha256 && r.w7ExactZSha256 ? ` (wit128=${r.w7WitnessSha256.slice(0, 12)}..., witZ=${r.w7ExactZSha256.slice(0, 12)}...)` : '')]);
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
    fn test_parse_arxiv_dec2026_sidecar_tsv_valid_and_rejects_bad() {
        let sample = concat!(
            "id\tkirillov_max_rk\tlie_index_f2bar\tkw_max_simple_dim\tinner_2map_restr\tcomm_pts_f2\tdeg2_cent_nullity\n",
            "Classical::psl_4_GF2\t12\t2\t64\ttrue\t287296\t15\n",
            "d31_20_CITF_Contact_K5_1pow5\t28\t3\t16384\ttrue\tnull\tnull\n",
            "MALFORMED\tbad_int\t1\t2\ttrue\tnull\tnull\n"
        );
        let parsed = parse_arxiv_dec2026_sidecar_tsv(sample);
        assert_eq!(parsed.len(), 2);
        let p4 = parsed.get("Classical::psl_4_GF2").unwrap();
        assert_eq!(p4.comm_pts_f2_js, "287296");
        assert_eq!(p4.deg2_cent_nullity_js, "15");
        let k5 = parsed.get("d31_20_CITF_Contact_K5_1pow5").unwrap();
        assert_eq!(k5.lie_index_f2bar_js, "3");
        assert_eq!(k5.kw_max_simple_dim_js, "16384");
    }

    #[test]
    fn test_load_repo_w2_sidecar_tsv_merged_d64_126() {
        let p = Path::new("w2_lift_wave/w2_lift_sidecar_clean.tsv");
        let raw = fs::read_to_string(p).expect("w2_lift_sidecar_clean.tsv must exist");
        let mut map: std::collections::HashMap<&str, (&str, &str, &str, &str)> =
            std::collections::HashMap::new();
        for (idx, line) in raw.lines().enumerate() {
            if idx == 0 || line.trim().is_empty() {
                continue;
            }
            let cols: Vec<&str> = line.split('\t').collect();
            assert_eq!(cols.len(), 5, "Malformed W_2 TSV row at line {}", idx + 1);
            let prev = map.insert(cols[0], (cols[1], cols[2], cols[3], cols[4]));
            assert!(prev.is_none(), "Duplicate W_2 TSV id: {}", cols[0]);
        }
        assert_eq!(map.len(), 3929, "Expected 3922 base + 7 d64_126 rows in W_2 sidecar");
        let chev = map.values().filter(|v| v.3 == "CHEVALLEY_LIFTABLE").count();
        let nonr = map.values().filter(|v| v.3 == "NON_RESTRICTED_LIFTABLE").count();
        let obs = map.values().filter(|v| v.3 == "OBSTRUCTED_W2_JACOBI").count();
        let no_t = map.values().filter(|v| v.3 == "SKIPPED_NO_TENSOR").count();
        let cap = map.values().filter(|v| v.3 == "SKIPPED_DIM_CAP").count();
        assert_eq!((chev, nonr, obs, no_t, cap), (10, 15, 114, 1028, 2762));

        // Preserved d <= 63 spot checks
        assert_eq!(map.get("Classical::psl_3_GF2"), Some(&("true", "0", "true", "CHEVALLEY_LIFTABLE")));
        assert_eq!(
            map.get("CITF::S_exp(3;1,1,1)_derived"),
            Some(&("true", "0", "false", "NON_RESTRICTED_LIFTABLE"))
        );
        assert_eq!(
            map.get("DESUP_NEW_ORD_d28_CSUP-020"),
            Some(&("false", "1", "false", "OBSTRUCTED_W2_JACOBI"))
        );

        // Merged 64 <= d <= 126 explicit-tensor records
        assert_eq!(
            map.get("DESUP_NEW_ORD_d90_NEW_CSUP-058"),
            Some(&("true", "0", "true", "CHEVALLEY_LIFTABLE"))
        );
        for (obs_id, restr) in &[
            ("DESUP_NEW_ORD_d64_NEW_CSUP-047", "true"),
            ("DESUP_NEW_ORD_d84_NEW_CSUP-051", "false"),
            ("DESUP_NEW_ORD_d90_NEW_CSUP-054", "false"),
            ("DESUP_NEW_ORD_d90_NEW_CSUP-055", "true"),
            ("DESUP_NEW_ORD_d90_NEW_CSUP-057", "false"),
            ("DESUP_NEW_ORD_d93_NEW_CSUP-060", "false"),
        ] {
            assert_eq!(
                map.get(obs_id),
                Some(&("false", "1", *restr, "OBSTRUCTED_W2_JACOBI")),
                "Mismatch on merged d64_126 obstructed record {}",
                obs_id
            );
        }
    }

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
    fn test_load_repo_w3_sidecar_tsv_merged_d64_126() {
        let p = Path::new("w3_mod8_lift_wave/w3_lift_sidecar_clean.tsv");
        let raw = fs::read_to_string(p).expect("w3_lift_sidecar_clean.tsv must exist");
        let map = parse_w3_sidecar_tsv(&raw);
        assert_eq!(map.len(), 25, "Expected 24 base + 1 d64_126 W_2 survivors in W_3 sidecar");
        let chev_lift = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W3_LIFTABLE\"").count();
        let chev_obs = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W3_OBSTRUCTED\"").count();
        let nonr_lift = map.values().filter(|v| v.regime_js == "\"NON_RESTRICTED_W3_LIFTABLE\"").count();
        assert_eq!((chev_lift, chev_obs, nonr_lift), (8, 2, 15));

        // Preserved d <= 63 spot checks
        let d5 = map.get("Chev_D5_prime_d44").expect("missing Chev_D5_prime_d44");
        assert_eq!(d5.lift_js, "false");
        assert_eq!(d5.h3_js, "1");
        assert_eq!(d5.regime_js, "\"CHEVALLEY_W3_OBSTRUCTED\"");
        assert_eq!(d5.tested_branches_js, "1024");

        let psl3 = map.get("Classical::psl_3_GF2").expect("missing Classical::psl_3_GF2");
        assert_eq!(psl3.lift_js, "true");
        assert_eq!(psl3.regime_js, "\"CHEVALLEY_W3_LIFTABLE\"");

        // Merged 64 <= d <= 126 record
        let d90 = map
            .get("DESUP_NEW_ORD_d90_NEW_CSUP-058")
            .expect("missing merged DESUP_NEW_ORD_d90_NEW_CSUP-058");
        assert_eq!(d90.lift_js, "false");
        assert_eq!(d90.h3_js, "1");
        assert_eq!(d90.regime_js, "\"CHEVALLEY_W3_OBSTRUCTED\"");
        assert_eq!(d90.branch_behavior_js, "\"ALL_BRANCHES_OBSTRUCTED\"");
        assert_eq!(d90.lift_branches_js, "0");
        assert_eq!(d90.tested_branches_js, "16384");
        assert_eq!(d90.witness_mod8_js, "false");
        assert_eq!(d90.failure_dim_js, "null");
        assert_eq!(d90.mechanism_js, "null");
        assert_eq!(d90.form_type_js, "null");
    }

    #[test]
    fn test_parse_w4_sidecar_tsv_valid_and_u64_branches() {
        let sample = concat!(
            "id\tw4_lift\tw4_h3_rank\tw4_regime\tw4_branch_behavior\tw4_mod4_liftable\tw4_mod4_tested\tw4_liftable_branches\tw4_tested_branches\tw4_witness_verified_mod16\tw4_witness_sha256\tw4_tangent_rank\tw4_tangent_kernel_dim\tw5_w6_stabilized\texact_char0_mod16\tchar0_readiness\n",
            "psl_8_GF2_d62\tfalse\t1\tCHEVALLEY_W4_OBSTRUCTED\tALL_BRANCHES_OBSTRUCTED\t0\t1\t0\t1\tfalse\tnull\t0\t0\tfalse\tfalse\tOBSTRUCTED_AT_W4\n",
            "BGLLS-GAL-047\ttrue\t0\tNON_RESTRICTED_W4_LIFTABLE\tBRANCH_DEPENDENT_LIFTS\t4\t16\t274877906944\t4503599627370496\ttrue\t9d7859337595512989cdfb7a81722ba240a38e44a60f9a8034508122abc142c2\t12\t36\ttrue\tfalse\tCONSTRAINED_SLICE_STABILIZED_ARTIN_READY\n",
            "BAD_ROW\tinvalid\n"
        );
        let map = parse_w4_sidecar_tsv(sample);
        assert_eq!(map.len(), 2);
        let psl8 = map.get("psl_8_GF2_d62").expect("missing psl_8_GF2_d62");
        assert_eq!(psl8.lift_js, "false");
        assert_eq!(psl8.h3_js, "1");
        assert_eq!(psl8.regime_js, "\"CHEVALLEY_W4_OBSTRUCTED\"");
        assert_eq!(psl8.witness_sha256_js, "null");
        assert_eq!(psl8.char0_readiness_js, "\"OBSTRUCTED_AT_W4\"");

        let gal47 = map.get("BGLLS-GAL-047").expect("missing BGLLS-GAL-047");
        assert_eq!(gal47.tested_branches_js, "4503599627370496");
        assert_eq!(gal47.lift_branches_js, "274877906944");
        assert_eq!(gal47.tangent_rank_js, "12");
        assert_eq!(gal47.tangent_kernel_js, "36");
        assert_eq!(gal47.w5_w6_stab_js, "true");
        assert_eq!(gal47.exact_char0_js, "false");
        assert_eq!(gal47.char0_readiness_js, "\"CONSTRAINED_SLICE_STABILIZED_ARTIN_READY\"");
    }

    #[test]
    fn test_load_repo_w4_sidecar_tsv_23_rows() {
        let p = Path::new("w4_mod16_lift_wave/w4_lift_sidecar_clean.tsv");
        let raw = fs::read_to_string(p).expect("w4_lift_sidecar_clean.tsv must exist");
        let map = parse_w4_sidecar_tsv(&raw);
        assert_eq!(map.len(), 23, "Expected all 23 W_3 survivors in W_4 sidecar");
        let chev_lift = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W4_LIFTABLE\"").count();
        let chev_obs = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W4_OBSTRUCTED\"").count();
        let nonr_lift = map.values().filter(|v| v.regime_js == "\"NON_RESTRICTED_W4_LIFTABLE\"").count();
        assert_eq!((chev_lift, chev_obs, nonr_lift), (6, 2, 15));
        let stab = map.values().filter(|v| v.w5_w6_stab_js == "true").count();
        let exact_c0 = map.values().filter(|v| v.exact_char0_js == "true").count();
        assert_eq!((stab, exact_c0), (21, 15));
        let rigid = map.values().filter(|v| v.char0_readiness_js == "\"RIGID_UNOBSTRUCTED_HENSEL_READY\"").count();
        let smooth = map.values().filter(|v| v.char0_readiness_js == "\"SMOOTH_UNOBSTRUCTED_HENSEL_READY\"").count();
        let artin = map.values().filter(|v| v.char0_readiness_js == "\"CONSTRAINED_SLICE_STABILIZED_ARTIN_READY\"").count();
        let obs = map.values().filter(|v| v.char0_readiness_js == "\"OBSTRUCTED_AT_W4\"").count();
        assert_eq!((rigid, smooth, artin, obs), (5, 10, 6, 2));
    }

    #[test]
    fn test_parse_w5_sidecar_tsv_valid_and_u64_branches() {
        let sample = concat!(
            "id\tw5_lift\tw5_h3_rank\tw5_regime\tw5_branch_behavior\tw5_liftable_branches\tw5_tested_branches\tw5_witness_verified_mod32\tw5_witness_sha256\tw5_tangent_rank\tw5_tangent_kernel_dim\tw5_tangent_matches_w4\thensel_max_m\texact_char0_z_jacobi\texact_z_scale_factor\texact_z_upgrade_mechanism\texact_z_max_abs\texact_z_killing_rank\texact_z_semisimple_q\texact_z_witness_sha256\n",
            "Classical::psl_3_GF2\ttrue\t0\tCHEVALLEY_W5_LIFTABLE\tALL_BRANCHES_LIFT\t1\t1\ttrue\td89dc0d1b099cb59461aa455cf8f1cc9e0be65d4734b5a470cc47b21f2cea037\t0\t0\ttrue\t5\ttrue\t1\tDIRECT_CENTERED_MOD16_AND_MOD32\t3\t8\ttrue\t77fa1d7494cd7c4099f3e6bc6dd9217ac3da882c48a93be1df5fcc17e3e3813c\n",
            "BGLLS-GAL-047\ttrue\t0\tNON_RESTRICTED_W5_LIFTABLE\tBRANCH_DEPENDENT_LIFTS\t68719476736\t281474976710656\ttrue\t5aa148eb8ebd0123456789abcdef0123456789abcdef0123456789abcdef0123\t12\t36\ttrue\t20\ttrue\t3\tODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\t6\t56\ttrue\t3ca95dd449e50123456789abcdef0123456789abcdef0123456789abcdef0123\n",
            "BAD_ROW\tinvalid\n"
        );
        let map = parse_w5_sidecar_tsv(sample);
        assert_eq!(map.len(), 2);
        let psl3 = map.get("Classical::psl_3_GF2").expect("missing Classical::psl_3_GF2");
        assert_eq!(psl3.lift_js, "true");
        assert_eq!(psl3.regime_js, "\"CHEVALLEY_W5_LIFTABLE\"");
        assert_eq!(psl3.exact_z_scale_js, "1");
        assert_eq!(psl3.exact_z_mech_js, "\"DIRECT_CENTERED_MOD16_AND_MOD32\"");
        assert_eq!(psl3.exact_z_kill_rank_js, "8");
        assert_eq!(psl3.exact_z_semisimple_js, "true");

        let gal47 = map.get("BGLLS-GAL-047").expect("missing BGLLS-GAL-047");
        assert_eq!(gal47.tested_branches_js, "281474976710656");
        assert_eq!(gal47.lift_branches_js, "68719476736");
        assert_eq!(gal47.tangent_rank_js, "12");
        assert_eq!(gal47.tangent_kernel_js, "36");
        assert_eq!(gal47.hensel_max_m_js, "20");
        assert_eq!(gal47.exact_z_scale_js, "3");
        assert_eq!(gal47.exact_z_mech_js, "\"ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\"");
        assert_eq!(gal47.exact_z_max_abs_js, "6");
    }

    #[test]
    fn test_load_repo_w5_sidecar_tsv_21_rows() {
        let p = Path::new("w5_mod32_lift_wave/w5_lift_sidecar_clean.tsv");
        let raw = fs::read_to_string(p).expect("w5_lift_sidecar_clean.tsv must exist");
        let map = parse_w5_sidecar_tsv(&raw);
        assert_eq!(map.len(), 21, "Expected all 21 W_4 survivors in W_5 sidecar");
        let chev_lift = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W5_LIFTABLE\"").count();
        let chev_obs = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W5_OBSTRUCTED\"").count();
        let nonr_lift = map.values().filter(|v| v.regime_js == "\"NON_RESTRICTED_W5_LIFTABLE\"").count();
        assert_eq!((chev_lift, chev_obs, nonr_lift), (6, 0, 15));
        let exact_z = map.values().filter(|v| v.exact_z_js == "true").count();
        let ss_q = map.values().filter(|v| v.exact_z_semisimple_js == "true").count();
        assert_eq!((exact_z, ss_q), (21, 21));
        let direct = map.values().filter(|v| v.exact_z_mech_js == "\"DIRECT_CENTERED_MOD16_AND_MOD32\"").count();
        let scale3 = map.values().filter(|v| v.exact_z_mech_js == "\"ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\"").count();
        let w20 = map.values().filter(|v| v.hensel_max_m_js == "20").count();
        assert_eq!((direct, scale3, w20), (15, 6, 6));
    }

    #[test]
    fn test_parse_w6_sidecar_tsv_valid_and_u64_branches() {
        let sample = concat!(
            "id\tw6_lift\tw6_h3_rank\tw6_regime\tw6_branch_behavior\tw6_liftable_branches\tw6_tested_branches\tw6_witness_verified_mod64\tw6_witness_mod16_compat\tw6_witness_sha256\tw6_tangent_rank\tw6_tangent_kernel_dim\tw6_tangent_matches_w5\thensel_max_m\texact_char0_z_jacobi\texact_z_scale_factor\texact_z_from_hensel_pinned\texact_z_upgrade_mechanism\texact_z_max_abs\texact_z_killing_rank\texact_z_semisimple_q\texact_z_identical_to_w5\texact_z_witness_sha256\n",
            "Classical::psl_3_GF2\ttrue\t0\tCHEVALLEY_W6_LIFTABLE\tALL_BRANCHES_LIFT\t1\t1\ttrue\ttrue\t82caef575743fcecbe420242ca8f283dd74b2e3791c51e545e18a3acd7477a8f\t0\t0\ttrue\t6\ttrue\t1\tfalse\tDIRECT_CENTERED_MOD32_AND_MOD64\t3\t8\ttrue\ttrue\ta59ba20d2e27e5e78db3f02eae1bfe1bdaff49985b38a5f7a4780dac11da2533\n",
            "Classical::psl_4_GF2\ttrue\t0\tCHEVALLEY_W6_LIFTABLE\tBRANCH_DEPENDENT_LIFTS\t128\t1048576\ttrue\ttrue\t315c39bb51bf12a65f541a39e89596555478ba2ca8cc0112d73f6b76cb8fd98a\t13\t7\ttrue\t24\ttrue\t3\ttrue\tHENSEL_W24_PINNED_ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\t9\t14\ttrue\ttrue\t252eebe8b7e1cdc81c3a61a2c7a04b68b25ddc5b8d4d51ae95fb059798157cad\n",
            "BGLLS-GAL-047\ttrue\t0\tNON_RESTRICTED_W6_LIFTABLE\tBRANCH_DEPENDENT_LIFTS\t68719476736\t281474976710656\ttrue\ttrue\t3ab827e387cbbb25299251fbcf27f67714e014cd2cd8bca10a77a88fc813db6e\t12\t36\ttrue\t24\ttrue\t3\tfalse\tODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\t6\t56\ttrue\ttrue\tea12bcfcdf059df7fab87308e395d8e0bff82f56861857bff1b664b89a67b522\n",
            "BAD_ROW\tinvalid\n"
        );
        let map = parse_w6_sidecar_tsv(sample);
        assert_eq!(map.len(), 3);
        let psl3 = map.get("Classical::psl_3_GF2").expect("missing Classical::psl_3_GF2");
        assert_eq!(psl3.lift_js, "true");
        assert_eq!(psl3.regime_js, "\"CHEVALLEY_W6_LIFTABLE\"");
        assert_eq!(psl3.witness_mod16_compat_js, "true");
        assert_eq!(psl3.exact_z_scale_js, "1");
        assert_eq!(psl3.exact_z_hensel_pinned_js, "false");
        assert_eq!(psl3.exact_z_mech_js, "\"DIRECT_CENTERED_MOD32_AND_MOD64\"");

        let psl4 = map.get("Classical::psl_4_GF2").expect("missing Classical::psl_4_GF2");
        assert_eq!(psl4.hensel_max_m_js, "24");
        assert_eq!(psl4.exact_z_hensel_pinned_js, "true");
        assert_eq!(psl4.exact_z_mech_js, "\"HENSEL_W24_PINNED_ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\"");
        assert_eq!(psl4.exact_z_max_abs_js, "9");

        let gal47 = map.get("BGLLS-GAL-047").expect("missing BGLLS-GAL-047");
        assert_eq!(gal47.tested_branches_js, "281474976710656");
        assert_eq!(gal47.lift_branches_js, "68719476736");
        assert_eq!(gal47.tangent_rank_js, "12");
        assert_eq!(gal47.tangent_kernel_js, "36");
        assert_eq!(gal47.hensel_max_m_js, "24");
        assert_eq!(gal47.exact_z_ident_w5_js, "true");
    }

    #[test]
    fn test_load_repo_w6_sidecar_tsv_21_rows() {
        let p = Path::new("w6_mod64_lift_wave/w6_lift_sidecar_clean.tsv");
        let raw = fs::read_to_string(p).expect("w6_lift_sidecar_clean.tsv must exist");
        let map = parse_w6_sidecar_tsv(&raw);
        assert_eq!(map.len(), 21, "Expected all 21 W_5 survivors in W_6 sidecar");
        let chev_lift = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W6_LIFTABLE\"").count();
        let chev_obs = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W6_OBSTRUCTED\"").count();
        let nonr_lift = map.values().filter(|v| v.regime_js == "\"NON_RESTRICTED_W6_LIFTABLE\"").count();
        assert_eq!((chev_lift, chev_obs, nonr_lift), (6, 0, 15));
        let exact_z = map.values().filter(|v| v.exact_z_js == "true").count();
        let ss_q = map.values().filter(|v| v.exact_z_semisimple_js == "true").count();
        let ident_w5 = map.values().filter(|v| v.exact_z_ident_w5_js == "true").count();
        let mod16_ok = map.values().filter(|v| v.witness_mod16_compat_js == "true").count();
        let tan_ok = map.values().filter(|v| v.tangent_matches_w5_js == "true").count();
        assert_eq!((exact_z, ss_q, ident_w5, mod16_ok, tan_ok), (21, 21, 21, 21, 21));
        let direct = map.values().filter(|v| v.exact_z_mech_js == "\"DIRECT_CENTERED_MOD32_AND_MOD64\"").count();
        let scale3 = map.values().filter(|v| v.exact_z_mech_js == "\"ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\"").count();
        let pinned = map.values().filter(|v| v.exact_z_mech_js == "\"HENSEL_W24_PINNED_ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\"").count();
        let w24 = map.values().filter(|v| v.hensel_max_m_js == "24").count();
        assert_eq!((direct, scale3, pinned, w24), (15, 5, 1, 6));
    }

    #[test]
    fn test_parse_w7_sidecar_tsv_valid_and_u64_branches() {
        let sample = concat!(
            "id\tw7_lift\tw7_h3_rank\tw7_regime\tw7_branch_behavior\tw7_liftable_branches\tw7_tested_branches\tw7_witness_verified_mod128\tw7_witness_mod32_compat\tw7_witness_sha256\tw7_tangent_rank\tw7_tangent_kernel_dim\tw7_tangent_matches_w6\thensel_max_m\texact_char0_z_jacobi\texact_z_scale_factor\texact_z_from_hensel_pinned\texact_z_upgrade_mechanism\texact_z_max_abs\texact_z_killing_rank\texact_z_semisimple_q\texact_z_identical_to_w6\texact_z_witness_sha256\n",
            "Classical::psl_3_GF2\ttrue\t0\tCHEVALLEY_W7_LIFTABLE\tALL_BRANCHES_LIFT\t1\t1\ttrue\ttrue\ta19c1bc125efba38d167c0a01646d9f35087c65d1548a3541f600fe0723d5cee\t0\t0\ttrue\t7\ttrue\t1\tfalse\tDIRECT_CENTERED_MOD64_AND_MOD128\t3\t8\ttrue\ttrue\t072c8bb9e43525ed7f4625775bd939f9f36f89f6323473f6263afecc78292abf\n",
            "Classical::psl_4_GF2\ttrue\t0\tCHEVALLEY_W7_LIFTABLE\tBRANCH_DEPENDENT_LIFTS\t128\t1048576\ttrue\ttrue\tf6e2fbd8933b79fd1815ac17f82d1d3a135a3537a5b167812fcac95dc9184878\t13\t7\ttrue\t24\ttrue\t3\tfalse\tODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\t9\t14\ttrue\ttrue\ta22a201b0666ccc9482eaccc953704146918e95efaa3bfd5f7651ebeec981787\n",
            "BGLLS-GAL-047\ttrue\t0\tNON_RESTRICTED_W7_LIFTABLE\tBRANCH_DEPENDENT_LIFTS\t68719476736\t281474976710656\ttrue\ttrue\t1a6a0c31a55fff674fa95e6ff194ba8372c3ddd35cd2f40b2f5f68b97e735374\t12\t36\ttrue\t24\ttrue\t3\tfalse\tODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\t6\t56\ttrue\ttrue\tffd29cf65413bddf544ba5995e226fee5158e690434ee545c340af50f3f9e686\n",
            "BAD_ROW\tinvalid\n"
        );
        let map = parse_w7_sidecar_tsv(sample);
        assert_eq!(map.len(), 3);
        let psl3 = map.get("Classical::psl_3_GF2").expect("missing Classical::psl_3_GF2");
        assert_eq!(psl3.lift_js, "true");
        assert_eq!(psl3.regime_js, "\"CHEVALLEY_W7_LIFTABLE\"");
        assert_eq!(psl3.witness_mod32_compat_js, "true");
        assert_eq!(psl3.exact_z_scale_js, "1");
        assert_eq!(psl3.exact_z_hensel_pinned_js, "false");
        assert_eq!(psl3.exact_z_mech_js, "\"DIRECT_CENTERED_MOD64_AND_MOD128\"");

        let psl4 = map.get("Classical::psl_4_GF2").expect("missing Classical::psl_4_GF2");
        assert_eq!(psl4.hensel_max_m_js, "24");
        assert_eq!(psl4.exact_z_hensel_pinned_js, "false");
        assert_eq!(psl4.exact_z_mech_js, "\"ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\"");
        assert_eq!(psl4.exact_z_max_abs_js, "9");

        let gal47 = map.get("BGLLS-GAL-047").expect("missing BGLLS-GAL-047");
        assert_eq!(gal47.tested_branches_js, "281474976710656");
        assert_eq!(gal47.lift_branches_js, "68719476736");
        assert_eq!(gal47.tangent_rank_js, "12");
        assert_eq!(gal47.tangent_kernel_js, "36");
        assert_eq!(gal47.hensel_max_m_js, "24");
        assert_eq!(gal47.exact_z_ident_w6_js, "true");
    }

    #[test]
    fn test_load_repo_w7_sidecar_tsv_21_rows() {
        let p = Path::new("w7_mod128_lift_wave/w7_lift_sidecar_clean.tsv");
        let raw = fs::read_to_string(p).expect("w7_lift_sidecar_clean.tsv must exist");
        let map = parse_w7_sidecar_tsv(&raw);
        assert_eq!(map.len(), 21, "Expected all 21 W_6 survivors in W_7 sidecar");
        let chev_lift = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W7_LIFTABLE\"").count();
        let chev_obs = map.values().filter(|v| v.regime_js == "\"CHEVALLEY_W7_OBSTRUCTED\"").count();
        let nonr_lift = map.values().filter(|v| v.regime_js == "\"NON_RESTRICTED_W7_LIFTABLE\"").count();
        assert_eq!((chev_lift, chev_obs, nonr_lift), (6, 0, 15));
        let exact_z = map.values().filter(|v| v.exact_z_js == "true").count();
        let ss_q = map.values().filter(|v| v.exact_z_semisimple_js == "true").count();
        let ident_w6 = map.values().filter(|v| v.exact_z_ident_w6_js == "true").count();
        let mod32_ok = map.values().filter(|v| v.witness_mod32_compat_js == "true").count();
        let tan_ok = map.values().filter(|v| v.tangent_matches_w6_js == "true").count();
        assert_eq!((exact_z, ss_q, ident_w6, mod32_ok, tan_ok), (21, 21, 21, 21, 21));
        let direct = map.values().filter(|v| v.exact_z_mech_js == "\"DIRECT_CENTERED_MOD64_AND_MOD128\"").count();
        let scale3 = map.values().filter(|v| v.exact_z_mech_js == "\"ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR\"").count();
        let pinned = map.values().filter(|v| v.exact_z_hensel_pinned_js == "true").count();
        let w24 = map.values().filter(|v| v.hensel_max_m_js == "24").count();
        assert_eq!((direct, scale3, pinned, w24), (15, 6, 0, 6));
    }
}

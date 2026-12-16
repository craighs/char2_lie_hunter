//! Native Terminal Explorer & CAS Exporter for `assets/catalog_index.bin`
//! Usage examples:
//!   cargo run --release --bin char2_lie_db_cli -- --summary
//!   cargo run --release --bin char2_lie_db_cli -- --stage 16
//!   cargo run --release --bin char2_lie_db_cli -- --export Base_W1_4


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

use catalog_schema::{decode_tensor_payload, AlgebraMeta, CatalogIndex, TensorEncoding};
use std::collections::BTreeMap;
use std::fs;
use wasm_verifier::run_live_audit;

fn main() {
    {
        let raw_args: Vec<String> = std::env::args().collect();
        if let Some(pos) = raw_args.iter().position(|a| a == "--inspect-candidate") {
            let allow_ns = raw_args.iter().any(|a| a == "--allow-nonsimple");
            let cand_arg = raw_args.get(pos + 1).expect("missing path after --inspect-candidate");
            let root = std::path::Path::new(".");
            let idx_path = root.join("assets").join("catalog_index.bin");
            let mut cat = if idx_path.exists() {
                extensible_catalog_v2::ExtensibleCatalogV2::load_from_path(&idx_path)
                    .unwrap_or_else(|_| extensible_catalog_v2::ExtensibleCatalogV2::new_empty())
            } else {
                extensible_catalog_v2::ExtensibleCatalogV2::new_empty()
            };
            match extensible_catalog_v2::cli_inspect_candidate_file(
                &mut cat,
                root,
                std::path::Path::new(cand_arg),
                allow_ns,
            ) {
                Ok(report) => {
                    print!("{}", report);
                    return;
                }
                Err(e) => {
                    eprintln!("[C2LIEDB2 Inspect Error] {}", e);
                    std::process::exit(1);
                }
            }
        }
    }

    let args: Vec<String> = std::env::args().collect();
    let index_bytes = fs::read("assets/catalog_index.bin")
        .expect("Missing assets/catalog_index.bin - run pack_catalog first");
    let catalog = CatalogIndex::read_from_slice(&index_bytes).expect("Invalid catalog_index.bin");

    let mut stage_filter: Option<u8> = None;
    let mut export_id: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--stage" if i + 1 < args.len() => {
                stage_filter = args[i + 1].parse::<u8>().ok();
                i += 1;
            }
            "--export" if i + 1 < args.len() => {
                export_id = Some(args[i + 1].clone());
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }

    if let Some(target_id) = export_id {
        if let Some((rec, resolved_via_alias)) = resolve_record_by_id_or_alias(&catalog.records, &target_id) {
            let pack_path = format!("assets/tensors/stage_{:02}.bin", rec.stage_chunk_id);
            let pack = fs::read(&pack_path).expect("Missing stage pack");
            let slice = &pack[rec.byte_offset as usize..(rec.byte_offset + rec.byte_len) as usize];
            let decoded = decode_tensor_payload(rec.encoding, slice).unwrap();
            let audit = run_live_audit(rec, &decoded);
            println!("=== Live Audit for {} ===", rec.id);
            if resolved_via_alias {
                println!("  Alias  : {} -> {}", target_id, rec.id);
            }
            if !rec.aliases.is_empty() {
                println!("  Aliases: {}", rec.aliases.join(", "));
            }
            println!("  Dim    : {} | Encoding: {:?} | NNZ: {}", rec.dimension, rec.encoding, rec.nnz_brackets);
            println!("  Status : {}", audit.status_badge);
            println!("  SHA256 : {}", audit.sha256_hex);
            println!("\n{}", cas_exporter::export_sagemath(rec, &decoded));
        } else {
            eprintln!("No algebra matching '{}' found.", target_id);
            std::process::exit(1);
        }
        return;
    }

    // Default summary by Stage
    let mut by_stage: BTreeMap<u8, (usize, usize, usize, usize)> = BTreeMap::new();
    let mut total_aliases = 0usize;
    for r in &catalog.records {
        if let Some(sf) = stage_filter {
            if r.stage != sf {
                continue;
            }
        }
        let entry = by_stage.entry(r.stage).or_insert((0, 0, 0, 0));
        entry.0 += 1;
        if r.is_superalgebra {
            entry.1 += 1;
        }
        if r.nnz_brackets > 0 {
            entry.2 += 1;
        }
        entry.3 += r.aliases.len();
        total_aliases += r.aliases.len();
    }

    println!("==================================================================");
    println!(
        " char2_lie_hunter :: Binary Catalog Summary ({} primary records, {} aliases)",
        catalog.records.len(),
        total_aliases
    );
    println!("==================================================================");
    println!("  Stage | Primary Recs  | Superalgebras | Real Explicit Tensors | Aliases");
    println!("  ------+---------------+---------------+-----------------------+--------");
    for (s, (tot, sup, ten, als)) in by_stage {
        println!("    {:>2}  | {:>13} | {:>13} | {:>21} | {:>7}", s, tot, sup, ten, als);
    }
    println!("==================================================================");
}

/// Resolve a query against primary IDs and merged canonical aliases with deterministic priority:
///   1. Exact primary ID match (real explicit tensor preferred if ever tied)
///   2. Exact alias match on a certified real explicit tensor record
///   3. Exact alias match on a procedural/metadata record
///   4. Substring fallback on primary ID (real explicit first), then substring on aliases (real explicit first)
fn resolve_record_by_id_or_alias<'a>(
    records: &'a [AlgebraMeta],
    query: &str,
) -> Option<(&'a AlgebraMeta, bool)> {
    let is_real = |r: &&AlgebraMeta| r.encoding != TensorEncoding::ProceduralOnly;

    if let Some(r) = records.iter().find(|r| r.id == query && is_real(r)) {
        return Some((r, false));
    }
    if let Some(r) = records.iter().find(|r| r.id == query) {
        return Some((r, false));
    }
    if let Some(r) = records
        .iter()
        .find(|r| is_real(r) && r.aliases.iter().any(|a| a == query))
    {
        return Some((r, true));
    }
    if let Some(r) = records
        .iter()
        .find(|r| r.aliases.iter().any(|a| a == query))
    {
        return Some((r, true));
    }
    if let Some(r) = records.iter().find(|r| is_real(r) && r.id.contains(query)) {
        return Some((r, false));
    }
    if let Some(r) = records.iter().find(|r| r.id.contains(query)) {
        return Some((r, false));
    }
    if let Some(r) = records
        .iter()
        .find(|r| is_real(r) && r.aliases.iter().any(|a| a.contains(query)))
    {
        return Some((r, true));
    }
    if let Some(r) = records
        .iter()
        .find(|r| r.aliases.iter().any(|a| a.contains(query)))
    {
        return Some((r, true));
    }
    None
}

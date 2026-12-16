# SUB-AGENT BRIEF: TASK-D (Transactional Inbox Schema Fix + Catalog & Wasm Verifier Integration)

## Working Directory & Prerequisites
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **Prerequisites:** Wave 1 (`TASK-A`, `TASK-B`, `TASK-C`) has completed.
- **Allowed Write Targets:**
  - `src/lib.rs`
  - `src/wasm_verifier.rs`
  - `src/bin/pack_catalog.rs`
  - `discoveries/inbox_quarantine.jsonl` (re-generated cleanly by packer/inbox sync)
  - `assets/catalog_index.bin`, `assets/tensors/stage_*.bin` (via `pack_catalog`)

## MANDATORY RED-TEAM TRANSACTIONAL BACKUP & ROLLBACK PROTOCOL
1. **Before editing ANY file**, create a backup folder `backups/wave2_task_d_$(date -u +%Y%m%dT%H%M%SZ)/` containing exact copies of `src/lib.rs`, `src/wasm_verifier.rs`, `src/bin/pack_catalog.rs`, `discoveries/inbox_quarantine.jsonl`, and `assets/catalog_index.bin` (if present), plus `sha256sums.txt`.
2. **Zero-Regression Law:** At the end of your work, `cargo test --release` MUST pass 100% of existing and new tests. If any regression cannot be fixed cleanly, restore all backed-up files and verify `sha256sum -c` before exiting with a diagnostic report.

## Required Engineering Tasks
1. **Fix `Gate1_Schema` Quarantine Bug on Wrapped Stage-19 JSON Files:**
   - Inspect `discoveries/inbox_quarantine.jsonl` and locate where `Gate1_Schema` is emitted in `src/` (grep for `"Gate1_Schema"` across `src/**/*.rs`).
   - Currently, `discoveries/inbox/stage19_citf_d31_d63_contact_galois_strata.json` and `discoveries/inbox/stage19_citf_d31_skryabin_strata.json` were quarantined because the parser evaluated their top-level envelope object `{"schema": "...", "stage": 19, "records": [...]}` as a single candidate record instead of unwrapping `"records"` (or `"strata"`), and required `'format': 'procedural'` or `'brackets'`/`'triples'` on the wrapper.
   - Fix the inbox candidate loader (and `collect_algebra_nodes` in `src/bin/pack_catalog.rs`) so top-level wrapper envelopes containing `"records"` or `"strata"` arrays unwrap cleanly into their child records, accept `"d"`, `"dim"`, or `"dimension"` interchangeably, and accept `"format": "procedural"` (`TensorEncoding::ProceduralOnly`) for `discoveries/stage19_citf_d63_to_2047_procedural_strata.json`.
2. **Export `pub mod procedural_d64_catalog_dispatch;` in `src/lib.rs` and Wire Into `wasm_verifier.rs` & `pack_catalog.rs`:**
   - Register `pub mod procedural_d64_catalog_dispatch;` in `src/lib.rs` (ensure it compiles cleanly on native and has no OS-only calls unguarded by `#[cfg(target_os = "linux")]` so `wasm32` builds never break!).
   - In `src/wasm_verifier.rs` (`run_live_audit` or procedural audit helper), when `rec.encoding == TensorEncoding::ProceduralOnly` (or when `procedural_d64_catalog_dispatch::resolve_procedural_d64(&rec.id, &rec.family, rec.dimension as usize)` matches a zero-tensor `ProceduralOnly` record), run a matrix-free procedural Jacobi + non-triviality live audit in $O(d)$ space (`< 16 MiB` RAM) rather than leaving `ProceduralOnly` unaudited.
   - In `src/bin/pack_catalog.rs`, ensure `discoveries/stage19_citf_d63_to_2047_procedural_strata.json` (`d = 63..2047`, `"format": "procedural"`) packs cleanly with `TensorEncoding::ProceduralOnly` (for `d >= 64`) without silently chopping `d >= 64` Stage-19 procedural discoveries into reducible `<= 63` Witt blocks! (Preserve existing Stage 1..18 test expectations if `cargo test --release` asserts exact counts on legacy fixtures.)

## Mandatory Verification Gate
1. `cargo test --release` -> MUST exit `0` (all unit & integration tests green).
2. If `assets/` pack build is part of the workflow, run `cargo run --release --bin pack_catalog -- --verify-packs` -> MUST exit `0`.
3. Verify `discoveries/inbox_quarantine.jsonl` has `0` errors on valid Stage-19 discovery files.

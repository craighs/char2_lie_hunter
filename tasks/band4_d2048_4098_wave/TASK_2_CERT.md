# SUB-AGENT BRIEF: TASK_2_CERT (Band 4 Bv4160 Matrix-Free Certifier: 2048 <= d <= 4098)

## Working Directory & File Ownership Lock
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **Read-Only Inputs:**
  - `discoveries/band4_d2048_to_4098_manifest.json`
  - `src/procedural_d64_catalog_dispatch.rs`
  - `tools/stage19_citf_orth_symp_d4095.rs`
- **EXCLUSIVE WRITE TARGETS:**
  1. `tools/band4_d2048_to_4098_cert.rs`
  2. `discoveries/band4_d2048_to_4098_certified_strata.json`
- **STRICTLY FORBIDDEN:** Do NOT edit `src/`, `Cargo.toml`, `assets/`, or any Wave 1-3 / `d=4095` artifact.

## Objective
Implement a pure-`std` matrix-free Rust certifier `tools/band4_d2048_to_4098_cert.rs` using stack-resident **`Bv4160([u64; 65])`** (520 bytes/vector, 4,160 bits, zero dense tensors) to certify the families enumerated in `discoveries/band4_d2048_to_4098_manifest.json` across `2048 <= d <= 4098`.

## Required Checks Per Instance
1. **Axioms:** `[e_i, e_i] == 0`, `[e_i, e_j] == [e_j, e_i]`, and randomized/generator Jacobi == 0 violations.
2. **Structure:** `derived_dim == d`, `center_dim == 0`, and connected single-component ideal transitivity (`ideal_closure(e_0) == d`), plus nilpotent-kernel simplicity certificate where `kb.len() <= 8`.
3. **Memory Cap & Atomic Persistence:**
   - Enforce live `/proc/self/statm` RSS strictly `< 64 * 1024 * 1024` (64 MiB).
   - Write `discoveries/band4_d2048_to_4098_certified_strata.json` via `.tmp` + `flush()` + `sync_all()` + `fs::rename`.

## Mandatory Verification Gate Before Exiting
- Compile: `rustc -O -C target-cpu=native tools/band4_d2048_to_4098_cert.rs -o /tmp/band4_d2048_to_4098_cert`
- Execute `/tmp/band4_d2048_to_4098_cert` and verify:
  1. Exit code `0`, `0` Jacobi violations across all certified records.
  2. Peak RSS reported in every JSON record is `< 67108864` bytes (`< 64 MiB`).
  3. All dimensions in `2048..=4098` covered by the manifest are certified and persisted.

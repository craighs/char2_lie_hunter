# Subtask 03: SparseTriplesU16 Mod-4 Liftability Sweep

## Objective
Design, compile, and run a prototype (Rust or Python) that reads `SparseTriplesU16` records (respecting the 7-byte header in `src/bin/pack_catalog.rs`) and executes the mod-4 skew-symmetric Jacobi lift test across the catalog.

## Hardware & Safety Guardrails (2012 iMac / Manjaro)
- Run with `CARGO_BUILD_JOBS=2` and `RAYON_NUM_THREADS=2`.
- **Missing-tensor guard:** If a record lacks explicit `structure_constants` and has no valid packed `SparseTriplesU16` payload (or empty tensor payload), do not crash with KeyError or UnexpectedEof; log it immediately with `lift_regime = "SKIPPED_NO_TENSOR"` and continue.
- **Dimension cap:** Set `MAX_DIM = 63` by default (configurable via `--max-dim`). Any record with `d > MAX_DIM` must be bypassed immediately and logged with `lift_regime = "SKIPPED_DIM_CAP"` so high-dimensional records (e.g., `d=127, 255, 511`) do not exhaust RAM.
- **Per-algebra timeout:** Enforce `PER_ALGEBRA_TIMEOUT_SEC = 30` (configurable via `--timeout-sec`). Check elapsed time inside the sparse elimination loop (or isolate each record with a hard timer) and abort cleanly with `lift_regime = "TIMEOUT_EXCEEDED"` if exceeded.
- **Sparse elimination:** Use sparse F_2 Gaussian elimination (bitset/CSR) and sort target records by ascending dimension `d` so all low- and mid-dimensional strata finish first.
- **Checkpointing:** Append completed record results to `w2_lift_wave/results_03_checkpoint.jsonl` with `fsync` after every 25 records so an interrupted sweep can resume without recomputing.

## Requirements
1. Target all 1,501 canonical `PRIMARY_ORBIT_REP` classes and all `DESUP_NEW_ORD_*` records in `canonical_catalog/canonical_master_catalog.json` / packed binary payloads.
2. For each record, compute:
   - `w2_jacobi_liftable`: bool or null (whether A * x = b has a solution over F_2)
   - `h3_bockstein_rank`: int or null
   - `is_restricted_p2`: bool or null
   - `elapsed_ms`: int
   - `lift_regime`: enum (`CHEVALLEY_LIFTABLE`, `OBSTRUCTED_W2_JACOBI`, `NON_RESTRICTED_LIFTABLE`, `CORRUPTED_JACOBI`, `SKIPPED_NO_TENSOR`, `SKIPPED_DIM_CAP`, `TIMEOUT_EXCEEDED`)
3. Validate on `LA2_001_Simple_Kaplansky3`, `LA2_002_Classical_sl2_F2`, and `LA2_003_Jordan_Borel3_F2` first as unit tests.
4. Save the sweep code in `w2_lift_wave/w2_lift_sweep.py` (or Rust bin) and output `results_03_lift_sweep.json` and `results_03_summary.md` (including counts of `SKIPPED_NO_TENSOR`, `SKIPPED_DIM_CAP`, and `TIMEOUT_EXCEEDED`).

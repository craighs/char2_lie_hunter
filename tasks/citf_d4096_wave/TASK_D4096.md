# SUB-AGENT BRIEF: TASK-D4096 (Stage-19C Mersenne Rung m = 12, d = 4095 Certification)

## Working Directory & File Ownership Lock
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **Read-Only Reference:**
  - `tools/stage19_citf_orth_symp_d64_to_2047.rs` (DO NOT EDIT)
  - `discoveries/stage19_citf_d63_to_2047_procedural_strata.json` (DO NOT EDIT)
- **EXCLUSIVE WRITE TARGETS:**
  1. `tools/stage19_citf_orth_symp_d4095.rs`
  2. `discoveries/stage19_citf_d4095_procedural_strata.json`
- **STRICTLY FORBIDDEN:** Do NOT edit any file in `src/`, `Cargo.toml`, `assets/`, or any Wave 1-3 (`d <= 2047`) artifact.

## Mathematical Objective
Extend the MSB-first divided-power Orthogonal-Symplectic biderivation certifier from `Bv2048([u64; 32])` to stack-resident **`Bv4096([u64; 64])`** (512 bytes/vector, zero dense tensors) and unconditionally certify all 4 determinant-1 Stage-19C families at **$m = 12$, $d = 2^{12} - 1 = 4095$**:

1. `ShallowOrth` $(10, 2)$: $D_0 \wedge D_1 + D_1 \odot D_1$ — exact recurrence target $\operatorname{nnz}_{12} = 560{,}958$
2. `Decoupled` $(10, 1, 1)$: $D_0 \odot D_0 + D_1 \wedge D_2$ — exact recurrence target $\operatorname{nnz}_{12} = 442{,}857$
3. `Coupled` $(9, 2, 1)$: $D_0 \odot D_0 + D_0 \wedge D_2 + D_1 \odot D_1$ — exact recurrence target $\operatorname{nnz}_{12} = 738{,}070$
4. `ChainDet1` $(8, 2, 2)$: $D_0 \odot D_0 + D_0 \wedge D_1 + D_1 \wedge D_2$ — exact recurrence target $\operatorname{nnz}_{12} = 934{,}805$

## Required Implementation (`tools/stage19_citf_orth_symp_d4095.rs`)
1. **Pure `std` `Bv4096([u64; 64])`:** Port the exact MSB-first flag packing, `fast_generators()`, 2-term / 3-term XOR nilpotent-kernel search (stopping early as soon as `kb.len() <= 8`), and Gray-code exhaustive kernel ideal-closure verifier from `tools/stage19_citf_orth_symp_d64_to_2047.rs`.
2. **Ground-Truth Calibration:** Assert `d = 31` reproduces exact `nnz = 249, 192, 295` before running `m = 12`.
3. **Exact Recurrence & Axiom Verification at `d = 4095`:**
   - Verify `[e_i, e_i] == 0`, `[e_i, e_j] == [e_j, e_i]`, and randomized/generator Jacobi == 0 violations.
   - Assert exact `nnz` matches `560958`, `442857`, `738070`, `934805`.
   - Prove unconditional simplicity (`"is_simple": true`, `"simplicity_certificate"` starting with `"PROVEN_SIMPLE_KER_"`).
4. **Hard Memory Cap & Atomic Output:**
   - Enforce live `/proc/self/statm` RSS strictly `< 64 * 1024 * 1024` (64 MiB); target `< 16 MiB`.
   - Persist `discoveries/stage19_citf_d4095_procedural_strata.json` via `.tmp` + `flush()` + `sync_all()` + `fs::rename`.

## Mandatory Verification Gate Before Exiting
- Compile: `rustc -O -C target-cpu=native tools/stage19_citf_orth_symp_d4095.rs -o /tmp/stage19_citf_orth_symp_d4095`
- Execute `/tmp/stage19_citf_orth_symp_d4095` and verify:
  1. Exit code `0` and `d = 31` calibration passes (`249, 192, 295`).
  2. All 4/4 `d = 4095` records in `discoveries/stage19_citf_d4095_procedural_strata.json` have `"is_simple": true`, `"simplicity_certificate": "PROVEN_SIMPLE_KER_*"`, exact `nnz`, `0` Jacobi violations, and `peak_rss_bytes < 67108864`.

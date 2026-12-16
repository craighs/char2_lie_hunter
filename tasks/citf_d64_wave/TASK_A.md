# SUB-AGENT BRIEF: TASK-A (Stage-19 Unconditional Nilpotent-Kernel Certification)

## Working Directory & File Ownership Lock
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **EXCLUSIVE WRITE TARGETS:**
  1. `tools/stage19_citf_orth_symp_d64_to_2047.rs`
  2. `discoveries/stage19_citf_d63_to_2047_procedural_strata.json`
- **STRICTLY FORBIDDEN:** Do NOT edit `src/lib.rs`, `src/wasm_verifier.rs`, `src/bin/pack_catalog.rs`, or any file outside your exclusive write targets. Wave 1 runs in parallel across 3 sub-agents.

## Mathematical & Red-Team Context
In `tools/stage19_citf_orth_symp_d64_to_2047.rs`, we evaluate 4 infinite determinant-1 Modified-CITF Skryabin Orthogonal-Symplectic biderivation families on the divided-power quotient $\mathcal{O}_r(n_0,\dots,n_{r-1}) / \mathbb{F}_2 \cdot 1$ of dimension $d = 2^m - 1$ ($m \in \{5..11\}$, $d \in \{31, 63, 127, 255, 511, 1023, 2047\}$) using MSB-first flag packing:
1. `ShallowOrth` $(m-2, 2)$: $D_0 \wedge D_1 + D_1 \odot D_1$
2. `Decoupled` $(m-2, 1, 1)$: $D_0 \odot D_0 + D_1 \wedge D_2$
3. `Coupled` $(m-3, 2, 1)$: $D_0 \odot D_0 + D_0 \wedge D_2 + D_1 \odot D_1$
4. `ChainDet1` $(m-4, 2, 2)$: $D_0 \odot D_0 + D_0 \wedge D_1 + D_1 \wedge D_2$ ($m \ge 6$, $\det_{\mathbb{F}_2} B = 1$)

Currently, 18/24 higher strata (`ShallowOrth`, `Decoupled`, `Coupled`) achieve `"PROVEN_SIMPLE_KER_4"` or `"PROVEN_SIMPLE_KER_8"`, while the 6 `ChainDet1` rows stop at `"TRANSITIVE_KER_16"` because `certify_and_format_json` only tests single basis vectors `Bv2048::basis(u)` for `nilpotent_kernel` and cuts off Gray-code traversal at `kb.len() <= 15`.

## Required Implementation
1. **Unconditional Nilpotent-Kernel Upgrade:**
   - In `tools/stage19_citf_orth_symp_d64_to_2047.rs`, whenever single basis elements in `fast_generators()` yield `best_kb.len() > 8`, search 2-term XOR sums `e_u ^ e_v` and 3-term XOR sums `e_u ^ e_v ^ e_w` across `fast_generators()` (including the sum of the 3 lowest flag generators `x_0^(1) + x_1^(1) + x_2^(1)`), stopping early as soon as `kb.len() <= 8`.
   - Also raise the Gray-code exhaustive traversal cap from `<= 15` to `<= 16` (`65,535` non-zero kernel vectors) using fast early-out ideal closure (`ideal_dim(alg, cur) == d`).
   - By the Nilpotent-Kernel Simplicity Theorem over $\mathbb{F}_2$: if $(\text{ad } X)^{2^s} = 0$ on finite-dimensional $L$, every non-zero ideal $I \triangleleft L$ intersects $\ker(\text{ad } X)$ non-trivially; verifying `ideal_dim(v) == d` for all $2^k - 1$ non-zero $v \in \ker(\text{ad } X)$ proves unconditional simplicity with zero heuristic assumptions.
2. **Memory & I/O Hardening:**
   - Zero stored tensors (`Bv2048([u64; 32])` stack bitsets only).
   - Keep live `/proc/self/statm` RSS check strictly below `HARD_RSS_CAP_BYTES = 64 * 1024 * 1024` (64 MiB).
   - Persist output via `.tmp` + `flush()` + `sync_all()` + `fs::rename` to `discoveries/stage19_citf_d63_to_2047_procedural_strata.json`.

## Mandatory Verification Gate Before Exiting
- Compile: `rustc -O -C target-cpu=native tools/stage19_citf_orth_symp_d64_to_2047.rs -o /tmp/stage19_citf_orth_symp_a`
- Execute and verify:
  1. Calibration at `d = 31` prints exact `nnz = 249, 192, 295`.
  2. All 24/24 records (`d = 63..2047`) in `discoveries/stage19_citf_d63_to_2047_procedural_strata.json` have `"is_simple": true` AND `"simplicity_certificate"` starting with `"PROVEN_SIMPLE_KER_"`.
  3. Peak RSS reported in every JSON record is `< 16777216` bytes (`< 16 MiB`, well under the 64 MiB hard cap).

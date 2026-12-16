# SUB-AGENT BRIEF: TASK-B (Basis-Free Weisfeiler-20 GL(d, F_2) Orbit Separation)

## Working Directory & File Ownership Lock
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **Read-Only References:**
  - `/home/stevec/math_monographs/char2_operator_hierarchies/citf_d31_certified_w20.py`
  - `discoveries/inbox/stage19_citf_d31_skryabin_strata.json`
  - `discoveries/stage19_citf_d63_contact_galois_strata.json`
  - `discoveries/gl_global_canonical_orbit_ledger_2535.json`
  - `tools/stage19_citf_orth_symp_d64_to_2047.rs` (READ-ONLY — owned by TASK-A!)
- **EXCLUSIVE WRITE TARGETS:**
  1. `tools/citf_d64_w20_orbit_diff.rs`
  2. `discoveries/stage19_citf_gl_f2_novelty_cert.json`
- **STRICTLY FORBIDDEN:** Do NOT edit `tools/stage19_citf_orth_symp_d64_to_2047.rs` or any file in `src/`.

## Devil's Advocate Mathematical Objective
Coordinate-basis statistics (`sq0_basis`) depend on the chosen monomial basis and cannot alone prove $\text{GL}(d, \mathbb{F}_2)$ non-isomorphism.
1. Inspect `compute_weisfeiler_20_exact` in `/home/stevec/math_monographs/char2_operator_hierarchies/citf_d31_certified_w20.py` to read the exact basis-free $\text{GL}(d, \mathbb{F}_2)$-invariant definition (`weisfeiler_p_signature` / `wp8` and `subalgebra_series_dims` / `series8`).
2. Implement a pure-`std` matrix-free Rust binary `tools/citf_d64_w20_orbit_diff.rs` using stack-resident `Bv2048([u64; 32])` bitvectors (`< 32 MiB` RSS, zero dense $C_{ij}^k$ tensors) that computes:
   - The exact basis-free Weisfeiler-20 (`wp8` / `series8`) invariants for `d = 31, 63, 127, 255` (and fast basis-free Jordan/Engel power-rank invariants $\dim \text{Span}\{(\text{ad } x)^2(y) : x, y \in L\}$, minimal nilpotent kernel dimension across random/subspace orbits, and exact 2-closure dimension $\dim 2\text{-Cl}(L)$ for `d = 31, 63, 127` via streaming projected RREF without exceeding 48 MiB RAM).
   - Include procedural implementations (copied cleanly into `tools/citf_d64_w20_orbit_diff.rs`) of:
     * MSB-packed Stage-19 CITF `ShallowOrth`, `Decoupled`, `Coupled`, and `ChainDet1`
     * Single-flag Zassenhaus `W(1; m)'` (`d = 31, 63, 127, 255, 511`)
     * Contact `K(5; (1,1,1,1; 2))'` at `d = 63` (or comparison against `discoveries/stage19_citf_d63_contact_galois_strata.json`).

## Mandatory Ground-Truth Calibration & Novelty Diff
1. **Calibration Assertion at `d = 31`:** Verify and `assert_eq!` that on MSB-packed `d = 31` (`32_ShallowOrth`, `311_Decoupled`, `221_Coupled`), your Rust basis-free `wp8` reproduces the exact reference prefix `[27, 19, 24, 25]`, `[27, 15, 22, 28]`, and `[26, 11, 16, 29]` stored in `discoveries/inbox/stage19_citf_d31_skryabin_strata.json`!
2. **Pairwise Orbit Separation & Catalog Diff (`d = 63, 127, 255, 511`):**
   - Prove whether all 4 Stage-19 CITF families (`ShallowOrth`, `Decoupled`, `Coupled`, `ChainDet1`) have pairwise distinct $\text{GL}(d, \mathbb{F}_2)$-invariant signatures at `d = 63, 127, 255, 511` and are strictly non-isomorphic to `W(1; m)'`.
   - Diff against `discoveries/stage19_citf_d63_contact_galois_strata.json` and `discoveries/gl_global_canonical_orbit_ledger_2535.json`.
3. **Atomic Output & Memory Cap:**
   - Enforce `/proc/self/statm` RSS `< 64 MiB`.
   - Write `discoveries/stage19_citf_gl_f2_novelty_cert.json` via `.tmp` + `flush()` + `sync_all()` + `fs::rename`.

## Acceptance Criteria
- Compile with `rustc -O -C target-cpu=native tools/citf_d64_w20_orbit_diff.rs -o /tmp/citf_d64_w20_orbit_diff` and run cleanly with exit code 0, `d = 31` calibration `assert_eq!` passing, and RSS `< 48 MiB`.

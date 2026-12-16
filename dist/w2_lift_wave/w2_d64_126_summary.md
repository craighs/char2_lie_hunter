# d64_126_w2_mod4_lift_wave Summary (W_2(F_2) = Z/4Z)

## Overview

- Wave: `d64_126_w2_mod4_lift_wave`
- Target ring: `W_2(F_2) = Z/4Z` (flat skew-symmetric Jacobi liftability)
- Dimension filter: `64 <= d <= 126` (ordinary char-2 Lie algebras)
- Source catalog (read-only): `/home/stevec/rust_projects/char2_lie_hunter/canonical_catalog/canonical_master_catalog.json`
- Source catalog SHA-256: `23a7fbc831356ef07b5df5696258203c31ce086a0c1c5b24c33a6c6ff0fd144c`
- Packed binary cross-check (`catalog_index.bin` SHA-256): `2e9fdf838a8750e1850bc2a736ff30e9a04979c028785803b2721dea169b84df` (`7/7` exact triple-for-triple match)
- Total `64 <= d <= 126` catalog records processed: `254`
  - Explicit-tensor ordinary algebras evaluated: `7`
  - Procedural-only records skipped cleanly (`SKIPPED_NO_TENSOR`): `247`
- **`w2Lift == true` survivors**: `1`
- **`w2Lift == false` obstructed (`OBSTRUCTED_W2_JACOBI`)**: `6`
- Dual-verified explicit mod-4 witnesses (Rust + Python exhaustive `C(d,3)`): `1/1` Rust, `1/1` Python
- Quarantined rejects (`quarantine/w2_rejects.jsonl`): `0`

## Resource & Hardware Guardrails

- Machine ceiling: `steve-imac131` (6 GB RAM ceiling; `CARGO_BUILD_JOBS=2`, `RAYON_NUM_THREADS=2`)
- Hard Peak RSS guardrail: `< 256.0 MiB`
- Rust engine Peak RSS (`VmHWM`): `65.707 MiB` (`67284 KiB`)
- Python dual-verifier Peak RSS (`VmHWM`): `23.746 MiB` (`24316 KiB`)
- Overall Peak RSS: `65.707 MiB` (`PASS`, 3.90x headroom)
- Rust wall time: `48361 ms`; Python dual-verify wall time: `599 ms`; Total: `48960 ms`

## Mathematical Method (Exact Graded Block Decomposition)

For each explicit ordinary F_2 Lie algebra `L` of dimension `d`, we compute the exact
universal abelian grading `Z^r (+) F_2^s` satisfied by every nonzero structure constant
`c_{ij}^k = 1` (verified independently on every triple in both Python and Rust).
Because the Chevalley-Eilenberg coboundary maps `d_1: C^1(L,L) -> C^2(L,L)` and
`d_2: C^2(L,L) -> C^3(L,L)` are strictly equivariant under this grading, and the signed
mod-4 carry cocycle `Omega_2(s)` lies 100% in weight 0 (verified at runtime for every
nonzero entry), the system `d_2(x) = Omega_2(s)` decomposes exactly into disjoint weight
blocks with maximum single-block size `<= 15,372` variables:

1. Solve the weight-0 block via hybrid sparse/dense row-echelon F_2 elimination to decide
   exact `w2Lift` and `w2H3Rank` and extract an explicit mod-4 witness `c_tilde = s + 2x`.
2. Independently verify every explicit mod-4 witness across all `C(d,3)` ordered triples
   in both Rust and Python (completely independent of the grading).
3. Solve all remaining weight blocks `w != 0` one-by-one (freeing each block immediately
   to bound RAM) to obtain exact `dim B^3`, `dim Z^2`, `dim B^2`, `dim H^2`, and
   `w2BranchCount = 2^(dim H^2)` (for liftable algebras) or `0` (for obstructed algebras).

## Explicit-Tensor Sweep Results (`64 <= d <= 126`)

| ID | d | w2Lift | w2H3Rank | w2BranchCount | w2Regime | isRestrictedP2 | frob0 | dimDer | dimB3 | dimH2 | omega2Nnz | Z/F2 Grading | Blocks | MaxBlock | runtime_ms | w2WitnessSha256 |
| --- | ---: | --- | ---: | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | --- |
| `DESUP_NEW_ORD_d64_NEW_CSUP-047` | 64 | `false` | 1 | 0 | `OBSTRUCTED_W2_JACOBI` | `true` | 0 | 78 | 124942 | 64 | 3158 | Z^6+F2^6 | 5517 | 864 | 663 | null |
| `DESUP_NEW_ORD_d84_NEW_CSUP-051` | 84 | `false` | 1 | 0 | `OBSTRUCTED_W2_JACOBI` | `false` | 9 | 120 | 285849 | 39 | 22275 | Z^3+F2^3 | 421 | 5922 | 6262 | null |
| `DESUP_NEW_ORD_d90_NEW_CSUP-054` | 90 | `false` | 1 | 0 | `OBSTRUCTED_W2_JACOBI` | `false` | 3 | 114 | 352380 | 84 | 19676 | Z^3+F2^3 | 369 | 8010 | 7637 | null |
| `DESUP_NEW_ORD_d90_NEW_CSUP-055` | 90 | `false` | 1 | 0 | `OBSTRUCTED_W2_JACOBI` | `true` | 0 | 100 | 352440 | 10 | 28065 | Z^3+F2^4 | 510 | 6756 | 9059 | null |
| `DESUP_NEW_ORD_d90_NEW_CSUP-057` | 90 | `false` | 1 | 0 | `OBSTRUCTED_W2_JACOBI` | `false` | 3 | 114 | 352392 | 72 | 48947 | Z^3+F2^3 | 175 | 15372 | 19829 | null |
| `DESUP_NEW_ORD_d90_NEW_CSUP-058` | 90 | `true` | 0 | 16384 | `CHEVALLEY_LIFTABLE` | `true` | 0 | 105 | 352441 | 14 | 6360 | Z^7+F2^7 | 13119 | 1686 | 2161 | `ee56a1bce049f0eb...` |
| `DESUP_NEW_ORD_d93_NEW_CSUP-060` | 93 | `false` | 1 | 0 | `OBSTRUCTED_W2_JACOBI` | `false` | 1 | 99 | 389294 | 10 | 6101 | Z^4+F2^4 | 2673 | 2670 | 2727 | null |

## Key Mathematical Findings

1. **Single `W_2` survivor in `64 <= d <= 126`**: `DESUP_NEW_ORD_d90_NEW_CSUP-058` (`d=90`)
   is restricted (`isRestrictedP2 = true`, `frob0 = 0`, `dimDer = 105`, `dimH2 = 14`,
   `w2BranchCount = 16384`) and lifts flatly to `Z/4Z` (`w2Regime = CHEVALLEY_LIFTABLE`).
   Its explicit mod-4 skew-symmetric witness (`1,270` nonzero upper-triangular quads,
   `w2WitnessSha256 = ee56a1bce049f0ebaf703b72fdb67cab9f7528b4c3613550d05e825e68d936b0`)
   passed exhaustive `C(90,3) = 117,480`-triple mod-4 Jacobi verification in both Rust
   and Python.
2. **Six obstructed algebras (`OBSTRUCTED_W2_JACOBI`)**: The remaining six explicit
   desuperized ordinary simple algebras (`d=64`, `d=84`, three at `d=90`, and `d=93`)
   all carry a nontrivial Bockstein obstruction in `H^3(L, L)` (`w2H3Rank = 1`,
   `w2Lift = false`, `w2BranchCount = 0`). Notably, two of the six obstructed algebras
   (`DESUP_NEW_ORD_d64_NEW_CSUP-047` and `DESUP_NEW_ORD_d90_NEW_CSUP-055`) are
   Jacobson `[2]`-restricted (`frob0 = 0`) yet still obstructed at `Z/4Z`.
3. **Catalog derivation dimension cross-check**: Computed `dimDer` matched the catalog
   invariant `invariants.dim_der` exactly (`7/7`: `78, 120, 114, 100, 114, 105, 99`).

## Built-in Unit & Graded-vs-Ungraded Equivalence Tests

- `SHA256_NIST_Vectors`: `passed=true` (empty_ok=true abc_ok=true)
- `Classical_sl2_F2_Mod4_Witness`: `passed=true` (lift=Some(true) regime=CHEVALLEY_LIFTABLE dim_b3=Some(1) dim_h2=Some(5))
- `Kaplansky3_NonRestricted_Mod4_Witness`: `passed=true` (lift=Some(true) regime=NON_RESTRICTED_LIFTABLE dim_b3=Some(3) dim_h2=Some(2))
- `Corrupted_Jacobi_Guard`: `passed=true` (regime=CORRUPTED_JACOBI)
- `Timeout_ZeroBudget_Guard`: `passed=true` (regime=TIMEOUT_EXCEEDED)
- `GradedVsUngraded_Classical::psl_3_GF2`: `passed=true` (d=8 lift=Some(true) regime=CHEVALLEY_LIFTABLE dim_der=Some(8) dim_b3=Some(168) dim_h2=Some(0) blocks=31)
- `GradedVsUngraded_CITF::H2(2,2)_derived`: `passed=true` (d=14 lift=Some(false) regime=OBSTRUCTED_W2_JACOBI dim_der=Some(20) dim_b3=Some(1089) dim_h2=Some(9) blocks=82)
- `GradedVsUngraded_CITF::S_exp(3;1,1,1)_derived`: `passed=true` (d=14 lift=Some(true) regime=NON_RESTRICTED_LIFTABLE dim_der=Some(20) dim_b3=Some(1086) dim_h2=Some(12) blocks=85)

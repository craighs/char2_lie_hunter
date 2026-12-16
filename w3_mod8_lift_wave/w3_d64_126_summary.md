# d64_126_w3_mod8_lift_wave Summary (W_3(F_2) = Z/8Z)

## Overview

- Wave: `d64_126_w3_mod8_lift_wave`
- Target ring: `W_3(F_2) = Z/8Z` (flat skew-symmetric Jacobi liftability)
- Dimension filter: `64 <= d <= 126` (ordinary char-2 Lie algebras surviving `W_2 = Z/4Z`)
- Source `W_2` sweep (read-only): `/home/stevec/tasks/d64_126_w2_mod4_lift_wave/outputs/results_d64_126_w2_lift_sweep.json`
- Source `W_2` sweep SHA-256: `31ad679f3db666d42b05e241adf48e97072ebab5cea9f3117bb36592d27f193c`
- Source catalog SHA-256: `23a7fbc831356ef07b5df5696258203c31ce086a0c1c5b24c33a6c6ff0fd144c`
- Packed binary cross-check (`catalog_index.bin` SHA-256): `2e9fdf838a8750e1850bc2a736ff30e9a04979c028785803b2721dea169b84df` (`1/1` exact `SparseTriplesU16` match)
- Total `64 <= d <= 126` `w2Lift == true` survivors evaluated: `1`
  - **`w3Lift == true` survivors**: `0`
  - **`w3Lift == false` obstructed (`CHEVALLEY_W3_OBSTRUCTED`)**: `1`
- Dual-verified explicit mod-8 witnesses (`64 <= d <= 126`): `0/0` Rust, `0/0` Python
- Dual-verified explicit mod-8 reference self-test witnesses (`d <= 15`): `4/4` Rust + Python exhaustive `C(d,3)`
- Dual-verified `W_3` exhaustive obstructions (`64 <= d <= 126`): `1/1` Rust + Python (`0 / 16,384` mod-4 branches)
- Quarantined rejects (`quarantine/w3_rejects.jsonl`): `0`

## Resource & Hardware Guardrails

- Machine ceiling: `steve-imac131` (6 GB RAM ceiling; `CARGO_BUILD_JOBS=2`, `RAYON_NUM_THREADS=2`)
- Hard Peak RSS guardrail: `< 256.0 MiB`
- Rust graded engine Peak RSS (`VmHWM`): `16.719 MiB` (`17120 KiB`)
- Python dual-verifier Peak RSS (`VmHWM`): `106.094 MiB` (`108640 KiB`)
- Overall Peak RSS: `106.094 MiB` (`PASS`, `2.41x` headroom)
- Rust wall time: `3918 ms`; Python dual-verify wall time: `7696 ms`; Total: `11614 ms`

## Mathematical Method (Exact Graded Cohomology & Quadratic Obstruction Map)

For the `W_2`-liftable explicit ordinary `F_2` Lie algebra `DESUP_NEW_ORD_d90_NEW_CSUP-058` (`d=90`),
every nonzero structure constant `c_{ij}^k = 1` preserves the exact universal abelian grading
`G = Z^7 (+) F_2^7` (verified independently on all `1,152` triples in both Rust and Python).
Because the Chevalley-Eilenberg differentials `d_1: C^1 -> C^2` and `d_2: C^2 -> C^3` are strictly
`G`-equivariant, the cohomology complex decomposes into `13,119` disjoint weight blocks with maximum
block size `1,686` variables:

1. Solve each weight block `w in G` sequentially (freeing immediately to keep Rust `VmHWM = 16.719 MiB`):
   gauge-fix `C^2_w` modulo `B^2_w = im(d_1^(w))`, factor `d_2^(w)|_{S_w}` by column-space F_2 echelon
   reduction, extract the exact weight-0 particular mod-4 lift `x_0` (`d_2^(0)(x_0) = Omega_2(s)`),
   and collect the exact homogeneous basis `{h_0, ..., h_13}` of `H^2(L, L)` (`dim H^2 = 14`,
   distributed across `14` distinct nonzero weight blocks).
2. Evaluate `Omega_3(x_0)`, `Omega_3(x_0 ^ h_a)` (`a = 0..13`), and the Nijenhuis-Richardson brackets
   `NR(h_a, h_b)` (`a < b`) directly across all `C(90, 3) = 117,480` triples, partition their support
   dynamically by exact weight `w in G` (`113` active `W_3` blocks), and reduce
   each active block canonically modulo `B^3_w` to build the exact quadratic obstruction map
   `f: H^2(L, L) -> V <= H^3(L, L)`.
3. Cross-check `f(lambda)` against direct non-shortcut `Omega_3(x_0 ^ sum lambda_a h_a)` canonical
   reductions on multi-bit masks (`quadraticCrosscheckPassed = true`), then evaluate all `2^14 = 16,384`
   inequivalent mod-4 branches exhaustively via Gray-code traversal in BOTH Rust and Python.

## W_3 = Z/8Z Sweep Result (`64 <= d <= 126`)

| ID | d | w2Regime | dimH2 | w3Lift | w3H3Rank | w3BaseH3Rank | w3H3ImageDim | Mode | Liftable / Tested | w3Regime | w3WitnessSha256 | runtime_ms |
| --- | ---: | --- | ---: | --- | ---: | ---: | ---: | --- | ---: | --- | --- | ---: |
| `DESUP_NEW_ORD_d90_NEW_CSUP-058` | 90 | `CHEVALLEY_LIFTABLE` | 14 | `false` | 1 | 1 | 105 | `EXHAUSTIVE_QUADRATIC` | 0 / 16384 | `CHEVALLEY_W3_OBSTRUCTED` | null | 3507 |

## Key Mathematical Findings

1. **Exhaustive `W_3 = Z/8Z` Obstruction of `DESUP_NEW_ORD_d90_NEW_CSUP-058` (`0 / 16,384` branches):**
   The sole `W_2` survivor in `64 <= d <= 126` breaks exhaustively across **all 16,384 / 16,384**
   inequivalent mod-4 cohomology branches (`w3Lift = false`, `w3H3Rank = 1`, `w3Regime = CHEVALLEY_W3_OBSTRUCTED`).
   Consequently, **0** explicit-tensor ordinary char-2 Lie algebras in `64 <= d <= 126` lift to `Z/8Z`,
   terminating the `64 <= d <= 126` Witt lift tower cleanly at level `W_3`.
2. **Double-Overdetermined Structural Proof (Independently Dual-Verified in Rust & Python):**
   - The `14` homogeneous `H^2(L, L)` basis cocycles occupy `14` distinct nonzero weights in `Z^7 (+) F_2^7`,
     forming `7` opposite pairs `w_i + w_{13-i} = 0` (`i = 0..6`), all sharing the same nonzero `F_2`-parity
     mask `1110000`.
   - **Weight-0 obstruction alone (`0 / 16,384`):** Projecting `f(lambda)` onto the single weight-0 block
     `H^3_0(L, L)` gives `f(lambda)_0 = r_0 + sum_{i=0}^6 lambda_i lambda_{13-i} Q_{i,13-i}`, which
     vanishes on **`0 / 16,384`** branches because `r_0` lies
     outside `span(Q_{0,13}, ..., Q_{6,7})` in `H^3_0(L, L)`.
   - **Off-zero linear obstructions (`14/14` in `w_a` and `14/14` in `2 w_a`):** Because every quadratic
     term `Q_{c,d}` has `F_2`-parity `0000000` while every `w_a` has `F_2`-parity `1110000`, no quadratic
     term can cancel `L_a` in weight `w_a`. Pure Python verified `L_a != 0` in weight `w_a` for all
     `14/14` cocycles and in weight `2 w_a` for all
     `14/14` cocycles, independently obstructing all `16,383` nonzero
     branches while `r_0 != 0` obstructs `lambda = 0`.
   - **Direct non-shortcut checks:** `32` direct mod-8 Jacobiator
     reductions in Rust + `4` in pure Python (plus the input `W_2`
     mod-4 witness from `d64_126_w2_mod4_lift_wave`) all independently confirm `Omega_3 not in B^3`.
3. **Exact Parallel to the `D_n'` (`n` odd, `v_2 = 2`) Chevalley Cartan-SNF Level Law:**
   Compare `Chev_D5_prime_d44` (`D_5'`, rank `n = 5`, `d = 2n^2 - n - 1 = 44`, `dim Der = 55`,
   `dim H^2 = 2n = 10`, `w3H3ImageDim = C(11, 2) = 55`, `0 / 1,024` liftable at `W_3`) with
   `DESUP_NEW_ORD_d90_NEW_CSUP-058` (`rank = 7` torus `Z^7`, `d = 2(7)^2 - 7 - 1 = 90`,
   `dim Der = 105`, `dim H^2 = 14`, `w3H3ImageDim = C(15, 2) = 105`, `0 / 16,384` liftable at `W_3`).
   Both are Jacobson `[2]`-restricted (`frob0 = 0`), survive `W_2 = Z/4Z`, and break exhaustively
   across 100% of mod-4 branches at `W_3 = Z/8Z` (`v_2(det(D_n)) = v_2(4) = 2`).

## Explicit Mod-8 Reference Self-Test Witnesses (Dual-Verified in Rust & Python)

Because `0` algebras in `64 <= d <= 126` lift to `Z/8Z`, the Rust and Python explicit mod-8 witness
verifiers and canonical `w3_mod8_witness_v1` SHA-256 hashers were also dual-verified end-to-end on
all `4` liftable reference self-test algebras:

| Reference ID | d | nnz (mod 8) | C(d,3) Checked | `w3WitnessSha256` (`w3_mod8_witness_v1`) | Rust+Python Dual-Verified |
| --- | ---: | ---: | ---: | --- | --- |
| `CITF::S_exp(3;1,1,1)_derived` | 14 | 60 | 364 | `48e4c9f5535ee8b097a4f9ae25c0d3dca23487bb6817c76f569ef534731950f9` | `true` |
| `Classical::psl_3_GF2` | 8 | 21 | 56 | `799dccb933ed11c1711dad985733fcbb482390ce1ab53fb975f3fb6e7421ae73` | `true` |
| `Classical::psl_4_GF2` | 14 | 60 | 364 | `7d973d4165cda68ef1eca2c7a5743f630ed45cd2fc69dcc035fedc44ea2db81f` | `true` |
| `Kap3_6_H2_Simple_Class_11` | 15 | 60 | 455 | `bdedfa57effb4811b4cdcbc5f06d301d9dbc30c8a62a337ea72e3539e8176677` | `true` |

## Built-In Unit, Graded-vs-Ungraded & Historical Equivalence Tests

- `SHA256_NIST_Vectors`: `passed=true` (empty_ok=true abc_ok=true)
- `Classical_sl2_F2_Mod8_Witness`: `passed=true` (lift=Some(true) regime=CHEVALLEY_W3_LIFTABLE dimH2=Some(5) verified=Some(true))
- `Kaplansky3_NonRestricted_Mod8_Witness`: `passed=true` (lift=Some(true) regime=NON_RESTRICTED_W3_LIFTABLE dimH2=Some(2) branches=Some(4)/Some(4))
- `Corrupted_Jacobi_Guard`: `passed=true` (regime=CORRUPTED_JACOBI)
- `Timeout_ZeroBudget_Guard`: `passed=true` (regime=TIMEOUT_EXCEEDED)
- `GradedVsUngraded_CITF::S_exp(3;1,1,1)_derived`: `passed=true` (d=14 lift=Some(true) dimH2=Some(12) liftable=Some(64)/Some(4096) baseH3Rk=Some(0) imgDim=Some(14) mode=EXHAUSTIVE_QUADRATIC blocks=85 activeW3=19 eq_gu=true eq_hist=true)
- `GradedVsHistorical_Chev_D5_prime_d44`: `passed=true` (d=44 lift=Some(false) regime=CHEVALLEY_W3_OBSTRUCTED dimH2=Some(10) liftable=Some(0)/Some(1024) baseH3Rk=Some(1) imgDim=Some(55) mode=EXHAUSTIVE_QUADRATIC blocks=2011 activeW3=61 directChecks=32 eq_hist=true)
- `GradedVsUngraded_Classical::psl_3_GF2`: `passed=true` (d=8 lift=Some(true) dimH2=Some(0) liftable=Some(1)/Some(1) baseH3Rk=Some(0) imgDim=Some(0) mode=EXACT_IDENTICALLY_ZERO blocks=31 activeW3=1 eq_gu=true eq_hist=true)
- `GradedVsUngraded_Classical::psl_4_GF2`: `passed=true` (d=14 lift=Some(true) dimH2=Some(20) liftable=Some(120)/Some(1048576) baseH3Rk=Some(1) imgDim=Some(27) mode=EXHAUSTIVE_QUADRATIC blocks=135 activeW3=29 eq_gu=true eq_hist=true)
- `GradedVsUngraded_Kap3_6_H2_Simple_Class_11`: `passed=true` (d=15 lift=Some(true) dimH2=Some(14) liftable=Some(32)/Some(16384) baseH3Rk=Some(0) imgDim=Some(9) mode=EXACT_AFFINE_SOLVER blocks=32 activeW3=2 eq_gu=true eq_hist=true)

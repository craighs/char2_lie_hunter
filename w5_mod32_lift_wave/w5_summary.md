# W_5(F_2) = Z/32Z Skew-Symmetric Jacobi Lift Sweep & Exact Characteristic-0 Z-Jacobi Upgrade

- **Wave:** `w5_mod32_lift_wave`
- **Host Guardrails:** 6 GB RAM ceiling; HARD guardrail Peak RSS < 64 MiB/worker (< 256 MiB total); `CARGO_BUILD_JOBS=2`; `RAYON_NUM_THREADS=2`
- **Measured Peak RSS (`VmHWM`):** Rust engine = `53.31 MiB` (`54588 KiB`), Python dual-verifier = `28.10 MiB` (`28772 KiB`) -- **PASS** (< 64.00 MiB)
- **Total Rust Sweep + Hensel Wall Time:** `32288 ms` (32.29 s)
- **Independent Dual Verification:** `21 / 21` binary-vs-JSON F_2 tensors cross-verified; `21 / 21` input mod-16 witnesses re-verified; `21 / 21` explicit mod-32 witnesses dual-verified in **both** Rust and Python; `21 / 21` explicit exact characteristic-0 `Z`-Jacobi witnesses (no denominators) dual-verified in **both** Rust and Python (`0` quarantined rejects)
- **Encoding & Atomicity:** Strict 7-bit ASCII; atomic writes (`.tmp` + `flush` + `os.fsync()` + `os.replace`)

---

## 1. Executive Summary

### Part A: Explicit `W_5 = Z/32Z` Skew-Symmetric Jacobi Witness Sweep (`21 / 21` Liftable)

Starting directly from each of the **21** verified `W_4 = Z/16Z` survivor witnesses (`6` `CHEVALLEY_W4_LIFTABLE` + `15` `NON_RESTRICTED_W4_LIFTABLE`: `11` orthogonal + `4` octonion-derivation), we solved the exact `F_2`-affine `W_5` obstruction system over all `2^(dim H^2)` inequivalent mod-16 lifts sitting above `mu_4 mod 8`:

```text
g_5(gamma) = [Omega_5(hat_mu_4 + 8*gamma)] = r_0^(5) + T^(5)(gamma)  in H^3(L, L)
```

Every single one of the **21 / 21** `W_4` survivors lifts cleanly to an explicit, dual-verified (Rust + Python) skew-symmetric Jacobi-valid witness over `W_5 = Z/32Z` (`0` obstructed, `21/21` affine cross-check passed, `21/21` tangent rank `T^(5) == T^(4)` exact match, `21/21` `w5WitnessSha256` bit-for-bit Rust-vs-Python agreement).

| `w5Regime` | Count | Share of 21 | Mod-32 Witness (Rust + Py) | Exact `Z`-Jacobi (Rust + Py) | Notes |
|---|---:|---:|---:|---:|---|
| `CHEVALLEY_W5_LIFTABLE` | **6** | 28.57% | 6 / 6 | **6 / 6** | 4 direct (`psl_3, psl_5, psu_5, psl_7`) + 2 upgraded via `3*mu_5` (`psl_4`, `psu_7`) |
| `NON_RESTRICTED_W5_LIFTABLE` | **15** | 71.43% | 15 / 15 | **15 / 15** | 11/11 orthogonal direct (`|C|<=1`) + 4/4 octonion `Der(O)` upgraded via `3*mu_5` |
| `CHEVALLEY_W5_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | 0 / 0 | Zero Chevalley casualties at `W_5` |
| `NON_RESTRICTED_W5_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | 0 / 0 | Zero non-restricted casualties at `W_5` |
| **Total** | **21** | **100.00%** | **21 / 21** | **21 / 21 (100.00%)** | **All 21 survivors now have explicit exact char-0 `Z`-Jacobi witnesses without denominators** |

### Part B: Headline Discovery -- All `21 / 21` Survivors Upgrade to Explicit Exact Characteristic-0 `Z`-Jacobi Witnesses!

In `w4_mod16_lift_wave`, **15 / 21** survivors already had exact characteristic-0 `Z`-Jacobi brackets directly from their centered mod-16 witnesses, while **6 / 21** did not (`5` of the `6` `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` algebras: `Classical::psl_4_GF2`, `CITF::S_exp(3;1,1,1)_derived`, `CITF::Res_GF4_S_exp_14`, `BGLLS-GAL-046`, `BGLLS-GAL-047`, plus `1` rigid Chevalley algebra `psu_7_GF2_d48`).

Executing verified Hensel refinement from `W_5 = Z/32Z` through **`W_20 = Z / 2^20 Z` (`Z / 1,048,576 Z`)** followed by exact rational reconstruction revealed why all 6 failed direct centered `Z`-Jacobi in the raw `B^2`-fixed gauge:

1. **Exact `Z[1/3]` Convergence on All 6 Remaining Survivors:** Every single one of the 6 non-direct survivors converges 2-adically to an **exact characteristic-0 `Z[1/3]`-Jacobi Lie algebra** whose ONLY odd denominator is **`3`** (which has infinite periodic 2-adic expansion `1/3 = 11 mod 32 = ...0101011_2` in `Z_2` -- arising structurally from the triple bond of `G_2` / `Der(O)` on `psl_4_GF2` and the 4 octonion-derivation algebras, and from the `F_4/F_2` quadratic discriminant `-3` in the gauge-fixed basis of `psu_7_GF2_d48`).
2. **Exact Denominator Clearing Without Altering the Mod-2 Basis (`e_i' = 3 e_i`):** Because `3 == 1 (mod 2)` is an odd unit in `Z_{(2)}`, the uniform basis rescaling `e_i' = 3 e_i` (`P = 3 I_d in GL_d(Z_{(2)})`, `P == I_d mod 2`) is an exact isomorphism of `Z_{(2)}`-Lie algebras (and `Q`-Lie algebras!) that induces the **identity map** on the `F_2`-reduction `L = L_{Z_{(2)}} / 2 L_{Z_{(2)}}`. Under `e_i' = 3 e_i`, the structure constants transform as `C_{ij}^k = 3 * c_{ij}^k`.
3. **Immediate Closure Already at Mod 32 (`centered(3 * mu_5 mod 32)`):** For **all 6 / 6** upgraded algebras, the scaled bracket `C_{ij}^k = 3 * c_{ij}^k` has `max |C_{ij}^k| <= 12 < 16` (specifically `<= 6` for `BGLLS-GAL-046`, `BGLLS-GAL-047`, `psu_7_GF2_d48`; `<= 9` for `Classical::psl_4_GF2`; `<= 12` for `S_exp(3;1,1,1)_derived` and `Res_GF4_S_exp_14`). Consequently, **`centered(3 * mu_5 mod 32)`** ALREADY equals the exact integer bracket `C` verbatim with **zero denominators**, **`gcd(C) = 1`** (primitive `Z`-lattice), bit-for-bit identical mod-2 reduction, exact congruence `3 * mu_20 == C (mod 2^19)`, and **zero Jacobi failures over `Z`** across all `C(d,3)*d` equations!
4. **Full Semisimplicity Over `Q` (`21 / 21`):** Independent Python verification of the Killing form `K_{xy} = Tr(ad(x) ad(y))` modulo `p = 1,000,003` confirms **`rank_Q(K) = d` (full rank)** on **all 21 / 21** exact `Z`-Jacobi witnesses, proving every single characteristic-0 lift is a non-degenerate semisimple Lie algebra over `Q`.

**Bottom-Line Exact `Z`-Jacobi Tally:** **`21 / 21` (100.00%)** of the verified `W_4` / `W_5` survivors now have explicit, dual-verified (Rust + Python), primitive (`gcd = 1`) exact characteristic-0 `Z`-Jacobi witnesses without denominators (`15` direct centered mod-16/mod-32 witnesses + `6` odd-unit `e_i' = 3 e_i` upgraded witnesses from `Z[1/3]` Hensel limits).

---

## 2. Full Part A Table: Explicit `W_5 = Z/32Z` Sweep on All 21 `W_4` Survivors

| `d` | Record ID | Class | `dim H^2` | `w5Lift` | `w5H3Rank` | `T^(5)` rk | `w5BranchCount` | Liftable Branches | `w5Regime` | `w5WitnessSha256` (prefix) | `ms` |
|---:|---|---|---:|---|---:|---:|---:|---:|---|---|---:|
| 8 | `Classical::psl_3_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W5_LIFTABLE` | `d89dc0d1b099..` | 0 |
| 10 | `Orthogonal::o_I_prime_5` | Orthogonal | 4 | `true` | 0 | 0 | 16 | 16 | `NON_RESTRICTED_W5_LIFTABLE` | `2c430015e607..` | 0 |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | Octonion | 12 | `true` | 0 | 3 | 4,096 | 512 | `NON_RESTRICTED_W5_LIFTABLE` | `49c41f2cd3fe..` | 3 |
| 14 | `Classical::psl_4_GF2` | Chevalley | 20 | `true` | 0 | 13 | 1,048,576 | 128 | `CHEVALLEY_W5_LIFTABLE` | `ba8894adfbc7..` | 3 |
| 15 | `14` | Orthogonal | 10 | `true` | 0 | 0 | 1,024 | 1,024 | `NON_RESTRICTED_W5_LIFTABLE` | `bc18cc2b3c5a..` | 5 |
| 15 | `Kap3_6_H2_Simple_Class_11` | Orthogonal | 14 | `true` | 0 | 9 | 16,384 | 32 | `NON_RESTRICTED_W5_LIFTABLE` | `4c842e74c345..` | 3 |
| 21 | `Orthogonal::o_I_prime_7` | Orthogonal | 6 | `true` | 0 | 0 | 64 | 64 | `NON_RESTRICTED_W5_LIFTABLE` | `fc3bf06bc41f..` | 12 |
| 24 | `Classical::psl_5_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W5_LIFTABLE` | `c0507b42043a..` | 17 |
| 24 | `Galois::psu_5_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W5_LIFTABLE` | `13d0d84d7e56..` | 20 |
| 28 | `CITF::Res_GF4_S_exp_14` | Octonion | 24 | `true` | 0 | 6 | 16,777,216 | 262,144 | `NON_RESTRICTED_W5_LIFTABLE` | `afbb01d62317..` | 57 |
| 28 | `Orthogonal::o_I_prime_8` | Orthogonal | 7 | `true` | 0 | 0 | 128 | 128 | `NON_RESTRICTED_W5_LIFTABLE` | `29dbb74b53b4..` | 42 |
| 36 | `Kap_4_1(6)_d36` | Orthogonal | 6 | `true` | 0 | 0 | 64 | 64 | `NON_RESTRICTED_W5_LIFTABLE` | `27bdd426b53f..` | 214 |
| 36 | `o_I_prime(9)_d36` | Orthogonal | 8 | `true` | 0 | 0 | 256 | 256 | `NON_RESTRICTED_W5_LIFTABLE` | `08eb3e868c51..` | 192 |
| 42 | `BGLLS-GAL-046` | Octonion | 36 | `true` | 0 | 9 | 68,719,476,736 | 134,217,728 | `NON_RESTRICTED_W5_LIFTABLE` | `cdc007c4e07f..` | 654 |
| 45 | `o_I_prime(10)_d45` | Orthogonal | 9 | `true` | 0 | 0 | 512 | 512 | `NON_RESTRICTED_W5_LIFTABLE` | `06c9ba2e26ec..` | 843 |
| 48 | `psl_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W5_LIFTABLE` | `56b700be1e7c..` | 1020 |
| 48 | `psu_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W5_LIFTABLE` | `d33e2465917c..` | 1406 |
| 55 | `Kap_3(11)_oI_prime_d55` | Orthogonal | 10 | `true` | 0 | 0 | 1,024 | 1,024 | `NON_RESTRICTED_W5_LIFTABLE` | `1cb001c50e28..` | 3209 |
| 56 | `BGLLS-GAL-047` | Octonion | 48 | `true` | 0 | 12 | 281,474,976,710,656 | 68,719,476,736 | `NON_RESTRICTED_W5_LIFTABLE` | `5aa148eb8ebd..` | 4237 |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | Orthogonal | 18 | `true` | 0 | 0 | 262,144 | 262,144 | `NON_RESTRICTED_W5_LIFTABLE` | `f173355952f1..` | 9356 |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | Orthogonal | 42 | `true` | 0 | 0 | 4,398,046,511,104 | 4,398,046,511,104 | `NON_RESTRICTED_W5_LIFTABLE` | `55a9f6f8fe27..` | 10497 |

---

## 3. Full Part B Table: Exact Characteristic-0 `Z`-Jacobi Upgrade & Semisimplicity Audit

| `d` | Record ID | `W_4` Readiness | Direct `Z` (16/32) | Hensel `W_m` | Scale `s` | Exact `Z` | `max |C|` | `gcd` | `rank(K)` | `exactZWitnessSha256` (prefix) | Upgrade Mechanism |
|---:|---|---|---|---|---:|---|---:|---:|---:|---|---|
| 8 | `Classical::psl_3_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 3 | 1 | 8/8 | `77fa1d7494cd..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 10 | `Orthogonal::o_I_prime_5` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 10/10 | `dabeb87d871e..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_20` | 3 | `true` | 12 | 1 | 14/14 | `98dbdb8e41bf..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 14 | `Classical::psl_4_GF2` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_20` | 3 | `true` | 9 | 1 | 14/14 | `2020903c1e86..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 15 | `14` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 15/15 | `7f3d466bd83d..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 15 | `Kap3_6_H2_Simple_Class_11` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 15/15 | `8b1ce5a47996..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 21 | `Orthogonal::o_I_prime_7` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 21/21 | `46954bdc1bc5..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 24 | `Classical::psl_5_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 6 | 1 | 24/24 | `3c08c7b80a21..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 24 | `Galois::psu_5_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 3 | 1 | 24/24 | `6062e5e2f151..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 28 | `CITF::Res_GF4_S_exp_14` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_20` | 3 | `true` | 12 | 1 | 28/28 | `2519ddd9b947..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 28 | `Orthogonal::o_I_prime_8` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 28/28 | `dc31b9ab59e5..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 36 | `Kap_4_1(6)_d36` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 36/36 | `83b16dbd86aa..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 36 | `o_I_prime(9)_d36` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 36/36 | `f039fa965a51..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 42 | `BGLLS-GAL-046` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_20` | 3 | `true` | 6 | 1 | 42/42 | `51830f327bb2..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 45 | `o_I_prime(10)_d45` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 45/45 | `5aa5938e80dc..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 48 | `psl_7_GF2_d48` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 6 | 1 | 48/48 | `42c16a334253..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 48 | `psu_7_GF2_d48` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | N/N | `W_20` | 3 | `true` | 6 | 1 | 48/48 | `03980fde40fc..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 55 | `Kap_3(11)_oI_prime_d55` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 55/55 | `c8f13b9f75a3..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 56 | `BGLLS-GAL-047` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_20` | 3 | `true` | 6 | 1 | 56/56 | `3ca95dd449e5..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 63/63 | `92200843f97d..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_5` | 1 | `true` | 1 | 1 | 63/63 | `c22acf630ecc..` | `DIRECT_CENTERED_MOD16_AND_MOD32` |

### Breakdown of the 6 `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` Algebras + `psu_7_GF2_d48`

- **`Kap3_6_H2_Simple_Class_11` (`o_I'(6)`, `d=15`):** Already exact `Z`-Jacobi directly at mod 16 and mod 32 (`s = 1`, `max |C| = 1`, `gcd = 1`, `rank(K) = 15/15`).
- **`Classical::psl_4_GF2` (`G_2`, `d=14`):** Note that `mu_4` required a nonzero `8*gamma_star` step to reach `mu_5`; once at `mu_5`, its Hensel limit `W_20` converges to `Z[1/3]`, and `centered(3 * mu_5 mod 32)` yields exact `Z`-Jacobi (`s = 3`, `max |C| = 9`, `gcd = 1`, `rank(K) = 14/14`).
- **`CITF::S_exp(3;1,1,1)_derived` (`Der(O)`, `d=14`) & `CITF::Res_GF4_S_exp_14` (`d=28`):** Both converge over `W_20` to `Z[1/3]`, and `centered(3 * mu_5 mod 32)` yields exact `Z`-Jacobi (`s = 3`, `max |C| = 12`, `gcd = 1`, full Killing rank `14/14` and `28/28`).
- **`BGLLS-GAL-046` (`Der(O) tensor F_8`, `d=42`) & `BGLLS-GAL-047` (`Der(O) tensor F_16`, `d=56`):** Both converge over `W_20` to `Z[1/3]`, and `centered(3 * mu_5 mod 32)` yields exact `Z`-Jacobi (`s = 3`, `max |C| = 6`, `gcd = 1`, full Killing rank `42/42` and `56/56`).
- **`psu_7_GF2_d48` (Rigid Chevalley `su_7`, `d=48`, `dim H^2 = 0`):** The unique rigid Chevalley survivor whose raw mod-16 witness was not yet over `Z`; Hensel refinement to `W_20` proved exact `Z[1/3]` convergence (denominator `3` only), and `centered(3 * mu_5 mod 32)` yields an exact `Z`-Jacobi witness (`s = 3`, `max |C| = 6`, `gcd = 1`, full Killing rank `48/48`).

---

## 4. Red-Team / Truthmode Safeguards & Resource Audit

- **Peak RSS Guardrail (`< 64 MiB` / worker):** Rust single-worker Peak RSS (`VmHWM`) = **`53.31 MiB`** (`54,588 KiB`); Python verifier Peak RSS (`VmHWM`) = **`28.10 MiB`** (`28,772 KiB`) -- both strictly below the `64.00 MiB` hard ceiling.
- **Read-Only Isolation:** Zero modifications to `/home/stevec/rust_projects/char2_lie_hunter` or any other `~/tasks/*` directory.
- **Independent Dual-Verification Matrix:**
  - `21 / 21` binary-vs-JSON `F_2` tensor cross-verification (`0` mismatches) and harvested `results_05_w4_lift_sweep.json` SHA-256 identity match.
  - `21 / 21` input mod-16 witnesses independently re-verified in Rust (mod-16 Jacobi + `w4WitnessSha256` match).
  - `21 / 21` exact F_2-affine `W_5` linearity cross-checks passed against direct non-shortcut mod-32 Jacobiator reductions, and `21 / 21` tangent rank match `T^(5) == T^(4)`.
  - `21 / 21` explicit `W_5 = Z/32Z` witnesses independently verified in **both** Rust and Python (skew-symmetry mod 32, mod-2 reduction, mod-8 consistency with `W_4`, full `C(d,3)*d` mod-32 Jacobi, bit-for-bit `w5WitnessSha256` agreement).
  - `21 / 21` explicit exact characteristic-0 `Z`-Jacobi witnesses independently verified in **both** Rust (`i128`) and Python (arbitrary-precision `int`) with bit-for-bit `exactZWitnessSha256` agreement, primitive `gcd = 1`, full Killing rank `d/d`, and `6 / 6` Hensel `W_20` rational reconstruction verification.
  - `0` quarantined rejects (`quarantine/w5_rejects.jsonl` empty).

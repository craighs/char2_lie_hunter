# W_7(F_2) = Z/128Z Skew-Symmetric Jacobi Lift Sweep & Exact Characteristic-0 Z-Jacobi Audit

- **Wave:** `w7_mod128_lift_wave`
- **Host Guardrails:** 6 GB RAM ceiling; HARD guardrail Peak RSS < 64 MiB/worker (< 256 MiB total); `CARGO_BUILD_JOBS=2`; `RAYON_NUM_THREADS=2`
- **Measured Peak RSS (`VmHWM`):** Rust engine = `53.01 MiB` (`54284 KiB`), Python dual-verifier = `29.39 MiB` (`30096 KiB`) -- **PASS** (< 64.00 MiB)
- **Total Rust Sweep + Hensel Wall Time:** `34929 ms` (34.93 s)
- **Independent Dual Verification:** `21 / 21` binary-vs-JSON F_2 tensors cross-verified; `21 / 21` input mod-64 witnesses re-verified; `21 / 21` explicit mod-128 witnesses dual-verified in **both** Rust and Python; `21 / 21` explicit exact characteristic-0 `Z`-Jacobi witnesses (no denominators) dual-verified in **both** Rust and Python (`0` quarantined rejects)
- **Encoding & Atomicity:** Strict 7-bit ASCII; atomic writes (`.tmp` + `flush` + `os.fsync()` + `os.replace`)

---

## 1. Executive Summary

### Part A: Explicit `W_7 = Z/128Z` Skew-Symmetric Jacobi Witness Sweep (`21 / 21` Liftable)

Starting directly from each of the **21** verified `W_6 = Z/64Z` survivor witnesses (`6` `CHEVALLEY_W6_LIFTABLE` + `15` `NON_RESTRICTED_W6_LIFTABLE`: `11` orthogonal + `4` octonion-derivation), we solved the exact `F_2`-affine `W_7` obstruction system over all `2^(dim H^2)` inequivalent mod-64 lifts sitting above `mu_6 mod 32`:

```text
g_7(gamma) = [Omega_7(hat_mu_6 + 32*gamma)] = r_0^(7) + T^(7)(gamma)  in H^3(L, L)
```

Every single one of the **21 / 21** `W_6` survivors lifts cleanly to an explicit, dual-verified (Rust + Python) skew-symmetric Jacobi-valid witness over `W_7 = Z/128Z` (`0` obstructed, `21/21` affine cross-check passed, `21/21` tangent rank `T^(7) == T^(6)` exact match, `21/21` mod-32 compatibility with `mu_6`, `21/21` `w7WitnessSha256` bit-for-bit Rust-vs-Python agreement).

| `w7Regime` | Count | Share of 21 | Mod-128 Witness (Rust + Py) | Exact `Z`-Jacobi (Rust + Py) | Notes |
|---|---:|---:|---:|---:|---|
| `CHEVALLEY_W7_LIFTABLE` | **6** | 28.57% | 6 / 6 | **6 / 6** | 4 direct (`psl_3, psl_5, psu_5, psl_7`) + 2 direct via `3*mu_7 mod 128` (`psl_4`, `psu_7`) |
| `NON_RESTRICTED_W7_LIFTABLE` | **15** | 71.43% | 15 / 15 | **15 / 15** | 11/11 orthogonal direct (`|C|<=1`) + 4/4 octonion `Der(O)` direct via `3*mu_7 mod 128` |
| `CHEVALLEY_W7_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | 0 / 0 | Zero Chevalley casualties at `W_7` |
| `NON_RESTRICTED_W7_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | 0 / 0 | Zero non-restricted casualties at `W_7` |
| **Total** | **21** | **100.00%** | **21 / 21** | **21 / 21 (100.00%)** | **All 21 survivors carry explicit exact char-0 `Z`-Jacobi witnesses without denominators** |

### Part B: Exact Characteristic-0 `Z`-Jacobi Upgrade & `W_24` Hensel Stability Audit (`21 / 21`)

Testing centered mod-128 witnesses (`centered(mu_7 mod 128)`) and odd-unit rescaled witnesses (`centered(3 * mu_7 mod 128)`) together with verified Hensel refinement from `W_7 = Z/128Z` through **`W_24 = Z / 2^24 Z` (`Z / 16,777,216 Z`)** confirms complete characteristic-0 stability across the entire 21-algebra survivor cohort -- now with **zero top-bit pinning ambiguities remaining at raw mod 128**:

1. **Direct Centered Mod-128 Exact `Z`-Jacobi (`15 / 21`):** All **15** previously direct survivors (`4` rigid Chevalley + `11` orthogonal `o_I'` / `so_n` algebras) remain exact characteristic-0 `Z`-Jacobi directly from `centered(mu_7 mod 128)` (`scale = 1`, `gcd = 1`, `max |C| <= 6` for Chevalley and `max |C| = 1` for all 11 orthogonal algebras).
2. **Immediate Raw Mod-128 Odd-Unit `e_i' = 3 e_i` Denominator-Clearing Exact `Z`-Jacobi (`6 / 21`, `0` Hensel-pinned):** All **6 / 6** remaining survivors (`Classical::psl_4_GF2`, `CITF::S_exp(3;1,1,1)_derived`, `CITF::Res_GF4_S_exp_14`, `BGLLS-GAL-046`, `BGLLS-GAL-047`, and `psu_7_GF2_d48`) now close **immediately at raw mod 128** via `centered(3 * mu_7 mod 128)` (`s = 3`, `gcd = 1`, `max |C| <= 12`, exact congruence `3 * mu_7 == C (mod 128)` with **zero Jacobi failures over `Z`**) AND are independently verified 2-adically through **`W_24 = Z / 2^24 Z`** (`m = 8..24` mod `2^m`, exact congruence `3 * mu_24 == C (mod 2^23)`, and independent Python rational reconstruction modulo `2^23`).
   - **Top-Bit Pinning Confirmed on `Classical::psl_4_GF2`:** At `W_6 = Z/64Z`, `Classical::psl_4_GF2` carried an unpinned `2^5 = 32` `Z^2(L,L)` top-bit on 3 entries (`(4,8,2)`, `(4,12,10)`, `(8,12,9)` with `mu_6 = 10` vs `42 == -2/3 mod 64`). Lifting to `W_7 = Z/128Z` pins all 3 entries directly to `mu_7 = 42` (`3 * 42 = 126 == -2 mod 128`), closing the exact integer `G_2` bracket (`max |C| = 9`, `gcd = 1`) directly at raw mod 128 without further Hensel pinning.
3. **Cross-Wave Exact `Z` Stability (`21 / 21`):** Independent entry-by-entry comparison confirms `21 / 21` exact `Z`-Jacobi structure-constant tensors recovered at `W_7` are bit-for-bit identical to the exact `Z` brackets certified in `w6_mod64_lift_wave`.
4. **Full Semisimplicity Over `Q` (`21 / 21`):** Independent Python verification of the Killing form `K_{xy} = Tr(ad(x) ad(y))` modulo `p = 1,000,003` confirms **`rank_Q(K) = d` (full rank)** on **all 21 / 21** exact `Z`-Jacobi witnesses.

---

## 2. Full Part A Table: Explicit `W_7 = Z/128Z` Sweep on All 21 `W_6` Survivors

| `d` | Record ID | Class | `dim H^2` | `w7Lift` | `w7H3Rank` | `T^(7)` rk | `w7BranchCount` | Liftable Branches | `w7Regime` | `w7WitnessSha256` (prefix) | `ms` |
|---:|---|---|---:|---|---:|---:|---:|---:|---|---|---:|
| 8 | `Classical::psl_3_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W7_LIFTABLE` | `a19c1bc125ef..` | 0 |
| 10 | `Orthogonal::o_I_prime_5` | Orthogonal | 4 | `true` | 0 | 0 | 16 | 16 | `NON_RESTRICTED_W7_LIFTABLE` | `edae0d144099..` | 0 |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | Octonion | 12 | `true` | 0 | 3 | 4,096 | 512 | `NON_RESTRICTED_W7_LIFTABLE` | `7068aa2971c0..` | 2 |
| 14 | `Classical::psl_4_GF2` | Chevalley | 20 | `true` | 0 | 13 | 1,048,576 | 128 | `CHEVALLEY_W7_LIFTABLE` | `f6e2fbd8933b..` | 2 |
| 15 | `14` | Orthogonal | 10 | `true` | 0 | 0 | 1,024 | 1,024 | `NON_RESTRICTED_W7_LIFTABLE` | `9736a1140cd3..` | 3 |
| 15 | `Kap3_6_H2_Simple_Class_11` | Orthogonal | 14 | `true` | 0 | 9 | 16,384 | 32 | `NON_RESTRICTED_W7_LIFTABLE` | `f41f0ff7d304..` | 2 |
| 21 | `Orthogonal::o_I_prime_7` | Orthogonal | 6 | `true` | 0 | 0 | 64 | 64 | `NON_RESTRICTED_W7_LIFTABLE` | `e2136590f9e2..` | 9 |
| 24 | `Classical::psl_5_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W7_LIFTABLE` | `c1186cfad18f..` | 13 |
| 24 | `Galois::psu_5_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W7_LIFTABLE` | `2458c848e6b9..` | 18 |
| 28 | `CITF::Res_GF4_S_exp_14` | Octonion | 24 | `true` | 0 | 6 | 16,777,216 | 262,144 | `NON_RESTRICTED_W7_LIFTABLE` | `68295cadfbe7..` | 57 |
| 28 | `Orthogonal::o_I_prime_8` | Orthogonal | 7 | `true` | 0 | 0 | 128 | 128 | `NON_RESTRICTED_W7_LIFTABLE` | `83511b59ae4c..` | 45 |
| 36 | `Kap_4_1(6)_d36` | Orthogonal | 6 | `true` | 0 | 0 | 64 | 64 | `NON_RESTRICTED_W7_LIFTABLE` | `a660409607dc..` | 227 |
| 36 | `o_I_prime(9)_d36` | Orthogonal | 8 | `true` | 0 | 0 | 256 | 256 | `NON_RESTRICTED_W7_LIFTABLE` | `ada239474dcd..` | 209 |
| 42 | `BGLLS-GAL-046` | Octonion | 36 | `true` | 0 | 9 | 68,719,476,736 | 134,217,728 | `NON_RESTRICTED_W7_LIFTABLE` | `0a566023b96d..` | 618 |
| 45 | `o_I_prime(10)_d45` | Orthogonal | 9 | `true` | 0 | 0 | 512 | 512 | `NON_RESTRICTED_W7_LIFTABLE` | `d7a80fc97102..` | 934 |
| 48 | `psl_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W7_LIFTABLE` | `aefa6178dcd5..` | 1098 |
| 48 | `psu_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W7_LIFTABLE` | `46996cdb86de..` | 1500 |
| 55 | `Kap_3(11)_oI_prime_d55` | Orthogonal | 10 | `true` | 0 | 0 | 1,024 | 1,024 | `NON_RESTRICTED_W7_LIFTABLE` | `12431a34d204..` | 3086 |
| 56 | `BGLLS-GAL-047` | Octonion | 48 | `true` | 0 | 12 | 281,474,976,710,656 | 68,719,476,736 | `NON_RESTRICTED_W7_LIFTABLE` | `1a6a0c31a55f..` | 4140 |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | Orthogonal | 18 | `true` | 0 | 0 | 262,144 | 262,144 | `NON_RESTRICTED_W7_LIFTABLE` | `c487e831dae8..` | 10777 |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | Orthogonal | 42 | `true` | 0 | 0 | 4,398,046,511,104 | 4,398,046,511,104 | `NON_RESTRICTED_W7_LIFTABLE` | `7cff60c0a220..` | 11650 |

---

## 3. Full Part B Table: Exact Characteristic-0 `Z`-Jacobi & `W_24` Hensel Audit

| `d` | Record ID | `W_4` Readiness | Direct `Z` (64/128) | Hensel `W_m` | Scale `s` | Exact `Z` | `max |C|` | `gcd` | `rank(K)` | `exactZWitnessSha256` (prefix) | Upgrade Mechanism |
|---:|---|---|---|---|---:|---|---:|---:|---:|---|---|
| 8 | `Classical::psl_3_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 3 | 1 | 8/8 | `072c8bb9e435..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 10 | `Orthogonal::o_I_prime_5` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 10/10 | `ffa12c0ccbc5..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 12 | 1 | 14/14 | `c5ed0a2e62c6..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 14 | `Classical::psl_4_GF2` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 9 | 1 | 14/14 | `a22a201b0666..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 15 | `14` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 15/15 | `2b07653aa7aa..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 15 | `Kap3_6_H2_Simple_Class_11` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 15/15 | `5f5859bb4bb8..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 21 | `Orthogonal::o_I_prime_7` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 21/21 | `f7a554b5a080..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 24 | `Classical::psl_5_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 6 | 1 | 24/24 | `bb9d48d41dc5..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 24 | `Galois::psu_5_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 3 | 1 | 24/24 | `a82cfd07d38f..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 28 | `CITF::Res_GF4_S_exp_14` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 12 | 1 | 28/28 | `1d615f5a4bb6..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 28 | `Orthogonal::o_I_prime_8` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 28/28 | `9c71bd2f05e6..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 36 | `Kap_4_1(6)_d36` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 36/36 | `8e7e72536367..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 36 | `o_I_prime(9)_d36` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 36/36 | `dbabb008941f..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 42 | `BGLLS-GAL-046` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 6 | 1 | 42/42 | `09ea5161d785..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 45 | `o_I_prime(10)_d45` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 45/45 | `66b85a3c3032..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 48 | `psl_7_GF2_d48` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 6 | 1 | 48/48 | `598f9d135b9d..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 48 | `psu_7_GF2_d48` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | N/N | `W_24` | 3 | `true` | 6 | 1 | 48/48 | `9286fb21c628..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 55 | `Kap_3(11)_oI_prime_d55` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 55/55 | `bf444664f88f..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 56 | `BGLLS-GAL-047` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 6 | 1 | 56/56 | `ffd29cf65413..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 63/63 | `c6c04980381f..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_7` | 1 | `true` | 1 | 1 | 63/63 | `eaaf4900577c..` | `DIRECT_CENTERED_MOD64_AND_MOD128` |

---

## 4. Red-Team / Truthmode Safeguards & Resource Audit

- **Peak RSS Guardrail (`< 64 MiB` / worker):** Rust single-worker Peak RSS (`VmHWM`) = **`53.01 MiB`** (`54,284 KiB`); Python verifier Peak RSS (`VmHWM`) = **`29.39 MiB`** (`30,096 KiB`) -- both strictly below the `64.00 MiB` hard ceiling.
- **Read-Only Isolation:** Zero modifications to `/home/stevec/rust_projects/char2_lie_hunter` or any other `~/tasks/*` directory.
- **Independent Dual-Verification Matrix:**
  - `21 / 21` binary-vs-JSON `F_2` tensor cross-verification (`0` mismatches) and harvested `results_07_w6_lift_sweep.json` SHA-256 identity match.
  - `21 / 21` input mod-64 witnesses independently re-verified in Rust (mod-64 Jacobi + `w6WitnessSha256` match).
  - `21 / 21` exact F_2-affine `W_7` linearity cross-checks passed against direct non-shortcut mod-128 Jacobiators, and `21 / 21` tangent rank match `T^(7) == T^(6)`.
  - `21 / 21` explicit `W_7 = Z/128Z` witnesses independently verified in **both** Rust and Python (skew-symmetry mod 128, mod-2 reduction, mod-32 compatibility with `W_6`, full `C(d,3)*d` mod-128 Jacobi, bit-for-bit `w7WitnessSha256` agreement).
  - `21 / 21` explicit exact characteristic-0 `Z`-Jacobi witnesses independently verified in **both** Rust (`i128`) and Python (arbitrary-precision `int`) with bit-for-bit `exactZWitnessSha256` agreement, exact congruence `s * mu_7 == C (mod 128)` on all 21/21, primitive `gcd = 1`, full Killing rank `d/d`, and `6 / 6` Hensel `W_24` rational reconstruction verification modulo `2^23`.
  - `0` quarantined rejects (`quarantine/w7_rejects.jsonl` empty).

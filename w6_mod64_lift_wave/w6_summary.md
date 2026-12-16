# W_6(F_2) = Z/64Z Skew-Symmetric Jacobi Lift Sweep & Exact Characteristic-0 Z-Jacobi Audit

- **Wave:** `w6_mod64_lift_wave`
- **Host Guardrails:** 6 GB RAM ceiling; HARD guardrail Peak RSS < 64 MiB/worker (< 256 MiB total); `CARGO_BUILD_JOBS=2`; `RAYON_NUM_THREADS=2`
- **Measured Peak RSS (`VmHWM`):** Rust engine = `53.28 MiB` (`54560 KiB`), Python dual-verifier = `29.39 MiB` (`30092 KiB`) -- **PASS** (< 64.00 MiB)
- **Total Rust Sweep + Hensel Wall Time:** `30201 ms` (30.20 s)
- **Independent Dual Verification:** `21 / 21` binary-vs-JSON F_2 tensors cross-verified; `21 / 21` input mod-32 witnesses re-verified; `21 / 21` explicit mod-64 witnesses dual-verified in **both** Rust and Python; `21 / 21` explicit exact characteristic-0 `Z`-Jacobi witnesses (no denominators) dual-verified in **both** Rust and Python (`0` quarantined rejects)
- **Encoding & Atomicity:** Strict 7-bit ASCII; atomic writes (`.tmp` + `flush` + `os.fsync()` + `os.replace`)

---

## 1. Executive Summary

### Part A: Explicit `W_6 = Z/64Z` Skew-Symmetric Jacobi Witness Sweep (`21 / 21` Liftable)

Starting directly from each of the **21** verified `W_5 = Z/32Z` survivor witnesses (`6` `CHEVALLEY_W5_LIFTABLE` + `15` `NON_RESTRICTED_W5_LIFTABLE`: `11` orthogonal + `4` octonion-derivation), we solved the exact `F_2`-affine `W_6` obstruction system over all `2^(dim H^2)` inequivalent mod-32 lifts sitting above `mu_5 mod 16`:

```text
g_6(gamma) = [Omega_6(hat_mu_5 + 16*gamma)] = r_0^(6) + T^(6)(gamma)  in H^3(L, L)
```

Every single one of the **21 / 21** `W_5` survivors lifts cleanly to an explicit, dual-verified (Rust + Python) skew-symmetric Jacobi-valid witness over `W_6 = Z/64Z` (`0` obstructed, `21/21` affine cross-check passed, `21/21` tangent rank `T^(6) == T^(5)` exact match, `21/21` mod-16 compatibility with `mu_5`, `21/21` `w6WitnessSha256` bit-for-bit Rust-vs-Python agreement).

| `w6Regime` | Count | Share of 21 | Mod-64 Witness (Rust + Py) | Exact `Z`-Jacobi (Rust + Py) | Notes |
|---|---:|---:|---:|---:|---|
| `CHEVALLEY_W6_LIFTABLE` | **6** | 28.57% | 6 / 6 | **6 / 6** | 4 direct (`psl_3, psl_5, psu_5, psl_7`) + 2 upgraded via `3*mu_6` (`psl_4`, `psu_7`) |
| `NON_RESTRICTED_W6_LIFTABLE` | **15** | 71.43% | 15 / 15 | **15 / 15** | 11/11 orthogonal direct (`|C|<=1`) + 4/4 octonion `Der(O)` upgraded via `3*mu_6` |
| `CHEVALLEY_W6_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | 0 / 0 | Zero Chevalley casualties at `W_6` |
| `NON_RESTRICTED_W6_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | 0 / 0 | Zero non-restricted casualties at `W_6` |
| **Total** | **21** | **100.00%** | **21 / 21** | **21 / 21 (100.00%)** | **All 21 survivors carry explicit exact char-0 `Z`-Jacobi witnesses without denominators** |

### Part B: Exact Characteristic-0 `Z`-Jacobi Upgrade & `W_24` Hensel Stability Audit (`21 / 21`)

Testing centered mod-64 witnesses (`centered(mu_6 mod 64)`) and odd-unit rescaled witnesses (`centered(3 * mu_6 mod 64)`) together with verified Hensel refinement from `W_6 = Z/64Z` through **`W_24 = Z / 2^24 Z` (`Z / 16,777,216 Z`)** confirms complete characteristic-0 stability across the entire 21-algebra survivor cohort:

1. **Direct Centered Mod-64 Exact `Z`-Jacobi (`15 / 21`):** All **15** previously direct survivors (`4` rigid Chevalley + `11` orthogonal `o_I'` / `so_n` algebras) remain exact characteristic-0 `Z`-Jacobi directly from `centered(mu_6 mod 64)` (`scale = 1`, `gcd = 1`, `max |C| <= 6` for Chevalley and `max |C| = 1` for all 11 orthogonal algebras).
2. **Odd-Unit `e_i' = 3 e_i` Denominator-Clearing Exact `Z`-Jacobi (`6 / 21`):** The remaining **6** survivors (`Classical::psl_4_GF2`, `CITF::S_exp(3;1,1,1)_derived`, `CITF::Res_GF4_S_exp_14`, `BGLLS-GAL-046`, `BGLLS-GAL-047`, and `psu_7_GF2_d48`) all converge 2-adically through **`W_24 = Z / 2^24 Z`** to exact `Z[1/3]`-Jacobi brackets (verified at every single intermediate level `m = 7..24` mod `2^m` and confirmed via independent Python rational reconstruction modulo `2^23`). Applying the odd-unit `Z_2`-isomorphism `e_i' = 3 e_i` (`3 == 1 mod 2`, leaving the `F_2` basis unchanged) clears the sole denominator `3` with `max |C| <= 12`, `gcd = 1`, exact congruence `3 * mu_24 == C (mod 2^23)`, and **zero Jacobi failures over `Z`**:
   - **5 / 6** (`CITF::S_exp(3;1,1,1)_derived`, `CITF::Res_GF4_S_exp_14`, `BGLLS-GAL-046`, `BGLLS-GAL-047`, `psu_7_GF2_d48`) close immediately at raw mod 64 via `centered(3 * mu_6 mod 64)`.
   - **1 / 6** (`Classical::psl_4_GF2`, `d=14`, `dim H^2 = 20`, `rank(T) = 13`) exhibits textbook Artin/Hensel top-bit pinning: its raw `W_6` witness `mu_6` is a 100% valid mod-64 skew-symmetric Jacobi bracket matching `3 * mu_6 == C (mod 32)` identically, with 3 entries (`(4,8,2)`, `(4,12,10)`, `(8,12,9)`) carrying an unpinned top-bit `2^5 = 32` `Z^2(L,L)` cocycle (`10` vs `42 == -2/3 mod 64`). Stepping one level to `W_7 = Z/128Z` (and continuing through `W_24`) pins those 3 entries to `42`, so `centered(3 * mu_24 mod 2^23)` (already closed at `centered(3 * mu_7 mod 64)`) recovers the exact integer `G_2` bracket (`max |C| = 9`, `gcd = 1`) verbatim.
3. **Cross-Wave Exact `Z` Stability (`21 / 21`):** Independent entry-by-entry comparison confirms `21 / 21` exact `Z`-Jacobi structure-constant tensors recovered at `W_6` are identical to the exact `Z` brackets certified in `w5_mod32_lift_wave`.
4. **Full Semisimplicity Over `Q` (`21 / 21`):** Independent Python verification of the Killing form `K_{xy} = Tr(ad(x) ad(y))` modulo `p = 1,000,003` confirms **`rank_Q(K) = d` (full rank)** on **all 21 / 21** exact `Z`-Jacobi witnesses.

---

## 2. Full Part A Table: Explicit `W_6 = Z/64Z` Sweep on All 21 `W_5` Survivors

| `d` | Record ID | Class | `dim H^2` | `w6Lift` | `w6H3Rank` | `T^(6)` rk | `w6BranchCount` | Liftable Branches | `w6Regime` | `w6WitnessSha256` (prefix) | `ms` |
|---:|---|---|---:|---|---:|---:|---:|---:|---|---|---:|
| 8 | `Classical::psl_3_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W6_LIFTABLE` | `82caef575743..` | 0 |
| 10 | `Orthogonal::o_I_prime_5` | Orthogonal | 4 | `true` | 0 | 0 | 16 | 16 | `NON_RESTRICTED_W6_LIFTABLE` | `577fdc98136d..` | 0 |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | Octonion | 12 | `true` | 0 | 3 | 4,096 | 512 | `NON_RESTRICTED_W6_LIFTABLE` | `04f067c1a972..` | 2 |
| 14 | `Classical::psl_4_GF2` | Chevalley | 20 | `true` | 0 | 13 | 1,048,576 | 128 | `CHEVALLEY_W6_LIFTABLE` | `315c39bb51bf..` | 2 |
| 15 | `14` | Orthogonal | 10 | `true` | 0 | 0 | 1,024 | 1,024 | `NON_RESTRICTED_W6_LIFTABLE` | `e036746c78e8..` | 4 |
| 15 | `Kap3_6_H2_Simple_Class_11` | Orthogonal | 14 | `true` | 0 | 9 | 16,384 | 32 | `NON_RESTRICTED_W6_LIFTABLE` | `3b4378c657f4..` | 3 |
| 21 | `Orthogonal::o_I_prime_7` | Orthogonal | 6 | `true` | 0 | 0 | 64 | 64 | `NON_RESTRICTED_W6_LIFTABLE` | `3b1ecf3a1049..` | 10 |
| 24 | `Classical::psl_5_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W6_LIFTABLE` | `b0cf9ce018eb..` | 16 |
| 24 | `Galois::psu_5_GF2` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W6_LIFTABLE` | `ad420ba6cc8f..` | 19 |
| 28 | `CITF::Res_GF4_S_exp_14` | Octonion | 24 | `true` | 0 | 6 | 16,777,216 | 262,144 | `NON_RESTRICTED_W6_LIFTABLE` | `6a376eb8c8df..` | 57 |
| 28 | `Orthogonal::o_I_prime_8` | Orthogonal | 7 | `true` | 0 | 0 | 128 | 128 | `NON_RESTRICTED_W6_LIFTABLE` | `1158b869e846..` | 40 |
| 36 | `Kap_4_1(6)_d36` | Orthogonal | 6 | `true` | 0 | 0 | 64 | 64 | `NON_RESTRICTED_W6_LIFTABLE` | `4eeb77e9b889..` | 203 |
| 36 | `o_I_prime(9)_d36` | Orthogonal | 8 | `true` | 0 | 0 | 256 | 256 | `NON_RESTRICTED_W6_LIFTABLE` | `23b73fb4599d..` | 181 |
| 42 | `BGLLS-GAL-046` | Octonion | 36 | `true` | 0 | 9 | 68,719,476,736 | 134,217,728 | `NON_RESTRICTED_W6_LIFTABLE` | `2d98c4c6c292..` | 621 |
| 45 | `o_I_prime(10)_d45` | Orthogonal | 9 | `true` | 0 | 0 | 512 | 512 | `NON_RESTRICTED_W6_LIFTABLE` | `403174ee9e63..` | 764 |
| 48 | `psl_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W6_LIFTABLE` | `a2edbd8a486d..` | 968 |
| 48 | `psu_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 0 | 1 | 1 | `CHEVALLEY_W6_LIFTABLE` | `f699a6876a32..` | 1310 |
| 55 | `Kap_3(11)_oI_prime_d55` | Orthogonal | 10 | `true` | 0 | 0 | 1,024 | 1,024 | `NON_RESTRICTED_W6_LIFTABLE` | `dde849fcd52b..` | 2944 |
| 56 | `BGLLS-GAL-047` | Octonion | 48 | `true` | 0 | 12 | 281,474,976,710,656 | 68,719,476,736 | `NON_RESTRICTED_W6_LIFTABLE` | `3ab827e387cb..` | 3979 |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | Orthogonal | 18 | `true` | 0 | 0 | 262,144 | 262,144 | `NON_RESTRICTED_W6_LIFTABLE` | `7b477ab0d02a..` | 8637 |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | Orthogonal | 42 | `true` | 0 | 0 | 4,398,046,511,104 | 4,398,046,511,104 | `NON_RESTRICTED_W6_LIFTABLE` | `2cd0861d01b5..` | 9874 |

---

## 3. Full Part B Table: Exact Characteristic-0 `Z`-Jacobi & `W_24` Hensel Audit

| `d` | Record ID | `W_4` Readiness | Direct `Z` (32/64) | Hensel `W_m` | Scale `s` | Exact `Z` | `max |C|` | `gcd` | `rank(K)` | `exactZWitnessSha256` (prefix) | Upgrade Mechanism |
|---:|---|---|---|---|---:|---|---:|---:|---:|---|---|
| 8 | `Classical::psl_3_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 3 | 1 | 8/8 | `a59ba20d2e27..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 10 | `Orthogonal::o_I_prime_5` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 10/10 | `210bd050e8b6..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 12 | 1 | 14/14 | `0a043ffacdde..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 14 | `Classical::psl_4_GF2` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 9 | 1 | 14/14 | `252eebe8b7e1..` | `HENSEL_W24_PINNED_ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 15 | `14` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 15/15 | `1a0ceeb86ea4..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 15 | `Kap3_6_H2_Simple_Class_11` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 15/15 | `c5150a07871c..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 21 | `Orthogonal::o_I_prime_7` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 21/21 | `1fe889e4cd91..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 24 | `Classical::psl_5_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 6 | 1 | 24/24 | `de8abe928c88..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 24 | `Galois::psu_5_GF2` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 3 | 1 | 24/24 | `4df98f2c62fc..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 28 | `CITF::Res_GF4_S_exp_14` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 12 | 1 | 28/28 | `81f69d23dff1..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 28 | `Orthogonal::o_I_prime_8` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 28/28 | `e53c503d4c8d..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 36 | `Kap_4_1(6)_d36` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 36/36 | `8030d75b989a..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 36 | `o_I_prime(9)_d36` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 36/36 | `2cc98143b378..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 42 | `BGLLS-GAL-046` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 6 | 1 | 42/42 | `60f051e533ba..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 45 | `o_I_prime(10)_d45` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 45/45 | `9ccbbb3738fb..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 48 | `psl_7_GF2_d48` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 6 | 1 | 48/48 | `c78278d04db7..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 48 | `psu_7_GF2_d48` | `RIGID_UNOBSTRUCTED_HENSEL_READY` | N/N | `W_24` | 3 | `true` | 6 | 1 | 48/48 | `d5e084e1aacb..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 55 | `Kap_3(11)_oI_prime_d55` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 55/55 | `d18877100ed7..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 56 | `BGLLS-GAL-047` | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` | N/N | `W_24` | 3 | `true` | 6 | 1 | 56/56 | `ea12bcfcdf05..` | `ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR` |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 63/63 | `e14a96f8b222..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` | Y/Y | `W_6` | 1 | `true` | 1 | 1 | 63/63 | `e072eb607299..` | `DIRECT_CENTERED_MOD32_AND_MOD64` |

---

## 4. Red-Team / Truthmode Safeguards & Resource Audit

- **Peak RSS Guardrail (`< 64 MiB` / worker):** Rust single-worker Peak RSS (`VmHWM`) = **`53.28 MiB`** (`54,560 KiB`); Python verifier Peak RSS (`VmHWM`) = **`29.39 MiB`** (`30,092 KiB`) -- both strictly below the `64.00 MiB` hard ceiling.
- **Read-Only Isolation:** Zero modifications to `/home/stevec/rust_projects/char2_lie_hunter` or any other `~/tasks/*` directory.
- **Independent Dual-Verification Matrix:**
  - `21 / 21` binary-vs-JSON `F_2` tensor cross-verification (`0` mismatches) and harvested `results_06_w5_lift_sweep.json` SHA-256 identity match.
  - `21 / 21` input mod-32 witnesses independently re-verified in Rust (mod-32 Jacobi + `w5WitnessSha256` match).
  - `21 / 21` exact F_2-affine `W_6` linearity cross-checks passed against direct non-shortcut mod-64 Jacobiators, and `21 / 21` tangent rank match `T^(6) == T^(5)`.
  - `21 / 21` explicit `W_6 = Z/64Z` witnesses independently verified in **both** Rust and Python (skew-symmetry mod 64, mod-2 reduction, mod-16 compatibility with `W_5`, full `C(d,3)*d` mod-64 Jacobi, bit-for-bit `w6WitnessSha256` agreement).
  - `21 / 21` explicit exact characteristic-0 `Z`-Jacobi witnesses independently verified in **both** Rust (`i128`) and Python (arbitrary-precision `int`) with bit-for-bit `exactZWitnessSha256` agreement, primitive `gcd = 1`, full Killing rank `d/d`, and `6 / 6` Hensel `W_24` rational reconstruction verification modulo `2^23`.
  - `0` quarantined rejects (`quarantine/w6_rejects.jsonl` empty).

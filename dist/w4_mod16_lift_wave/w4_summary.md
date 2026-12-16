# W_4(F_2) = Z/16Z Skew-Symmetric Jacobi Lift Sweep & Char-0 Stabilization Diagnostic

- **Wave:** `w4_mod16_lift_wave`
- **Host Guardrails:** 6 GB RAM ceiling; HARD guardrail Peak RSS < 64 MiB/worker (< 256 MiB total); `CARGO_BUILD_JOBS=2`; `RAYON_NUM_THREADS=2`
- **Measured Single-Worker Peak RSS (`VmHWM`):** `51.57 MiB` (`52812 KiB`) -- **PASS** (< 64.00 MiB)
- **Total Wall Time (All 23 W_3 Survivors + W_5/W_6 Probes):** `58168 ms` (58.17 s)
- **Independent Dual Verification:** `23 / 23` binary-vs-JSON tensor cross-verified; `21 / 21` explicit mod-16 witnesses independently verified in **both** Rust and Python (`0` quarantined rejects)
- **Encoding & Atomicity:** Strict 7-bit ASCII; atomic writes (`.tmp` + `flush` + `os.fsync()` + `os.replace`)

---

## 1. Executive Summary (Part A: Mod-16 Lift Sweep on All 23 W_3 Survivors)

All **23** verified `W_3 = Z/8Z` survivors from `results_04_w3_lift_sweep.json` (8 `CHEVALLEY_W3_LIFTABLE` + 15 `NON_RESTRICTED_W3_LIFTABLE`: 11 orthogonal non-alternating + 4 alternating octonion-derivation) were lifted from verified skew-symmetric mod-8 witnesses to `W_4 = Z/16Z`. For every tested surviving mod-4 branch `mu_2(lambda)`, the obstruction map across all `2^(dim H^2)` inequivalent mod-8 lifts `mu_3(lambda) + 4*gamma` (modulo `B^2` coboundaries) is **strictly F_2-affine** (`4*gamma * 4*gamma = 16*gamma^2 = 0 mod 16`):

```text
g_lambda(gamma) = [Omega_4(hat_mu_3(lambda) + 4*gamma)] = r_0^(4)(lambda) + T_{mu_2(lambda)}(gamma)  in H^3(L, L)
```

This enables **exact algebraic F_2 Gaussian elimination** over all `2^(dim H^2)` mod-8 lifts per tested surviving mod-4 branch, independently cross-checked on random multi-bit combinations `gamma` against direct non-shortcut mod-16 Jacobiator reductions.

| `w4Regime` | Count | Share of 23 | Mod-16 Witness Verified (Rust + Py) | `W_5` / `W_6` Cleared | Notes |
|---|---:|---:|---:|---:|---|
| `CHEVALLEY_W4_LIFTABLE` | **6** | 26.09% | 6 / 6 | 6 / 6 | 5 rigid (`dim H^2=0`: `psl_3, psl_5, psu_5, psl_7, psu_7`) + `psl_4` (`120/120` via `G_2(Z)`) |
| `CHEVALLEY_W4_OBSTRUCTED` | **2** | 8.70% | 0 / 2 (obstructed) | 0 / 2 | **`psl_8_GF2_d62` and `psu_8_GF2_d62`**: `0/1` exhaustive (`v_2(8) = 3` torsion center) |
| `NON_RESTRICTED_W4_LIFTABLE` | **15** | 65.22% | 15 / 15 | 15 / 15 | 11/11 orthogonal + 4/4 octonion-derivation (`Der(O_Z)`) all clear `W_4, W_5, W_6` |
| `NON_RESTRICTED_W4_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | 0 / 0 | Zero non-restricted casualties at `W_4`, `W_5`, or `W_6` |
| **Total** | **23** | **100.00%** | **21 / 21 liftable** | **21 / 21 liftable** | **100% affine cross-check & dual Rust+Python mod-16 witness certification** |

### Headline Mathematical Findings

1. **Exact `W_4` Proof of the Chevalley Cartan-SNF `v_2`-Level Law (`psl_8_GF2_d62` and `psu_8_GF2_d62` Break Exhaustively at `W_4`):** Both `psl_8_GF2_d62` and `psu_8_GF2_d62` (`d = 62`, `dim H^2 = 0`, Cartan SNF invariant factor `8 = 2^3` with `v_2(8) = 3`) survived `W_2 = Z/4Z` and `W_3 = Z/8Z` (`1/1`) and now **break unconditionally at `W_4 = Z/16Z`** (`w4Lift = false`, `w4H3Rank = 1`, `0/1` exhaustive). Because `dim H^2 = 0`, the mod-8 lift is unique up to isomorphism, so `Omega_4 notin B^3` is an unconditional non-liftability proof. Together with `W_2` (`v_2 = 1`: `psl_6, psu_6, D_4'`) and `W_3` (`v_2 = 2`: `Chev_D5_prime_d44`), the `W_{k+1}` failure threshold at `v_2(d_i) = k` is now verified across all three levels `k = 1, 2, 3`.
2. **Remaining 6 Chevalley Survivors Clear `W_4 -> W_5 -> W_6` and Stabilize Completely:** All 5 odd-determinant rigid Chevalley algebras (`psl_3, psl_5, psu_5, psl_7, psu_7`; `dim H^2 = 0`, `w4TangentImageDim = 0`) clear `W_4, W_5, W_6` with zero obstruction (`RIGID_UNOBSTRUCTED_HENSEL_READY`), and 4/5 (`psl_3, psl_5, psu_5, psl_7`) already yield exact char-0 Z-Jacobi brackets directly from their centered mod-16 witnesses (while the twisted unitary form `psu_7` requires genuine 2-adic Z_2 tail terms in the gauge-fixed basis). Meanwhile `Classical::psl_4_GF2` (`d = 14`, `dim H^2 = 20`, escaping `v_2(4)=2` via `psl_4(F_2) ~= G_2(F_2)`) lifts across **all `120 / 120` surviving mod-4 branches** with constant stabilized tangent rank `w4TangentImageDim = w5TangentImageDim = w6TangentImageDim = 13` (smooth 7-dimensional affine kernel `2^7 = 128` liftable mod-8 branches per mod-4 branch).
3. **All 11 Orthogonal Non-Restricted Survivors Clear `W_4, W_5, W_6` AND Yield Exact Char-0 Z-Jacobi Brackets Already at Mod 16 (`11 / 11`):**
   - **10/11 Smooth Unobstructed Orthogonal Lattices** (`o_I'(5,7,8,9,10,11)`, `Kap_4_1(6)_d36`, `14`, `CITF_d63_Res_GF8_oI_prime_7`, `ScalarExt_W1_prime(2)_tensor_F2pow21_d63`): `w4TangentImageDim = w5TangentImageDim = w6TangentImageDim = 0` identically; 100% of tested mod-4 branches and 100% of mod-8 branches lift (`SMOOTH_UNOBSTRUCTED_HENSEL_READY`); and all 10/10 centered mod-16 witnesses ALREADY satisfy exact characteristic-0 Z-Jacobi (`exactChar0AtMod16 = true`).
   - **1/11 Constrained Orthogonal Slice (`Kap3_6_H2_Simple_Class_11 = o_I'(6)`, `d = 15`, `dim H^2 = 14`):** All `32 / 32` surviving mod-4 branches lift exhaustively to `W_4` with stabilized tangent rank `w4TangentImageDim = w5TangentImageDim = w6TangentImageDim = 9` (exact `14 - 9 = 5`-dimensional orthogonal slice, `32/16,384` mod-8 lifts per mod-4 branch, `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY`), and its centered mod-16 witness ALSO already satisfies exact characteristic-0 Z-Jacobi (`exactChar0AtMod16 = true`).
4. **All 4 Alternating Octonion-Derivation Survivors (`Der(O_Z)` Family) Exhibit Mod-4 Branch Pruning at `W_4` and an Exact `3r` Tangent Stabilization Law:**
   - Unlike the 11 orthogonal lattices and `psl_4`, the 4 `Der(O_Z) tensor F_{2^r}` algebras (`r = dim Cent in {1, 2, 3, 4}`, `d = 14r`, `dim H^2 = 12r`) undergo **secondary mod-4 branch pruning at `W_4`**: exhaustively on `CITF::S_exp(3;1,1,1)_derived` (`r = 1`), exactly **`8 / 64`** (`1/8 = 2^{-3}`) of the `W_3`-surviving mod-4 branches lift to `W_4`, while the other `56 / 64` mod-4 branches die completely across all `2^12 = 4,096` mod-8 lifts above them! Sampling on `r = 2, 3, 4` confirms the same pruning (`5/32`, `5/16`, `4/16`).
   - Across all four `r in {1, 2, 3, 4}`, the quadratic `W_3` obstruction image (`dim = 14r = d`) drops at `W_4` to a constant linearized tangent rank **`w4TangentImageDim = 3r`** (`3, 6, 9, 12`, matching `Delta_restr = 3r`!), with smooth affine kernel dimension `9r` (`9, 18, 27, 36`). Every one clears `W_4, W_5, W_6` with bit-for-bit identical canonical tangent operators `T^(6) == T^(5) == T^(4)` (`CONSTRAINED_SLICE_STABILIZED_ARTIN_READY`).

---

## 2. Full Part A Table: All 23 W_3 Survivors Under W_4 = Z/16Z

| `d` | Record ID | Class | `dim H^2` | `w4Lift` | `w4H3Rank` | Mod-4 Lift/Test | Mod-8/Mod-4 Lift/Tot | `w4Regime` | `w4WitnessSha256` (prefix) | `ms` |
|---:|---|---|---:|---|---:|---:|---:|---|---|---:|
| 8 | `Classical::psl_3_GF2` | Chevalley | 0 | `true` | 0 | 1/1 | 1/1 | `CHEVALLEY_W4_LIFTABLE` | `bbcfbbbd9342..` | 0 |
| 10 | `Orthogonal::o_I_prime_5` | Orthogonal | 4 | `true` | 0 | 16/16 | 16/16 | `NON_RESTRICTED_W4_LIFTABLE` | `de399344ea08..` | 2 |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | Octonion | 12 | `true` | 0 | 8/64 | 512/4,096 | `NON_RESTRICTED_W4_LIFTABLE` | `8dd909e77181..` | 55 |
| 14 | `Classical::psl_4_GF2` | Chevalley | 20 | `true` | 0 | 120/120 | 128/1,048,576 | `CHEVALLEY_W4_LIFTABLE` | `cdf9a3c6df63..` | 163 |
| 15 | `14` | Orthogonal | 10 | `true` | 0 | 16/16 | 1,024/1,024 | `NON_RESTRICTED_W4_LIFTABLE` | `c5e267a1c707..` | 15 |
| 15 | `Kap3_6_H2_Simple_Class_11` | Orthogonal | 14 | `true` | 0 | 32/32 | 32/16,384 | `NON_RESTRICTED_W4_LIFTABLE` | `ecfd8bfb3cce..` | 25 |
| 21 | `Orthogonal::o_I_prime_7` | Orthogonal | 6 | `true` | 0 | 64/64 | 64/64 | `NON_RESTRICTED_W4_LIFTABLE` | `1e3febb80a58..` | 65 |
| 24 | `Classical::psl_5_GF2` | Chevalley | 0 | `true` | 0 | 1/1 | 1/1 | `CHEVALLEY_W4_LIFTABLE` | `c3207fb213d1..` | 15 |
| 24 | `Galois::psu_5_GF2` | Chevalley | 0 | `true` | 0 | 1/1 | 1/1 | `CHEVALLEY_W4_LIFTABLE` | `ee40efd8bd18..` | 22 |
| 28 | `CITF::Res_GF4_S_exp_14` | Octonion | 24 | `true` | 0 | 5/32 | 262,144/16,777,216 | `NON_RESTRICTED_W4_LIFTABLE` | `75cb9b78136b..` | 505 |
| 28 | `Orthogonal::o_I_prime_8` | Orthogonal | 7 | `true` | 0 | 16/16 | 128/128 | `NON_RESTRICTED_W4_LIFTABLE` | `1cf14778d9a1..` | 83 |
| 36 | `Kap_4_1(6)_d36` | Orthogonal | 6 | `true` | 0 | 64/64 | 64/64 | `NON_RESTRICTED_W4_LIFTABLE` | `83ab73e14e0e..` | 642 |
| 36 | `o_I_prime(9)_d36` | Orthogonal | 8 | `true` | 0 | 16/16 | 256/256 | `NON_RESTRICTED_W4_LIFTABLE` | `3d8408842f96..` | 303 |
| 42 | `BGLLS-GAL-046` | Octonion | 36 | `true` | 0 | 5/16 | 134,217,728/68,719,476,736 | `NON_RESTRICTED_W4_LIFTABLE` | `1c1bd5f26fa5..` | 2178 |
| 45 | `o_I_prime(10)_d45` | Orthogonal | 9 | `true` | 0 | 16/16 | 512/512 | `NON_RESTRICTED_W4_LIFTABLE` | `13931ec1ed0e..` | 1068 |
| 48 | `psl_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 1/1 | 1/1 | `CHEVALLEY_W4_LIFTABLE` | `9d99f6c0e2e4..` | 976 |
| 48 | `psu_7_GF2_d48` | Chevalley | 0 | `true` | 0 | 1/1 | 1/1 | `CHEVALLEY_W4_LIFTABLE` | `1577bff60096..` | 1358 |
| 55 | `Kap_3(11)_oI_prime_d55` | Orthogonal | 10 | `true` | 0 | 8/8 | 1,024/1,024 | `NON_RESTRICTED_W4_LIFTABLE` | `ecc97f573841..` | 3374 |
| 56 | `BGLLS-GAL-047` | Octonion | 48 | `true` | 0 | 4/16 | 68,719,476,736/281,474,976,710,656 | `NON_RESTRICTED_W4_LIFTABLE` | `9d7859337595..` | 10029 |
| 62 | `psl_8_GF2_d62` | Chevalley | 0 | `false` | 1 | 0/1 | 0/1 | `CHEVALLEY_W4_OBSTRUCTED` | `null` | 5125 |
| 62 | `psu_8_GF2_d62` | Chevalley | 0 | `false` | 1 | 0/1 | 0/1 | `CHEVALLEY_W4_OBSTRUCTED` | `null` | 7509 |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | Orthogonal | 18 | `true` | 0 | 8/8 | 262,144/262,144 | `NON_RESTRICTED_W4_LIFTABLE` | `018e721cd842..` | 10305 |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | Orthogonal | 42 | `true` | 0 | 8/8 | 4,398,046,511,104/4,398,046,511,104 | `NON_RESTRICTED_W4_LIFTABLE` | `91f87194b72a..` | 14336 |

---

## 3. Part B Diagnostic: Tangent Stabilization & Characteristic-0 Readiness (`W_4 -> W_5 -> W_6`)

Algebraically, for any `k >= 3`, perturbing a verified `W_k`-bracket `mu_k` by `+2^(k-1) * gamma` (modulo `B^2`) changes the `W_{k+1}` obstruction class in `H^3(L, L)` by `T_{mu_2}(gamma) = [D_{hat_s}(gamma)/2 + [x_0 + lambda, gamma]_NR]` (since `2^(2k-2) = 0 mod 2^(k+1)` and `2^(k-1)*4 = 0 mod 2^(k+1)`). Thus the linearized tangent map `T` **must stabilize identically for all `k >= 3`**, and lifting to `Z_2` reduces to verifying that higher obstructions remain in `Im(T)` (or vanish identically when `T = 0`). We directly verified canonical vector-for-vector equality `T^(6) == T^(5) == T^(4)` in `C^3/B^3`, explicitly reconstructed and verified `W_5` (`Z/32Z`) and `W_6` (`Z/64Z`) witnesses, and tested whether centered signed integer brackets already satisfy exact char-0 `Z`-Jacobi.

| `d` | Record ID | `W_3` Im | `T^(4)` rk | `T^(5)` rk | `T^(6)` rk | `ker T` | `T` Stab | `W_5` | `W_6` | Exact `Z` (16/32/64) | `char0Readiness` |
|---:|---|---:|---:|---:|---:|---:|---|---|---|---|---|
| 8 | `Classical::psl_3_GF2` | 0 | 0 | 0 | 0 | 0 | `true` | `true` | `true` | Y/Y/Y | `RIGID_UNOBSTRUCTED_HENSEL_READY` |
| 10 | `Orthogonal::o_I_prime_5` | 0 | 0 | 0 | 0 | 4 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | 14 | 3 | 3 | 3 | 9 | `true` | `true` | `true` | N/N/N | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` |
| 14 | `Classical::psl_4_GF2` | 27 | 13 | 13 | 13 | 7 | `true` | `true` | `true` | N/N/N | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` |
| 15 | `14` | 0 | 0 | 0 | 0 | 10 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 15 | `Kap3_6_H2_Simple_Class_11` | 9 | 9 | 9 | 9 | 5 | `true` | `true` | `true` | Y/Y/Y | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` |
| 21 | `Orthogonal::o_I_prime_7` | 0 | 0 | 0 | 0 | 6 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 24 | `Classical::psl_5_GF2` | 0 | 0 | 0 | 0 | 0 | `true` | `true` | `true` | Y/Y/Y | `RIGID_UNOBSTRUCTED_HENSEL_READY` |
| 24 | `Galois::psu_5_GF2` | 0 | 0 | 0 | 0 | 0 | `true` | `true` | `true` | Y/Y/Y | `RIGID_UNOBSTRUCTED_HENSEL_READY` |
| 28 | `CITF::Res_GF4_S_exp_14` | 28 | 6 | 6 | 6 | 18 | `true` | `true` | `true` | N/N/N | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` |
| 28 | `Orthogonal::o_I_prime_8` | 0 | 0 | 0 | 0 | 7 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 36 | `Kap_4_1(6)_d36` | 0 | 0 | 0 | 0 | 6 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 36 | `o_I_prime(9)_d36` | 0 | 0 | 0 | 0 | 8 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 42 | `BGLLS-GAL-046` | 42 | 9 | 9 | 9 | 27 | `true` | `true` | `true` | N/N/N | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` |
| 45 | `o_I_prime(10)_d45` | 0 | 0 | 0 | 0 | 9 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 48 | `psl_7_GF2_d48` | 0 | 0 | 0 | 0 | 0 | `true` | `true` | `true` | Y/Y/Y | `RIGID_UNOBSTRUCTED_HENSEL_READY` |
| 48 | `psu_7_GF2_d48` | 0 | 0 | 0 | 0 | 0 | `true` | `true` | `true` | N/N/N | `RIGID_UNOBSTRUCTED_HENSEL_READY` |
| 55 | `Kap_3(11)_oI_prime_d55` | 0 | 0 | 0 | 0 | 10 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 56 | `BGLLS-GAL-047` | 56 | 12 | 12 | 12 | 36 | `true` | `true` | `true` | N/N/N | `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY` |
| 62 | `psl_8_GF2_d62` | 0 | 0 | - | - | 0 | `false` | `false` | `false` | N/N/N | `OBSTRUCTED_AT_W4` |
| 62 | `psu_8_GF2_d62` | 0 | 0 | - | - | 0 | `false` | `false` | `false` | N/N/N | `OBSTRUCTED_AT_W4` |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | 0 | 0 | 0 | 0 | 18 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | 0 | 0 | 0 | 0 | 42 | `true` | `true` | `true` | Y/Y/Y | `SMOOTH_UNOBSTRUCTED_HENSEL_READY` |

### Class-by-Class Characteristic-0 Readiness Breakdown (All 23 W_3 Survivors)

- **Chevalley Restricted (`8` inputs -> `6` survive, `2` break at `W_4`):**
  - `5 / 8` `RIGID_UNOBSTRUCTED_HENSEL_READY`: `psl_3`, `psl_5`, `psu_5`, `psl_7`, `psu_7` (`dim H^2 = 0`, `T = 0`, unique lift through `W_6`; 4/5 exact `Z`-Jacobi already at mod 16, `psu_7` genuine 2-adic `Z_2` lift).
  - `1 / 8` `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY`: `Classical::psl_4_GF2` (`dim H^2 = 20`, `120/120` mod-4 branches survive, `T` stabilized at rank 13 with 7-dim kernel across `W_4 -> W_5 -> W_6`, realizing `G_2(Z_2)`).
  - `2 / 8` `OBSTRUCTED_AT_W4`: `psl_8_GF2_d62` and `psu_8_GF2_d62` (`dim H^2 = 0`, `0/1` exhaustive, exact `v_2(8) = 3` Cartan-SNF obstruction).
- **Non-Restricted Orthogonal Non-Alternating (`11` inputs -> `11` survive `W_4, W_5, W_6`):**
  - `10 / 11` `SMOOTH_UNOBSTRUCTED_HENSEL_READY`: `T^(4) = T^(5) = T^(6) = 0`, 100% of branches lift, and **10/10** centered mod-16 witnesses already satisfy exact char-0 `Z`-Jacobi.
  - `1 / 11` `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY`: `Kap3_6_H2_Simple_Class_11 = o_I'(6)` (`32/32` mod-4 branches lift, `T^(4) = T^(5) = T^(6)` stabilized at rank 9 with 5-dim orthogonal kernel, AND centered mod-16 witness already satisfies exact char-0 `Z`-Jacobi).
- **Non-Restricted Alternating Octonion-Derivation (`4` inputs -> `4` survive `W_4, W_5, W_6`):**
  - `4 / 4` `CONSTRAINED_SLICE_STABILIZED_ARTIN_READY`: `S_exp(3;1,1,1)'`, `Res_GF4_S_exp_14`, `BGLLS-GAL-046`, `BGLLS-GAL-047` (`r = 1,2,3,4`). All four exhibit secondary mod-4 branch pruning at `W_4` (`8/64` exhaustive at `r=1`) and stabilize identically at `rank(T) = 3r` (`3, 6, 9, 12`) with smooth kernel dimension `9r` (`9, 18, 27, 36`) across `W_4 -> W_5 -> W_6`.

---

## 4. Red-Team / Truthmode Safeguards & Resource Audit

- **Peak RSS Guardrail (`< 64 MiB` / worker):** Single-worker sequential Peak RSS (`VmHWM`) = **`51.57 MiB`** (`52,812 KiB`), strictly below the `64.00 MiB` hard ceiling (using 10 MiB delta-varint CSR pivot RAM cap + `/tmp` `pread` spill + disk-spilled `L_t` backward pass).
- **Read-Only Isolation:** Zero modifications to `/home/stevec/rust_projects/char2_lie_hunter` or `/home/stevec/tasks/w3_mod8_lift_wave`.
- **Independent Verification Matrix:**
  - `23 / 23` binary-vs-JSON tensor cross-verification (`0` mismatches).
  - `23 / 23` exact invariant agreement with `results_04_w3_lift_sweep.json` on `dimB3`, `dimH2`, and `omega2RawNnz`.
  - `23 / 23` exact agreement between affine obstruction map `g(gamma) = r_0 + T(gamma)` and direct non-shortcut mod-16 Jacobiator reductions.
  - `21 / 21` explicit mod-16 witnesses independently verified for strict skew-symmetry mod 16, exact mod-2 reduction, and full `C(d,3)*d` mod-16 Jacobi in **both** Rust and Python, with `21 / 21` bit-for-bit `w4WitnessSha256` agreement.
  - `21 / 21` `W_4` survivors independently verified at `W_5 = Z/32Z` and `W_6 = Z/64Z` with `21 / 21` canonical `T^(6) == T^(5) == T^(4)` tangent stabilization.
  - `0` quarantined rejects (`quarantine/w4_rejects.jsonl` empty).

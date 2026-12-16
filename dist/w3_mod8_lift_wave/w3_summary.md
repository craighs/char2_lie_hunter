# W_3(F_2) = Z/8Z Skew-Symmetric Jacobi Lift Sweep & Non-Restricted Diagnostic

- **Wave:** `w3_mod8_lift_wave`
- **Host Guardrails:** 6 GB RAM ceiling; HARD guardrail Peak RSS < 64 MiB/worker (< 256 MiB total)
- **Measured Single-Worker Peak RSS (`VmHWM`):** `51.98 MiB` (`53232 KiB`) -- **PASS** (< 64.00 MiB)
- **Total Wall Time (All 24 Survivors):** `48717 ms` (48.72 s)
- **Read-Only Source Integrity:** `24 / 24` binary-vs-JSON cross-verified bit-for-bit; `0` quarantined rejects
- **Encoding:** Strict 7-bit ASCII, atomic writes (`.tmp` + `flush` + `fsync` + `replace`)

---

## 1. Executive Summary (Part A: Mod-8 Lift Sweep on All 24 W_2 Survivors)

All **24** `w2Lift == true` survivors from `results_03_lift_sweep.json` (9 `CHEVALLEY_LIFTABLE` + 15 `NON_RESTRICTED_LIFTABLE`) were lifted to `W_2 = Z/4Z`, gauge-fixed modulo `B^2(L, L) = im(d_1)`, and evaluated for skew-symmetric Jacobi liftability over `W_3 = Z/8Z` across inequivalent mod-4 branches parametrized by `H^2(L, L)` via the exact quadratic Bockstein-Nijenhuis-Richardson obstruction map `f: H^2(L, L) -> H^3(L, L)`.

| `w3Regime` | Count | Share of 24 | Witness Mod-8 Verified | Notes |
|---|---:|---:|---:|---|
| `CHEVALLEY_W3_LIFTABLE` | **8** | 33.33% | 8 / 8 | 7 with `dim H^2 = 0` (`1/1`) + `psl_4` (`120/1,048,576` via `G_2(Z)`) |
| `CHEVALLEY_W3_OBSTRUCTED` | **1** | 4.17% | 0 / 1 (obstructed) | `Chev_D5_prime_d44`: `0/1,024` branches lift (`v_2(d_5) = 2` torsion center) |
| `NON_RESTRICTED_W3_LIFTABLE` | **15** | 62.50% | 15 / 15 | 10 all-branches-lift + 5 branch-dependent (`o_I'(6)` + 4 `Der(O_Z)` family) |
| `NON_RESTRICTED_W3_OBSTRUCTED` | **0** | 0.00% | 0 / 0 | Every non-restricted `W_2` survivor also survives `W_3 = Z/8Z` |
| **Total** | **24** | **100.00%** | **23 / 23 liftable** | **100% quadratic cross-check & explicit mod-8 verification** |

### Headline Mathematical Findings

1. **Exact `W_3` Proof of the Chevalley Cartan-SNF `v_2`-Level Law (`Chev_D5_prime_d44` Breaks at `W_3`):** In `W_2 = Z/4Z`, Chevalley simple subquotients failed precisely when their Cartan matrix Smith Normal Form contained an invariant factor with `v_2(d_i) = 1` (`psl_6, psu_6, D_4' = F_4'`). At `W_3 = Z/8Z`, the next tier `v_2(d_i) = 2` is struck: `Chev_D5_prime_d44` (`d = 44`, Cartan SNF `(1,1,1,1,4)`, `dim H^2 = 10`) fails **exhaustively across all 1,024 / 1,024 inequivalent mod-4 lifts** (`0/1,024`, `w3H3Rank = 1`), independently confirmed by 32 direct non-shortcut mod-8 Jacobiator reductions. Meanwhile `psl_8` and `psu_8` (`v_2(8) = 3`, `dim H^2 = 0`) survive `W_3` (`1/1`, verified mod 8) and are predicted to break at `W_4 = Z/16Z`.
2. **Branch-Splitting Escape of `Classical::psl_4_GF2` via the `G_2(Z)` Coincidence:** `psl_4(F_2)` (`d = 14`, Cartan SNF `(1,1,4)`, also `v_2 = 2`) fails mod 8 on its canonical particular mod-4 lift (`w3BaseH3Rank = 1`, reflecting the `sl_4(Z/4Z)/Z` torsion-center obstruction). However, exhaustive Gray-code evaluation of all `2^20 = 1,048,576` inequivalent mod-4 branches discovers an exact **120-branch liftable locus** (`0.0114%`), corresponding to the accidental isomorphism `psl_4(F_2) ~= G_2(F_2)` whose unimodular integral lattice `G_2(Z)` lifts to all `W_k`. An explicit mod-8 witness was reconstructed and verified across all `C(14,3)*14 = 5,096` Jacobi equations.
3. **All 15 Non-Restricted `W_2` Survivors Also Survive `W_3 = Z/8Z` (`15 / 15`):** None of the 15 `NON_RESTRICTED_LIFTABLE` algebras breaks at `W_3`. Every single one is driven by an integral orthogonal or alternating-form matrix lattice (`so_n(Z)`, `Kap_{4,1}(6)`, or `Der(O_Z) <= so_7(Z)`) and its Witt-ring Weil restrictions -- zero are driven by genuine Cartan/divided-power structure.
4. **Sharp `o_I'(6)` Deformation Slice (`32 / 16,384 = 2^5 / 2^14`):** While `o_I'(n)` for `n in {5, 7, 8, 9, 10, 11}` has `dim H^2 = n - 1` and lifts on 100% of mod-4 branches (`w3H3ImageDim = 0`), `Kap3_6_H2_Simple_Class_11 = o_I'(6)` (`d = 15`) has `dim H^2 = 14` (`9` extra non-orthogonal directions from `so_6 ~ sl_4`). Exact affine elimination proves `w3H3ImageDim = 9` and precisely `32 / 16,384 = 2^5 / 2^14` branches (the `n - 1 = 5` orthogonal slice) lift to `Z/8Z`.

---

## 2. Full Part A Table: All 24 W_2 Survivors Under W_3 = Z/8Z

| `d` | Record ID | `w2Regime` | `dim H^2` | `w3Lift` | `w3H3Rank` | Mode | Liftable / Tested | `w3Regime` | Ver8 | `ms` |
|---:|---|---|---:|---|---:|---|---:|---|---|---:|
| 8 | `Classical::psl_3_GF2` | `CHEVALLEY` | 0 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1 / 1 | `CHEVALLEY_W3_LIFTABLE` | `true` | 0 |
| 10 | `Orthogonal::o_I_prime_5` | `NON_RESTR` | 4 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 16 / 16 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 0 |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | `NON_RESTR` | 12 | `true` | 0 | `EXHAUSTIVE_QUADRATIC` | 64 / 4096 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 4 |
| 14 | `Classical::psl_4_GF2` | `CHEVALLEY` | 20 | `true` | 0 | `EXHAUSTIVE_QUADRATIC` | 120 / 1048576 | `CHEVALLEY_W3_LIFTABLE` | `true` | 17 |
| 15 | `14` | `NON_RESTR` | 10 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1024 / 1024 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 6 |
| 15 | `Kap3_6_H2_Simple_Class_11` | `NON_RESTR` | 14 | `true` | 0 | `EXACT_AFFINE_SOLVER` | 32 / 16384 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 5 |
| 21 | `Orthogonal::o_I_prime_7` | `NON_RESTR` | 6 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 64 / 64 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 12 |
| 24 | `Classical::psl_5_GF2` | `CHEVALLEY` | 0 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1 / 1 | `CHEVALLEY_W3_LIFTABLE` | `true` | 17 |
| 24 | `Galois::psu_5_GF2` | `CHEVALLEY` | 0 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1 / 1 | `CHEVALLEY_W3_LIFTABLE` | `true` | 24 |
| 28 | `CITF::Res_GF4_S_exp_14` | `NON_RESTR` | 24 | `true` | 0 | `BOUNDED_SAMPLE_65536` | 71 / 65536 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 146 |
| 28 | `Orthogonal::o_I_prime_8` | `NON_RESTR` | 7 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 128 / 128 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 51 |
| 36 | `Kap_4_1(6)_d36` | `NON_RESTR` | 6 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 64 / 64 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 236 |
| 36 | `o_I_prime(9)_d36` | `NON_RESTR` | 8 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 256 / 256 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 205 |
| 42 | `BGLLS-GAL-046` | `NON_RESTR` | 36 | `true` | 0 | `BOUNDED_SAMPLE_65536` | 97 / 65536 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 1140 |
| 44 | `Chev_D5_prime_d44` | `CHEVALLEY` | 10 | `false` | 1 | `EXHAUSTIVE_QUADRATIC` | 0 / 1024 | `CHEVALLEY_W3_OBSTRUCTED` | `false` | 654 |
| 45 | `o_I_prime(10)_d45` | `NON_RESTR` | 9 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 512 / 512 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 794 |
| 48 | `psl_7_GF2_d48` | `CHEVALLEY` | 0 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1 / 1 | `CHEVALLEY_W3_LIFTABLE` | `true` | 920 |
| 48 | `psu_7_GF2_d48` | `CHEVALLEY` | 0 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1 / 1 | `CHEVALLEY_W3_LIFTABLE` | `true` | 1304 |
| 55 | `Kap_3(11)_oI_prime_d55` | `NON_RESTR` | 10 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1024 / 1024 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 3136 |
| 56 | `BGLLS-GAL-047` | `NON_RESTR` | 48 | `true` | 0 | `BOUNDED_SAMPLE_65536` | 161 / 65536 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 6599 |
| 62 | `psl_8_GF2_d62` | `CHEVALLEY` | 0 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1 / 1 | `CHEVALLEY_W3_LIFTABLE` | `true` | 5362 |
| 62 | `psu_8_GF2_d62` | `CHEVALLEY` | 0 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 1 / 1 | `CHEVALLEY_W3_LIFTABLE` | `true` | 7233 |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | `NON_RESTR` | 18 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 262144 / 262144 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 8910 |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | `NON_RESTR` | 42 | `true` | 0 | `EXACT_IDENTICALLY_ZERO` | 4398046511104 / 4398046511104 | `NON_RESTRICTED_W3_LIFTABLE` | `true` | 11927 |

*(Note: For `EXACT_IDENTICALLY_ZERO` and `EXACT_AFFINE_SOLVER`, `Liftable / Tested` reports exact counts over all `2^(dim H^2)` inequivalent mod-4 lifts. For `BOUNDED_SAMPLE_65536` on the 3 higher-`H^2` `Der(O_Z)` Weil restrictions with `dim H^2 in {24, 36, 48}`, 65,536 strictly distinct branches (weight 0, all weight 1, all weight 2, plus PRNG samples) were evaluated on the exact quadratic map `f: H^2 -> H^3`.)*

---

## 3. Part B Diagnostic: All 15 `NON_RESTRICTED_LIFTABLE` Algebras

For every `NON_RESTRICTED_LIFTABLE` algebra, we measured the exact basis-independent restrictedness failure dimension `Delta_restr = dim(span((ad e_i)^2) / (span((ad e_i)^2) cap Im(ad)))`, the full iterated `[2]`-envelope `dim L_[2]`, the centroid `dim Cent(L)`, and the exact spaces of invariant symmetric (`InvSym(L)`) and alternating (`InvAlt(L)`) bilinear forms.

| `d` | Record ID | `Im(ad)` | `span(ad^2)` | `cap` | **`Delta_restr`** | `L_[2]` | `Der` | `Cent` | `InvSym` (rk) | `InvAlt` (rk) | Form/Forcing Mechanism | `W_3` Status |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|---|
| 10 | `Orthogonal::o_I_prime_5` | 10 | 4 | 0 | **4** | 14 | 14 | 1 | 1 (10) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | 14 | 5 | 2 | **3** | 17 | 20 | 1 | 1 (14) | 1 (14) | Alternating/Octonion form | SURVIVES (branch-dep) |
| 15 | `14` | 15 | 10 | 0 | **10** | 25 | 25 | 5 | 5 (15) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 15 | `Kap3_6_H2_Simple_Class_11` | 15 | 4 | 0 | **4** | 19 | 20 | 1 | 1 (15) | 0 (0) | Orthogonal form | SURVIVES (branch-dep) |
| 21 | `Orthogonal::o_I_prime_7` | 21 | 6 | 0 | **6** | 27 | 27 | 1 | 1 (21) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 28 | `CITF::Res_GF4_S_exp_14` | 28 | 10 | 4 | **6** | 34 | 40 | 2 | 2 (28) | 2 (28) | Alternating/Octonion form | SURVIVES (branch-dep) |
| 28 | `Orthogonal::o_I_prime_8` | 28 | 6 | 0 | **6** | 34 | 35 | 1 | 1 (28) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 36 | `Kap_4_1(6)_d36` | 36 | 6 | 0 | **6** | 42 | 42 | 1 | 1 (36) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 36 | `o_I_prime(9)_d36` | 36 | 8 | 0 | **8** | 44 | 44 | 1 | 1 (36) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 42 | `BGLLS-GAL-046` | 42 | 15 | 6 | **9** | 51 | 60 | 3 | 3 (42) | 3 (42) | Alternating/Octonion form | SURVIVES (branch-dep) |
| 45 | `o_I_prime(10)_d45` | 45 | 8 | 0 | **8** | 53 | 54 | 1 | 1 (45) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 55 | `Kap_3(11)_oI_prime_d55` | 55 | 10 | 0 | **10** | 65 | 65 | 1 | 1 (55) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 56 | `BGLLS-GAL-047` | 56 | 20 | 8 | **12** | 68 | 80 | 4 | 4 (56) | 4 (56) | Alternating/Octonion form | SURVIVES (branch-dep) |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | 63 | 18 | 0 | **18** | 81 | 81 | 3 | 3 (63) | 0 (0) | Orthogonal form | SURVIVES (all) |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | 63 | 42 | 0 | **42** | 105 | 105 | 21 | 21 (63) | 0 (0) | Orthogonal form | SURVIVES (all) |

### Structural Dichotomy Across the 15 Non-Restricted Survivors

1. **Orthogonal Non-Alternating Lattice Class (11 / 15):** `o_I'(5,6,7,8,9,10,11)`, `Kap_4_1(6)_d36`, `14` (`Res_GF32(W(1;2)')`), `CITF_d63_Res_GF8_oI_prime_7`, and `ScalarExt_W1_prime(2)_tensor_F2pow21_d63`. Every single algebra in this class satisfies: (a) `dim InvSym(L) = dim Cent(L)` with a **nondegenerate** symmetric invariant form (`max rank = d`), (b) **`dim InvAlt(L) = 0`** (strictly non-alternating orthogonal form), (c) **`span((ad e_i)^2) cap Im(ad) = {0}`** and all `d/d` basis elements fail restrictedness, and (d) `W_3` survival on 100% of branches for 10/11 records (and exact `32/16,384` affine orthogonal slice for `o_I'(6)`).
2. **Alternating-Form Octonion Derivation Class (4 / 15):** `CITF::S_exp(3;1,1,1)_derived` (`d=14`), `CITF::Res_GF4_S_exp_14` (`d=28`), `BGLLS-GAL-046` (`d=42`), and `BGLLS-GAL-047` (`d=56`). Every member satisfies: (a) `dim InvAlt(L) = dim InvSym(L) = dim Cent(L) = r` with a **nondegenerate invariant alternating form** (`max rank = d`), (b) nonzero intersection `dim(span((ad e_i)^2) cap Im(ad)) = 2r` with `Delta_restr = 3r` (`5r - 2r`) and `basis_failing = 3r`, (c) `w3H3ImageDim = d = 14r` with genuine quadratic NR obstruction and branch-dependent `W_3` survival (`64/4,096` exhaustively at `d=14`; `71/65,536`, `97/65,536`, `161/65,536` sampled at `d=28,42,56`, all 4/4 certified by explicit mod-8 witnesses).
3. **Zero Genuine Cartan / Divided-Power Lifts:** Although `14` (`Res_GF32(W(1;2)')`), `ScalarExt_W1_prime(2)_tensor_F2pow21_d63`, and the 4 `S_exp(3;1,1,1)'` records bear Cartan-type catalog names, both `W(1;2)' ~= so_3(Z) mod 2` and `S_exp(3;1,1,1)' ~= Der(O_Z) mod 2` are height-1 integral coincidences governed by orthogonal/alternating bilinear forms; every higher-height Cartan/divided-power algebra breaks already at `W_2 = Z/4Z`.

---

## 4. Red-Team / Truthmode Safeguards & Resource Audit

- **Peak RSS Guardrail (`< 64 MiB` / worker):** Achieved via `B^2` gauge-fixing, counting-sort `u16` frequency maps, delta-varint CSR pivots with a 12 MiB RAM tier + `/tmp` `pread` spill, and disk-spilled `L_t` backward substitution. Measured Peak RSS (`VmHWM`) across all 24 records sequentially in a single worker: **`51.98 MiB`** (`53,232 KiB`).
- **Independent Verification:**
  - `24 / 24` binary-vs-JSON tensor cross-verification (`0` mismatches).
  - `24 / 24` exact agreement with `results_03_lift_sweep.json` on `dimB3`, `omega2RawNnz`, and `frob0 == restrictednessFailureDim`.
  - `24 / 24` exact agreement between compressed quadratic obstruction map `f: H^2 -> H^3` and direct mod-8 Jacobiator reduction.
  - `23 / 23` liftable algebras independently certified by reconstructing explicit mod-8 structure constants `c_hat_{ij}^k in Z/8Z` and checking strict alternation + exact mod-8 Jacobi across all `C(d, 3) * d` equations.
  - `1 / 1` obstructed algebra (`Chev_D5_prime_d44`) verified both exhaustively (`0 / 1,024`) and via 32 direct non-shortcut mod-8 Jacobiator checks.
  - `0` quarantined rejects (`quarantine/w3_rejects.jsonl` empty).


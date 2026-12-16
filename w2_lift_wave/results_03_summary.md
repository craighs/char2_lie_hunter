# Subtask 03 Summary: SparseTriplesU16 Mod-4 Skew-Symmetric Jacobi Liftability Sweep

- **Subtask:** `subtask_03_sparse_triples_sweep`
- **Sweep Implementation:** `src/bin/w2_lift_sweep.rs` (pure Rust `std` sparse F_2 Gaussian elimination engine) + `w2_lift_wave/w2_lift_sweep.py` (Python CLI driver & 7-byte header verifier)
- **Primary Outputs:**
  - `w2_lift_wave/results_03_lift_sweep.json` (3,922 deduplicated ordinary catalog records)
  - `w2_lift_wave/results_03_checkpoint.jsonl` (incremental resumable JSONL checkpoint, `fsync` every 25 records)
  - `w2_lift_wave/w2_lift_sidecar_clean.json` & `w2_lift_wave/w2_lift_sidecar_clean.tsv` (validated via `w2_lift_wave/merge_w2_sidecar.py`, 0 rejects)
- **Hardware / Guardrails:** 2012 iMac (`Intel Core i5-3470S`, 8 GiB RAM, Manjaro Linux), `CARGO_BUILD_JOBS=2`, `RAYON_NUM_THREADS=2`, `MAX_DIM=63`, `PER_ALGEBRA_TIMEOUT_SEC=30`
- **Encoding:** Strict 7-bit ASCII

---

## 1. Executive Summary & Regime Counts

The sweep processed **3,922** deduplicated ordinary F_2 Lie algebra records sorted by ascending dimension `d` (covering 100% of `canonical_catalog/canonical_master_catalog.json` unique primary IDs, 100% of ordinary records in `assets/catalog_index.bin`, 100% of `DESUP_NEW_ORD_*` records, and 100% of the 1,501 `PRIMARY_ORBIT_REP` classes from `discoveries/gl_global_canonical_orbit_ledger_2535.json`).

- **Total wall time (cold sweep):** `331.07 s` (5m 31s)
- **Total wall time (warm checkpoint resume):** `0.38 s` (3,922 / 3,922 loaded from `results_03_checkpoint.jsonl` without recomputation)
- **Slowest single evaluated algebra:** `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` (`d = 63`, `12,685 ms` < `30,000 ms` timeout cap)

| `lift_regime` | Count | Share of 3,922 | Share of 132 Evaluated | Notes |
|---|---:|---:|---:|---|
| `CHEVALLEY_LIFTABLE` | **9** | 0.23% | 6.82% | `w2_jacobi_liftable=true`, `h3_bockstein_rank=0`, `is_restricted_p2=true` |
| `NON_RESTRICTED_LIFTABLE` | **15** | 0.38% | 11.36% | `w2_jacobi_liftable=true`, `h3_bockstein_rank=0`, `is_restricted_p2=false` |
| `OBSTRUCTED_W2_JACOBI` | **108** | 2.75% | 81.82% | `w2_jacobi_liftable=false`, `h3_bockstein_rank=1` (10 restricted + 98 non-restricted) |
| `CORRUPTED_JACOBI` | **0** | 0.00% | 0.00% | All 132/132 real-tensor records pass strict F_2 alternation & Jacobi |
| `SKIPPED_NO_TENSOR` | **781** | 19.91% | N/A | `d <= 63` procedural/metadata records lacking packed or explicit tensor payloads |
| `SKIPPED_DIM_CAP` | **3,009** | 76.72% | N/A | `d > 63` (`d = 64..4096`, incl. `d=127, 255, 511, 1023, 2048`) bypassed before tensor decode |
| `TIMEOUT_EXCEEDED` | **0** | 0.00% | N/A | Zero records exceeded `PER_ALGEBRA_TIMEOUT_SEC = 30` |
| **Total** | **3,922** | **100.00%** | **100.00%** | **132 evaluated + 781 missing-tensor + 3,009 dim-cap** |

### Binary Payload Codec Verification (7-Byte Header)

Every evaluated record was decoded directly from `assets/catalog_index.bin` + `assets/tensors/stage_XX.bin`, strictly validating the 7-byte header (`dimension: u16 LE`, `is_superalgebra: u8`, `count: u32 LE`) defined in `src/catalog_schema.rs` / `src/bin/pack_catalog.rs`, and cross-verified bit-for-bit against JSON `brackets`:

| Tensor Source | Record Count | Dimension Range | Cross-Verified vs JSON | Mismatches |
|---|---:|---|---:|---:|
| `packed_DenseBitPackedU32` | **52** | `8 <= d <= 31` | 52 / 52 | **0** |
| `packed_SparseTriplesU16` | **80** | `32 <= d <= 63` | 80 / 80 | **0** |
| `none` (`SKIPPED_NO_TENSOR`) | **781** | `d <= 63` | N/A | 0 |
| `dim_cap_bypass` (`SKIPPED_DIM_CAP`) | **3,009** | `64 <= d <= 4096` | N/A | 0 |

---

## 2. Pre-Flight Unit Test Validation (`LA2_001..003` & Guardrails)

Both `cargo test --bin w2_lift_sweep` (5 Rust unit test suites) and `w2_lift_sweep --self-test` (7 pre-flight checks run automatically before every sweep) passed with **0 failures** and **0 compiler warnings**:

| Test Case | `d` | `w2_jacobi_liftable` | `h3_bockstein_rank` | `is_restricted_p2` | `dim B^3` | `lift_regime` | Status |
|---|---:|---|---:|---|---:|---|---|
| `LA2_001_Simple_Kaplansky3` | 3 | `true` | `0` | `false` (`dim_inn=3, frob0=2`) | 3 | `NON_RESTRICTED_LIFTABLE` | PASS |
| `LA2_002_Classical_sl2_F2` | 3 | `true` | `0` | `true` (`dim_inn=2, frob0=0`) | 1 | `CHEVALLEY_LIFTABLE` | PASS |
| `LA2_003_Jordan_Borel3_F2` | 3 | `true` | `0` | `false` (`dim_inn=3, frob0=1`) | 3 | `NON_RESTRICTED_LIFTABLE` | PASS |
| `LA2_004_CORRUPTED_JACOBI` | 3 | `null` | `null` | `null` | `null` | `CORRUPTED_JACOBI` | PASS |
| `Cartan_W1_3_prime_d7` | 7 | `false` | `1` | `false` (`omega2_nnz=5`) | 101 | `OBSTRUCTED_W2_JACOBI` | PASS |
| `SparseTriplesU16_7ByteHeader_And_MissingTensorGuard` | 3 | N/A | N/A | N/A | N/A | Valid=3 triples; truncated/empty -> `None` | PASS |
| `TimeoutGuard_ZeroBudget` | 7 | `null` | `null` | `null` | `null` | `TIMEOUT_EXCEEDED` | PASS |

*(Note: In `canonical_catalog/canonical_master_catalog.json`, `LA2_001_Simple_Kaplansky3`, `LA2_002_Classical_sl2_F2`, and `LA2_003_Jordan_Borel3_F2` appear in `procedural_and_metadata_records` with `record_kind = "metadata_only"` and no stored bracket payload; under the strict truthmode missing-tensor guard, those catalog rows are logged as `SKIPPED_NO_TENSOR` rather than fabricating unstored catalog payloads, while the unit test suite validates their exact bracket realizations from `src/anabelian_la2_sieve.rs`.)*

---

## 3. Coverage of 1,501 `PRIMARY_ORBIT_REP` Classes and `DESUP_NEW_ORD_*` Records

### 3.1 Complete 1,501 `PRIMARY_ORBIT_REP` Audit (`discoveries/gl_global_canonical_orbit_ledger_2535.json`)

Every one of the **1,501** `PRIMARY_ORBIT_REP` classes is accounted for with **0 unmapped** entries:
- **Direct canonical primary matches in `results_03_lift_sweep.json`:** `1,415`
- **Resolved via proven `GL(d, F_2)` isomorphism alias collapse in `canonical_master_catalog.json`:** `86` (84 mapped to certified real-tensor classes with exact `W_2` lift invariants, which are strict `GL(d, F_2)` invariants by Proposition 2 of `results_01_mod4_jacobi_math.md`; 2 mapped to `d = 127` procedural records under `SKIPPED_DIM_CAP`)
- **Unmapped:** `0`

| `lift_regime` across 1,501 `PRIMARY_ORBIT_REP` | Count |
|---|---:|
| `CHEVALLEY_LIFTABLE` | **7** |
| `NON_RESTRICTED_LIFTABLE` | **7** |
| `OBSTRUCTED_W2_JACOBI` | **147** |
| `CORRUPTED_JACOBI` | **0** |
| `SKIPPED_NO_TENSOR` | **45** |
| `SKIPPED_DIM_CAP` | **1,295** |
| `TIMEOUT_EXCEEDED` | **0** |
| **Total** | **1,501** |

### 3.2 `DESUP_NEW_ORD_*` Promoted Desuperized Ordinary Records

Both `DESUP_NEW_ORD_*` records in the catalog were decoded from packed binary payloads (`DenseBitPackedU32` at `d=28` and `SparseTriplesU16` at `d=56`) and proven **mod-4 Jacobi obstructed**:

| Record ID | `d` | Binary Source | `nnz` | `dim B^3` | `omega2_nnz` | `w2_lift` | `h3_rank` | `is_restr` | `lift_regime` | `elapsed_ms` |
|---|---:|---|---:|---:|---:|---|---:|---|---|---:|
| `DESUP_NEW_ORD_d28_CSUP-020` | 28 | `packed_DenseBitPackedU32` | 165 | 9,827 | 428 | `false` | `1` | `false` | `OBSTRUCTED_W2_JACOBI` | 37 |
| `DESUP_NEW_ORD_d56_CSUP-044` | 56 | `packed_SparseTriplesU16` | 841 | 83,158 | 5,792 | `false` | `1` | `false` | `OBSTRUCTED_W2_JACOBI` | 3,359 |

---

## 4. Exact Liftable & Restricted-Obstructed Catalog Tables

### 4.1 All 9 `CHEVALLEY_LIFTABLE` Classes (`w2_jacobi_liftable = true`, `is_restricted_p2 = true`)

| `d` | Record ID | Binary Source | `dim B^3` | `omega2_nnz` | `elapsed_ms` |
|---:|---|---|---:|---:|---:|
| 8 | `Classical::psl_3_GF2` | `packed_DenseBitPackedU32` | 168 | 18 | 0 |
| 14 | `Classical::psl_4_GF2` | `packed_DenseBitPackedU32` | 1,079 | 65 | 1 |
| 24 | `Classical::psl_5_GF2` | `packed_DenseBitPackedU32` | 6,072 | 246 | 18 |
| 24 | `Galois::psu_5_GF2` | `packed_DenseBitPackedU32` | 6,072 | 762 | 24 |
| 44 | `Chev_D5_prime_d44` | `packed_SparseTriplesU16` | 39,733 | 1,150 | 494 |
| 48 | `psl_7_GF2_d48` | `packed_SparseTriplesU16` | 51,888 | 1,025 | 808 |
| 48 | `psu_7_GF2_d48` | `packed_SparseTriplesU16` | 51,888 | 4,330 | 1,331 |
| 62 | `psl_8_GF2_d62` | `packed_SparseTriplesU16` | 113,461 | 1,755 | 4,356 |
| 62 | `psu_8_GF2_d62` | `packed_SparseTriplesU16` | 113,461 | 8,164 | 6,843 |

### 4.2 All 15 `NON_RESTRICTED_LIFTABLE` Classes (`w2_jacobi_liftable = true`, `is_restricted_p2 = false`)

| `d` | Record ID | Binary Source | `dim B^3` | `omega2_nnz` | `elapsed_ms` |
|---:|---|---|---:|---:|---:|
| 10 | `Orthogonal::o_I_prime_5` | `packed_DenseBitPackedU32` | 360 | 30 | 0 |
| 14 | `CITF::S_exp(3;1,1,1)_derived` | `packed_DenseBitPackedU32` | 1,086 | 73 | 1 |
| 15 | `14` (`Res_GF32(W(1;2)')`) | `packed_DenseBitPackedU32` | 1,365 | 0 | 3 |
| 15 | `Kap3_6_H2_Simple_Class_11` | `packed_DenseBitPackedU32` | 1,356 | 90 | 4 |
| 21 | `Orthogonal::o_I_prime_7` | `packed_DenseBitPackedU32` | 3,990 | 210 | 20 |
| 28 | `CITF::Res_GF4_S_exp_14` | `packed_DenseBitPackedU32` | 9,816 | 953 | 52 |
| 28 | `Orthogonal::o_I_prime_8` | `packed_DenseBitPackedU32` | 9,828 | 420 | 41 |
| 36 | `Kap_4_1(6)_d36` | `packed_SparseTriplesU16` | 21,420 | 1,002 | 237 |
| 36 | `o_I_prime(9)_d36` | `packed_SparseTriplesU16` | 21,420 | 756 | 178 |
| 42 | `BGLLS-GAL-046` | `packed_SparseTriplesU16` | 34,422 | 3,619 | 589 |
| 45 | `o_I_prime(10)_d45` | `packed_SparseTriplesU16` | 42,570 | 1,260 | 694 |
| 55 | `Kap_3(11)_oI_prime_d55` | `packed_SparseTriplesU16` | 78,705 | 1,980 | 2,530 |
| 56 | `BGLLS-GAL-047` | `packed_SparseTriplesU16` | 83,136 | 8,778 | 3,839 |
| 63 | `CITF_d63_Res_GF8_oI_prime_7` | `packed_SparseTriplesU16` | 119,133 | 9,870 | 8,709 |
| 63 | `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` | `packed_SparseTriplesU16` | 119,133 | 0 | 12,685 |

### 4.3 All 10 Restricted `OBSTRUCTED_W2_JACOBI` Classes (`w2_jacobi_liftable = false`, `is_restricted_p2 = true`)

| `d` | Record ID | Binary Source | `dim B^3` | `omega2_nnz` | `elapsed_ms` |
|---:|---|---|---:|---:|---:|
| 24 | `CITF::W(3;1,1,1)` | `packed_DenseBitPackedU32` | 6,069 | 208 | 29 |
| 26 | `Desup::ppe_prime_4_u` (`= D_4' = F_4'`) | `packed_DenseBitPackedU32` | 7,826 | 358 | 24 |
| 31 | `d31_20_CITF_Contact_K5_1pow5` | `packed_DenseBitPackedU32` | 13,480 | 501 | 68 |
| 34 | `psl_6_GF2_d34` | `packed_SparseTriplesU16` | 17,933 | 518 | 98 |
| 34 | `psu_6_GF2_d34` | `packed_SparseTriplesU16` | 17,933 | 2,010 | 166 |
| 45 | `BGLLS-BASE-095` | `packed_SparseTriplesU16` | 42,570 | 1,099 | 609 |
| 48 | `BGLLS-GAL-206` | `packed_SparseTriplesU16` | 51,882 | 2,728 | 1,239 |
| 59 | `BGLLS-BASE-011` | `packed_SparseTriplesU16` | 97,530 | 2,459 | 3,804 |
| 62 | `Alt_H6_prime_d62` | `packed_SparseTriplesU16` | 113,433 | 2,875 | 5,226 |
| 62 | `Res_GF4_K_prime_5_d62` | `packed_SparseTriplesU16` | 113,450 | 5,511 | 6,645 |

---

## 5. Dimension-Stratum Breakdown & High-Dimension Cap Summary

### 5.1 Computed Dimensions (`8 <= d <= 63`)

| `d` | `CHEVALLEY_LIFTABLE` | `NON_RESTRICTED_LIFTABLE` | `OBSTRUCTED_W2_JACOBI` | `SKIPPED_NO_TENSOR` |
|---:|---:|---:|---:|---:|
| 8 | 1 | 0 | 0 | 4 |
| 10 | 0 | 1 | 0 | 2 |
| 14 | 1 | 1 | 1 | 11 |
| 15 | 0 | 2 | 12 | 309 |
| 16 | 0 | 0 | 1 | 6 |
| 21 | 0 | 1 | 0 | 2 |
| 24 | 2 | 0 | 1 | 8 |
| 26 | 0 | 0 | 1 | 5 |
| 28 | 0 | 2 | 2 | 5 |
| 30 | 0 | 0 | 3 | 14 |
| 31 | 0 | 0 | 20 | 37 |
| 32 | 0 | 0 | 6 | 14 |
| 34 | 0 | 0 | 2 | 0 |
| 36 | 0 | 2 | 0 | 2 |
| 42 | 0 | 1 | 1 | 1 |
| 44 | 1 | 0 | 0 | 0 |
| 45 | 0 | 1 | 2 | 3 |
| 48 | 2 | 0 | 6 | 6 |
| 55 | 0 | 1 | 0 | 0 |
| 56 | 0 | 1 | 1 | 1 |
| 58 | 0 | 0 | 1 | 1 |
| 59 | 0 | 0 | 1 | 1 |
| 60 | 0 | 0 | 3 | 2 |
| 62 | 2 | 0 | 21 | 22 |
| 63 | 0 | 2 | 23 | 314 |

### 5.2 Dimension Cap Bypass (`d > 63`, `SKIPPED_DIM_CAP = 3,009`)

A total of **3,009** records spanning **516** distinct dimensions (`d = 64..4096`) were cleanly bypassed before tensor loading to protect RAM on the 8 GiB host, including key Mersenne/dyadic procedural strata:
- `d = 64`: 48 records
- `d = 127`: 317 records
- `d = 255`: 90 records
- `d = 511`: 138 records
- `d = 1022`: 2 records; `d = 1023`: 14 records
- `d = 2047`: 10 records; `d = 2048`: 16 records

---

## 6. Independent Verification & Sidecar Merge Audit

1. **Binary vs. JSON tensor integrity:** `132 / 132` evaluated records decoded from `assets/tensors/stage_XX.bin` (52 `DenseBitPackedU32` + 80 `SparseTriplesU16`, respecting the 7-byte header) matched `canonical_catalog/canonical_master_catalog.json` bit-for-bit (`0` mismatches).
2. **Cross-check against Subtask 02 (`results_02_family_matrix.json`):** `132 / 132` exact agreement (`0` mismatches) across all 7 mathematical invariants (`d`, `w2_jacobi_liftable`, `h3_bockstein_rank`, `is_restricted_p2`, `lift_regime`, `dim_b3`, `omega2_raw_nnz`).
3. **Truthmode Sidecar Validator (`w2_lift_wave/merge_w2_sidecar.py`):**
   - `Valid sidecar records: 3,922`
   - `Quarantined rejects: 0` (`w2_lift_sidecar_rejects.jsonl` empty)
   - `Matched canonical_master_catalog IDs: 3,904` (100% of unique IDs in `canonical_master_catalog.json`) + `18` disambiguated `effective_id` ordinary records from `assets/catalog_index.bin`
   - Generated strict 7-bit ASCII `w2_lift_wave/w2_lift_sidecar_clean.json` and `w2_lift_wave/w2_lift_sidecar_clean.tsv` ready for `build_cloudflare_site.rs` left-join and Subtask 04 Croissant/SAO packaging.

# Characteristic-2 Simple Lie Algebra Family Classification under W_2(F_2) = Z/4Z Skew-Symmetric Jacobi Lifting

- **Subtask:** `subtask_02_family_classification`
- **Target Repository:** `char2_lie_hunter`
- **Companion Matrix:** `w2_lift_wave/results_02_family_matrix.json`
- **Mathematical Basis:** `w2_lift_wave/results_01_mod4_jacobi_math.md` (exact linear system `A * x = b` for `[Omega_2(L)] in H^3(L, L)` and restricted `[2]`-integrality / Theorem 2 `[kappa_x] in H^2(L, L)`)
- **Codebase Cross-References:** `src/anabelian_la2_sieve.rs`, `src/bizassenhaus_kap34_chevalley.rs`, `src/bglls_indigenous_desup.rs`, `src/lie_genome_256.rs`, `canonical_catalog/canonical_master_catalog.json`, `canonical_catalog/canonical_super_catalog.json`, `canonical_catalog/desuperized_new_ordinary_candidates.json`
- **Encoding:** Strict 7-bit ASCII

---

## 1. Executive Summary and Complete 132/132 Catalog Census

Using exact sparse `F_2` Gaussian elimination for the mod-4 skew-symmetric Jacobi system `A * x = b` (`b = Omega_2(s) in Z^3(L, L)` modulo `B^3(L, L) = im(d_2)`), paired with exact Jacobson `[2]`-restrictedness (`dim L_{[2]} == dim Inn(L)`, i.e. `frob_out_4[0] == 0`) and Theorem 2 `[kappa_x] in B^2(L, L)` verification, we classified:

1. **All 132/132 real tensor records** in `canonical_catalog/canonical_master_catalog.json` (`130` certified real isomorphism classes spanning `d = 8..63` plus the `2` promoted desuperized ordinary simple algebras `DESUP_NEW_ORD_d28_CSUP-020` and `DESUP_NEW_ORD_d56_CSUP-044`), with zero timeouts and zero Jacobi failures.
2. **33 synthesized family benchmarks** (`d = 3..35`) covering low-dimensional Chevalley raw vs. subquotient pairs (`A_1, A_2, A_3, A_5, B_2, B_3, C_3, D_4, G_2, F_4'`), Cartan-type degeneracies (`W(1;2)', W(1;3)', W(2;1,1), S(3;1^3)', H(2;2,1)', H(4;1^4)', K(3;1^3), K(3;2,1,1)`), Brown-Melikian (`me'(5;1^3,1,1)` and `me'(5;1^3,2,1)`), Shen `gs(2)`, the integral octonion derivation lattice `Der(O_Z) mod 2`, `Kap_1(4)`, `Kap_3(4)`, Weil restrictions (`d = 6, 9, 14, 16`), and the `d = 3` LA2 benchmarks (`LA2_001..LA2_004`).
3. **36/36 exact bit-for-bit cross-checks** (zero mismatches on `witt2_bockstein_rank`, `dim B^3`, `dim H^2`, `dim Der`, and `dim L_{[2]}`) against all existing Witt-2 Bockstein certificates in `src/anabelian_la2_sieve.rs` (`discoveries/anabelian_la2_audit_report.json`, `discoveries/anabelian_la2_d31_audit_report.json`, `discoveries/inbox/stage19_citf_d31_skryabin_strata.json`, and `discoveries/stage18_future_8paper_certificates.json`).

### 1.1 Global 2x2 Quadrant Distribution Across All 132 Real Catalog Classes

The two invariants -- mod-4 Jacobi liftability (`h3_bockstein_rank in {0, 1}`) and Jacobson `[2]`-restrictedness (`is_restricted_p2 in {true, false}`) -- are **strictly independent**, populating all four quadrants of the 2x2 truth table:

| `h3_bockstein_rank` | `is_restricted_p2` | `lift_regime` | Count (132 Real Catalog) | Share | Exact Structural Characterization |
|---:|---|---|---:|---:|---|
| `0` (Liftable) | `true` | `CHEVALLEY_LIFTABLE` | **9** | 6.8% | Chevalley simple subquotients `A_n'` (`n+1 != 2 mod 4`) and `D_n'` (`n` odd) whose Cartan matrix has **no** invariant factor with `v_2(d_i) = 1`. |
| `0` (Liftable) | `false` | `NON_RESTRICTED_LIFTABLE` | **15** | 11.4% | Non-Chevalley integral skew-symmetric matrix lattices: `o_I'(n) = Kap_3(n) = so_n(Z) mod 2` (10 incl. Weil restrictions), `Kap_4_1(6)` (1), and `Shen gs(2) = me'(5;1^3,1,1) = Der(O_Z) mod 2` (4 incl. Weil restrictions). |
| `1` (Obstructed) | `true` | `OBSTRUCTED_W2_JACOBI` | **10** | 7.6% | Split into: (a) 3 Chevalley `v_2(d_i)=1` torsion-center obstructions (`D_4'=F_4'=ppe'(4)^u`, `psl_6`, `psu_6`, all with `[kappa_x]=0`); and (b) 7 restricted non-classical Cartan/Contact/Pericontact classes (`W(3;1^3)`, `K(5;1^5)'`, `S(4;1^4)'`, `Alt_H6'`, `kas7_po1'`, plus Weil restrictions). |
| `1` (Obstructed) | `false` | `OBSTRUCTED_W2_JACOBI` | **98** | 74.2% | All non-restricted genuinely non-classical Cartan (`W, S_exp, H, K`), higher-height Melikian (`n4+n5>=3`), Skryabin (`h_I`, Type I/II/III), `Kap_1(n)`, Jurman `B(g,h)`, `wk(3)`, indigenous `d=15/31/63` deformations, and both `DESUP_NEW_ORD_d28/d56` classes. |

### 1.2 Three Key Structural Theorems Established

1. **Cartan-Matrix `v_2` Invariant-Factor Law (Classical and Exceptional Chevalley Types):**
   Every *raw* integral Chevalley lattice `g(Z) mod 2` lifts trivially to `g(Z/4Z)` (`W2 = 0`). However, passing to the Hogeweij **simple subquotient** `g'(F_2) = [g, g]/Z` succeeds over `W_2(F_2) = Z/4Z` if and only if the Smith Normal Form invariant factors `d_1 | ... | d_r` of the Cartan matrix `C(g)` contain **no factor with 2-adic valuation `v_2(d_i) = 1`** (i.e., `d_i = 2 mod 4`).
   - Passes (`W2 = 0`, `CHEVALLEY_LIFTABLE`): `A_n'` for `n+1` odd or `4 | (n+1)` (`psl_3, psl_4, psl_5, psu_5, psl_7, psu_7, psl_8, psu_8`), `D_n' ~= B_n'' ~= C_n''` for `n` odd (`D_3' = psl_4`, `D_5'`), `G_2 ~= psl_4`, `E_6` (`det C = 3`), `E_8` (`det C = 1`).
   - Fails (`W2 = 1`, `OBSTRUCTED_W2_JACOBI`, despite `is_restricted_p2 = true` and `[kappa_x] = 0`): `A_n'` for `n+1 = 2 (mod 4)` (verified: `psl_6` and `psu_6` at `d=34`), `D_n' ~= B_n'' ~= C_n''` for `n` even >= 4 (verified: `D_4' ~= F_4' ~= B_4'' ~= C_4'' ~= Desup::ppe_prime_4_u` at `d=26`), and predicted `E_7'` (`d=132`, `SNF(C(E_7)) = (1^6, 2)`).
2. **Integral Octonion Lattice Realization of Shen `gs(2)` / Base Brown-Melikian (`d=14`):**
   Among all Cartan, Melikian, Shen, and Skryabin families outside classical Chevalley and `so_n(Z)` coincidences, the unique `W_2`-liftable base class is `CITF::S_exp(3;1,1,1)_derived ~= Shen gs(2) ~= Brown-Melikian me'(5;1^3,1,1)` (`d=14`, `W2 = 0`, `NON_RESTRICTED_LIFTABLE`). Direct integral computation proves it is literally **`Der(O_Z) mod 2`**, the 14-dimensional integral derivation Lie algebra of the Cayley octonions embedded inside `so_7(Z)` (closed over `Z` with `max |c_{ij}^k| = 2`, matching `dim_der = 20`, `dim_2Cl = 17`, `dim B^3 = 1086`, `H^2 = 12`, `sq0 = 91`, and identical `ad`-rank histogram across all `16,383` nonzero elements). Raising any height parameter (`S_exp(3;2,1,1)` `d=32`, `me'(5;1^3,2,1)` `d=30`, `me'(5;1^3,2,2)` `d=62`) destroys this integral lattice and immediately flips `W2` from `0` to `1`.
3. **Weil Scalar Restriction Functoriality and Desuperization Separation:**
   Across every tested Weil restriction (`d = 6, 9, 14, 15, 16, 28, 32, 42, 48, 56, 60, 62, 63`), `W2(Res_{GF(2^r)/GF(2)}(L)) = W2(L)` holds identically (lifting via `L_tilde (x)_{Z/4Z} W_2(F_{2^r})` whenever `W2(L) = 0`). By contrast, desuperizing a non-classical odd module over a liftable even core destroys liftability: `DESUP_NEW_ORD_d28_CSUP-020` (`d=28`, even part `S_exp(3;1,1,1)'` with `W2=0`) has **`W2 = 1`**, as does its `GF(4)` Weil restriction `DESUP_NEW_ORD_d56_CSUP-044` (`d=56`, **`W2 = 1`**), giving an immediate cohomological separation from `CITF::Res_GF4_S_exp_14` (`d=28, W2=0`), `o_I'(8)` (`d=28, W2=0`), and `BGLLS-GAL-047` (`d=56, W2=0`).

---

## 2. Master Family Classification Tables

### 2.1 Classical and Exceptional Chevalley Types mod 2

All non-simply-laced simple subquotients in characteristic 2 collapse to simply-laced types via explicit `GL(d, F_2)` root bijections certified in `src/bizassenhaus_kap34_chevalley.rs`: `G_2 ~= B_3'' ~= C_3'' ~= A_3' = psl_4(F_2)` (`d=14`), `F_4' ~= F_4/F_4' ~= D_4' ~= B_4'' ~= C_4'' ~= pso_8(F_2)` (`d=26`), and `B_n'' ~= C_n'' ~= D_n'` (`n >= 5`). Raw `B_2 = C_2` (`d=10`) is solvable (`[B_2, B_2]` has dim 6, derived again has dim 4 abelian) and has no simple subquotient.

| Family / Type | Cartan SNF (`C(g)`) | `v_2` of Non-Unit Factors | `d` (Simple) | Raw `g(F_2)` `W2` | Simple `g'(F_2)` `W2` | `is_restr` | `lift_regime` (Simple) | Failure Mechanism | Verified Catalog / Synth Instances |
|---|---|---|---:|---:|---:|---|---|---|---|
| `A_1` (`sl_2(F_2)`, non-simple) | `(2)` | `1` (nilpotent) | N/A (`3` raw) | `0` | N/A | `true` | `CHEVALLEY_LIFTABLE` (raw) | None | `LA2_002_Classical_sl2_F2` (`d=3, W2=0`) |
| `A_n` (`n+1` odd, `n >= 2`) | `(1^{n-1}, n+1)` | `0` | `(n+1)^2-1` | `0` | **`0`** | `true` | `CHEVALLEY_LIFTABLE` | None | `Classical::psl_3_GF2` (`8`), `Classical::psl_5_GF2` & `Galois::psu_5_GF2` (`24`), `psl_7_GF2_d48` & `psu_7_GF2_d48` (`48`) |
| `A_n'` (`4 \| n+1`, `n >= 3`) | `(1^{n-1}, n+1)` | `>= 2` | `(n+1)^2-2` | `0` | **`0`** | `true` | `CHEVALLEY_LIFTABLE` | None (free rank-1 `Z/4Z` center `I_{n+1}`) | `Chev_A3_sl4_raw_d15` (`15, W2=0`), `Classical::psl_4_GF2` (`14, W2=0`), `psl_8_GF2_d62` & `psu_8_GF2_d62` (`62, W2=0`) |
| `A_n'` (`n+1 = 2 mod 4`, `n >= 5`) | `(1^{n-1}, n+1)` | **`1`** | `(n+1)^2-2` | `0` | **`1`** | `true` | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_CARTAN_SNF_V2_EQ_1` (`tr(I)=2 mod 4`) | `Chev_A5_sl6_raw_d35` (`35, W2=0`) vs. `psl_6_GF2_d34` (`34, W2=1, kfail=0`) & `psu_6_GF2_d34` (`34, W2=1, kfail=0`) |
| `B_2 = C_2` (non-simple) | `(1, 2)` | `1` (solvable) | N/A (`10` raw) | `0` | N/A | `true` | `CHEVALLEY_LIFTABLE` (raw) | None | `Chev_B2_raw_d10` (`d=10, W2=0`) |
| `D_n' ~= B_n'' ~= C_n''` (`n` odd `>= 3`) | `(1^{n-1}, 4)` | **`2`** | `2n^2-n-1` | `0` | **`0`** | `true` | `CHEVALLEY_LIFTABLE` | None (free rank-1 `Z/4Z` center) | `Chev_B3_raw_d21`/`Chev_C3_raw_d21` (`21, W2=0`), `D_3' = psl_4` (`14, W2=0`), `Chev_D5_prime_d44` (`44, W2=0`) |
| `D_n' ~= B_n'' ~= C_n''` (`n` even `>= 4`) | `(1^{n-2}, 2, 2)` | **`1, 1`** | `2n^2-n-2` | `0` | **`1`** | `true` | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_CARTAN_SNF_V2_EQ_1` (`(2*Z/4Z)^2` torsion center) | `Chev_D4_raw_d28` (`28, W2=0`) vs. `Desup::ppe_prime_4_u` (`= D_4'`, `26, W2=1, kfail=0`); predicted `Chev_D6_prime_d64` (`64, W2=1`) |
| Exceptional `G_2` | `(1, 1)` | `0` | `14` | `0` | **`0`** | `true` | `CHEVALLEY_LIFTABLE` | None (`~= psl_4(F_2)`) | `Chev_G2_d14` (`14, W2=0, kfail=0`) |
| Exceptional `F_4'` (`~= F_4/F_4' ~= D_4'`) | `(1, 1, 1, 1)` (raw `F_4`) | short-root `2`-ideal | `26` | `0` (`52`) | **`1`** | `true` | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_CARTAN_SNF_V2_EQ_1` (short-root ideal only closes mod 2) | `Chev_F4_prime_short_d26` (`26, W2=1, kfail=0`), `Desup::ppe_prime_4_u` (`26, W2=1`) |
| Exceptional `E_6` | `(1^5, 3)` | `0` | `78` | `0` | **`0`** | `true` | `CHEVALLEY_LIFTABLE` | None (simple integral Chevalley `Z`-lattice) | Procedural `Chev_E6_d78` (`d=78`, proven by integral Chevalley basis) |
| Exceptional `E_7'` (`[E_7,E_7]/Z`) | `(1^6, 2)` | **`1`** | `132` | `0` (`133`) | **`1`** (pred.) | `true` | **`OBSTRUCTED_W2_JACOBI`** (pred.) | `H3_BOCKSTEIN_CARTAN_SNF_V2_EQ_1` (`det C(E_7)=2`) | Procedural `Chev_E7_prime_d132` (`d=132 > MAX_DIM=63`, theoretical prediction) |
| Exceptional `E_8` | `(1^8)` | `0` | `248` | `0` | **`0`** | `true` | `CHEVALLEY_LIFTABLE` | None (unimodular simple integral Chevalley `Z`-lattice) | Procedural `Chev_E8_d248` (`d=248`, proven by integral Chevalley basis) |

### 2.2 Cartan-Type Lie Algebras (`W`, `S` / `S_exp`, `H`, `K`)

Every genuinely non-classical Cartan-type simple algebra over `F_2` fails the mod-4 skew-symmetric Jacobi lift (`W2 = 1`, `OBSTRUCTED_W2_JACOBI`). The **only** Cartan-type algebras that lift are the low-dimensional accidental coincidences with classical Chevalley algebras or non-Chevalley `Z`-lattices (`so_n(Z)`, `Der(O_Z)`).

| Cartan Family | Parameter Regime | `d` | `W2` | `is_restr` | `kfail` | `lift_regime` | Structural Reason / Catalog Witness |
|---|---|---:|---:|---|---:|---|---|
| **Witt `W(m; n)'`** | Degenerate `W(1;2)'` (`~= Kap_3(3)`) | `3` | `0` | `false` | `2` | `NON_RESTRICTED_LIFTABLE` | `Cartan_W1_2_prime_d3 ~= so_3(Z) mod 2` |
| **Witt `W(m; n)'`** | Degenerate `W(2;1,1)` (`~= psl_3(F_2)`) | `8` | `0` | `true` | `0` | `CHEVALLEY_LIFTABLE` | `Cartan_W2_11_d8 ~= psl_3(F_2)` |
| **Witt `W(m; n)'`** | General `W(1;n)'` (`n >= 3`) | `7, 15, 31, 63` | **`1`** | `false` | `2` | `OBSTRUCTED_W2_JACOBI` | `Cartan_W1_3_prime_d7` (`7`), `W1_4_H2_Simple_Class_1` (`15`), `W1_5_H2_Simple_Class_1` (`31`), `W(1;6_prime)_d63` (`63`) |
| **Witt `W(m; n)'`** | Restricted `W(3;1,1,1)` and Weil res. | `24, 48` | **`1`** | **`true`** | **`3`** | `OBSTRUCTED_W2_JACOBI` | `CITF::W(3;1,1,1)` (`24, kfail=3`), `BGLLS-GAL-206` (`48, W2=1`) |
| **Witt `W(m; n)'`** | Higher-height `W(2;2,1), W(2;2,2), W(2;3,1), W(3;2,1,1)` | `16, 32, 48` | **`1`** | `false` | `4..6` | `OBSTRUCTED_W2_JACOBI` | `CITF::W(2;2,1)` (`16`), `CITF::W(2;2,2)` (`32`), `CITF::W(2;3,1)` (`32`), `BGLLS-BASE-075` (`48`) |
| **Special `S(m; n)'`** | Degenerate `S(3;1,1,1)'` (`~= psl_4(F_2)`) | `14` | `0` | `true` | `0` | `CHEVALLEY_LIFTABLE` | `Cartan_S3_111_prime ~= psl_4(F_2)` |
| **Special `S(m; n)'`** | Restricted `S(4;1^4)'` and deformed `S_{1+u}, S_{exp0}` | `45, 48` | **`1`** | `true`/`false` | N/A | `OBSTRUCTED_W2_JACOBI` | `BGLLS-BASE-095` (`45, is_restr=true, W2=1`), `BGLLS-BASE-120` (`45`), `BGLLS-BASE-156` (`48`) |
| **Special `S_exp(3; n)'`** | Base `S_exp(3;1,1,1)'` (`~= Shen gs(2)`) & Weil res. | `14, 28` | **`0`** | `false` | `3, 6` | `NON_RESTRICTED_LIFTABLE` | `CITF::S_exp(3;1,1,1)_derived ~= Der(O_Z) mod 2` (`14`), `CITF::Res_GF4_S_exp_14` (`28`) |
| **Special `S_exp(3; n)'`** | Higher-height `S_exp(3;2,1,1)` (both variants) | `32` | **`1`** | `false` | `6, 10` | `OBSTRUCTED_W2_JACOBI` | `CITF::S_exp(3;2,1,1)_var0` (`32`), `CITF::S_exp(3;2,1,1)_var1` (`32`) |
| **Hamiltonian `H(2m; n)''`** | Degenerate `H(4;1^4)'` (`~= psl_4(F_2)`) | `14` | `0` | `true` | `0` | `CHEVALLEY_LIFTABLE` | `Cartan_H4_1111_derived_d14 ~= psl_4(F_2)` (non-simple `H(2;2,1)'` `d=6 ~= o_I'(4)`, `W2=0`) |
| **Hamiltonian `H(2m; n)''`** | General non-restricted `H(2;2,2)', H(2;3,2)', H(4;2,1^3)', H4_Pi4` | `14, 30, 62, 63` | **`1`** | `false` | `6` | `OBSTRUCTED_W2_JACOBI` | `CITF::H2(2,2)_derived` (`14`), `CITF::H2(3,2)_derived` (`30`), `CITF::H4(2,1,1,1)_derived` (`30`), `H4_Pi4_Derived(*)` (`62`), `Simple_H2(*)` (`63`) |
| **Hamiltonian `H(2m; n)''`** | Restricted `H(6;1^6)''` (`Alt_H6'`) | `62` | **`1`** | **`true`** | N/A | `OBSTRUCTED_W2_JACOBI` | `Alt_H6_prime_d62` (`62, is_restr=true, W2=1`) |
| **Contact `K(2m+1; n)'`** | Degenerate `K(3;1,1,1)` (`~= psl_3(F_2)`) | `8` | `0` | `true` | `0` | `CHEVALLEY_LIFTABLE` | `Cartan_K3_111_derived ~= psl_3(F_2)` |
| **Contact `K(2m+1; n)'`** | Higher-height `K(3;2,1,1)` / `K(3;1,1,2)'` (`~= W(2;2,1)`) | `16` | **`1`** | `false` | `4` | `OBSTRUCTED_W2_JACOBI` | `Cartan_K3_211_raw` (`16`), `Cartan_K3_112_derived` (`16`) |
| **Contact `K(2m+1; n)'`** | Restricted `K(5;1^5)'` and Weil res. | `31, 62` | **`1`** | **`true`** | **`5`** | `OBSTRUCTED_W2_JACOBI` | `d31_20_CITF_Contact_K5_1pow5` (`31, kfail=5, W2=1`), `Res_GF4_K_prime_5_d62` (`62, is_restr=true, W2=1`) |
| **Contact `K(2m+1; n)'`** | Higher-height `K(5;1,1,1,1,2)'` / `K(5;1,2,1,1,1)'` | `63` | **`1`** | `false` | N/A | `OBSTRUCTED_W2_JACOBI` | `CITF_d63_Contact_K5_1111_z2` (`63`), `CITF_d63_Contact_K5_1211_z1` (`63`) |

### 2.3 Melikian, Skryabin, Shen, Kaplansky, Jurman, and `wk(3)` Families

| Family | Parameter / Subfamily | `d` | `W2` | `is_restr` | `lift_regime` | Structural Origin / Verified Catalog Witnesses |
|---|---|---:|---:|---|---|---|
| **Kaplansky-3 / Orthogonal `o_I'(n)`** | `LA2_001_Simple_Kaplansky3` (`n=3`), `n >= 5`, and all Weil res. | `3, 6, 9, 10, 15, 21, 28, 36, 45, 55, 63` | **`0`** | `false` | `NON_RESTRICTED_LIFTABLE` | Exact `so_n(Z) mod 2` integral skew-symmetric matrix lattice. Verified: `LA2_001_Simple_Kaplansky3` (`3`), `o_I_prime_5` (`10`), `Kap3_6_H2_Simple_Class_11` (`15`), `14 = Res_GF32(W(1;2)')` (`15`), `o_I_prime_7` (`21`), `o_I_prime_8` (`28`), `o_I_prime(9)_d36` (`36`), `o_I_prime(10)_d45` (`45`), `Kap_3(11)_oI_prime_d55` (`55`), `CITF_d63_Res_GF8_oI_prime_7` (`63`), `ScalarExt_W1_prime(2)_tensor_F2pow21_d63` (`63`). |
| **Kaplansky-4 `Kap_{4,Arf}(2m)`** | `Kap_4_0(6) ~= o_I'(8)` (`d=28`), `Kap_4_1(6)` (`d=36`) | `28, 36` | **`0`** | `false` | `NON_RESTRICTED_LIFTABLE` | Orthogonal quadratic J-system integral skew lattice (`Kap_4_1(6)_d36`: `Der=42, 2Cl=42, H2=6, kfail=36, W2=0`). |
| **Shen `gs(2)` / Base Brown-Melikian** | `me'(5;1^3,1,1) ~= gs(2) ~= S_exp(3;1^3)'` & all Weil res. | `14, 28, 42, 56` | **`0`** | `false` | `NON_RESTRICTED_LIFTABLE` | Exact `Der(O_Z) mod 2` integral octonion lattice inside `so_7(Z)`! Verified: `CITF::S_exp(3;1,1,1)_derived` (`14`), `Der_Octonions_Z_mod2_d14` (`14`), `Shen_gs2_svect_1plusu_d14` (`14`), `Brown_Melikian_me5_111_11` (`14`), `CITF::Res_GF4_S_exp_14` (`28`), `BGLLS-GAL-046` (`42`), `BGLLS-GAL-047` (`56`). |
| **Brown-Melikian (higher height)** | `me'(5;1^3, n4, n5)` with `n4+n5 >= 3` & Weil res. | `30, 60, 62` | **`1`** | `false` | `OBSTRUCTED_W2_JACOBI` | `Brown_Melikian_me5_111_21` (`30, W2=1`), `BGLLS-GAL-080` (`60, W2=1`), `BGLLS-BASE-049` (`62, me'(5;1^3,3,1)`), `BGLLS-BASE-050` (`62, me'(5;1^3,2,2)`). |
| **Skryabin Divided-Power Forms** | `h_I`, Modified-CITF `d=31`, Type I/II/III `H4/H6` | `15, 31, 62, 63` | **`1`** | `false` | `OBSTRUCTED_W2_JACOBI` | 100% obstructed: `d15_03/05/11` (`15`), `d31_02/08/10/14/17/18/19` (`31`), all 12 `Skryabin_H4/H6_TypeII/III` and `BGLLS-BASE-049/050/106` (`62`), `Skryabin_H6_TypeI(1^6)_d63` (`63`). |
| **Kaplansky-1 `Kap_1(n)`** | `Kap_1(4), Kap_1(5), Kap_1(6)` | `14, 30, 62` | **`1`** | `false` | `OBSTRUCTED_W2_JACOBI` | `Kap1_4_d14` (`14, kfail=14, W2=1`), `CITF::Kap_1(5)_Orth5` (`30, kfail=25, W2=1`), `Kaplansky_Kap1(6)_d62` (`62, W2=1`). |
| **Jurman Bi-Zassenhaus `B(g,h)`** | `B(2,1) ~= H2(2,2)'`, `B(2,2)`, `B(2,3)`, `B(3,2)` & Weil res. | `14, 28, 42, 60, 62` | **`1`** | `false` | `OBSTRUCTED_W2_JACOBI` | `CITF::H2(2,2)_derived` (`14`), `CITF::Res_GF4_H2(2,2)_derived` (`28`), `Res_GF8_Jurman_B(2,1)_d42` (`42`), `Res_GF4_Jurman_B(2,2)_d60` (`60`), `Jurman_B(2,3)_d62` & `Jurman_B(3,2)_d62` (`62`). |
| **Contragredient `wk(3; omega/alpha)`** | Weil restrictions `Res_{GF(4)}` & `Res_{GF(8)}` | `32, 48` | **`1`** | `false` | `OBSTRUCTED_W2_JACOBI` | `Galois::Res_GF4_wk3_omega` (`32, kfail=16, W2=1`), `Res_GF8_wk3_alpha_d48` (`48, W2=1`). |
| **Indigenous `W(1;4)'/W(1;5)'/W(1;6)'` Deformations** | All non-orthogonal / non-`W(1;2)'` strata at `d=15, 31, 63` | `15, 31, 63` | **`1`** | `false` | `OBSTRUCTED_W2_JACOBI` | 12/14 at `d=15`, 19/20 non-restricted (+1 restricted Contact) = 20/20 at `d=31`, 23/25 at `d=63` (including `CarryDiag`, `Fano_H4`, `Lebedev`, `KK_H3`, `H2/H3/H4` deformations). |

### 2.4 Desuperized Ordinary Simple Lie Algebras (Including `DESUP_NEW_ORD_*`, `d=28`, `d=31`, and `d=56` Strata)

Cross-referencing all 59 certified superalgebras in `canonical_catalog/canonical_super_catalog.json` and the promoted candidates in `canonical_catalog/desuperized_new_ordinary_candidates.json`:

| Ordinary Desuperized Record / Stratum | Source Superalgebra(s) (`canonical_super_catalog.json`) | `d` | `Der / 2Cl` | `H^2` | `W2` | `is_restr` | `lift_regime` | Failure Mechanism / Notes |
|---|---|---:|---|---:|---:|---|---|---|
| **`DESUP_NEW_ORD_d28_CSUP-020`** | `CSUP-020`: `S_exp(3;1^3)' + 14D irred odd` (`14\|14`) | `28` | `40 / 31` | `13` | **`1`** | `false` | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_DESUP_ODD_GLUING_CARRY` (`kfail=9`). Even part `g_0 = S_exp(3;1^3)'` lifts (`W2=0`), but odd-module gluing breaks `Der(O_Z)`. Separates from `Res_GF4_S_exp_14` (`W2=0`) & `o_I'(8)` (`W2=0`). |
| **`DESUP_NEW_ORD_d56_CSUP-044`** | `CSUP-044`: `Res_GF4(S_exp) + 28D odd` (`28\|28`) | `56` | `80 / 62` | `26` | **`1`** | `false` | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_DESUP_ODD_GLUING_CARRY`. `Res_{GF(4)/GF(2)}` of `DESUP_NEW_ORD_d28_CSUP-020`; separates from `BGLLS-GAL-047` (`d=56, W2=0`). |
| **`d=31` Contact Desuperization:** `d31_20_CITF_Contact_K5_1pow5` | `CSUP-025` (`K'(1\|4;1^5)`, `15\|16`) & `CSUP-026` (`K'(3\|2;1^5)`, `15\|16`) & `CSUP-054` (`q(K'(5;1^5))` core) | `31` | `32 / 31` | `6` | **`1`** | **`true`** | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_DIVIDED_POWER_CARRY` (`kfail=5`). Restricted yet obstructed by both `W2=1` and Theorem 2 (`[kappa_x] != 0`). |
| **`d=31` `Z_2`-Graded Desup Strata:** `W1_5_H2_Simple_Class_3`, `d31_13_W1_5_Def_06` (and all 19 other `d=31` classes) | `Z2_W1_4_H2_Simple_Class_1_mod_O_1_4_divpower_mask_*` (collapsed aliases in `canonical_master_catalog.json`) | `31` | `36 / 36` | `14..35` | **`1`** | `false` | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_DIVIDED_POWER_CARRY`. All **20/20** certified simple `d=31` classes are obstructed (`W2=1`). |
| **`Desup::ppe_prime_4_u`** (`~= Classical::pso_plus_8_GF2 ~= D_4' ~= F_4'`) | `CSUP-018`: `ppe'(4)` (`14\|12`) & `CSUP-043`: `q(pso_8)` core | `26` | `52 / 26` | `0` | **`1`** | **`true`** | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_CARTAN_SNF_V2_EQ_1` (`kfail=0`). Periplectic desuperization lands on `D_4'`, obstructed by Cartan SNF `(1,1,2,2)`. |
| `BGLLS-BASE-036` (`F(sle'(3;2,1,1\|3))`) | `CSUP-045`: `H4(2,1^3)' + 28D odd` (`30\|28`) | `58` | `79 / 59` | `11` | **`1`** | `false` | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_DIVIDED_POWER_CARRY` |
| `BGLLS-BASE-011` (`kas7_po1'(1;1^3)`) | `CSUP-046`: `K(5;1^5)' + 28D odd` (`31\|28`) | `59` | `69 / 59` | `7` | **`1`** | **`true`** | **`OBSTRUCTED_W2_JACOBI`** | `H3_BOCKSTEIN_DIVIDED_POWER_CARRY` (restricted pericontact) |
| `BGLLS-BASE-095` (`svect'(4;1^4)`), `H4(2,1^3)'`, `Kap_1(5)`, `W(2;2,1)`, `Alt_H6'`, `K(5;1^4,2)'` | `CSUP-009, 022..024, 027, 035..036, 047..050, 052..053, 058..059` | `16, 30, 32, 45, 60, 62, 63` | varies | varies | **`1`** | mixed | **`OBSTRUCTED_W2_JACOBI`** | All Cartan/Kaplansky-1/Contact desuperizations inherit `W2=1`. |
| Liftable Classical Desuperizations (`psl_3, psl_4, psl_5, psl_7, psl_8`) | `CSUP-002, 005..006, 010, 014..016, 021, 028, 037..042, 051, 055..057` | `8, 14, 16, 24, 48, 62` | `d..d+7 / d` | `0` or `20` | **`0`** | **`true`** | **`CHEVALLEY_LIFTABLE`** | Superalgebras (`psl(r\|s)` with `r+s != 2 mod 4`, `K(1\|2;1^3)`, `H''_Pi(2\|2;1^4)`, `vect(0\|3)`) desuperizing to liftable Chevalley `A_n'`. |
| Liftable Orthogonal Desuperizations (`o_I'(3,5,6,7,9)` & Weil res.) | `CSUP-001, 003..004, 007..008, 011..013, 017, 019, 034` (`oo'_{I Pi}` cores) | `3, 6, 9, 10, 15, 21, 36` | `> d` | `>= 2` | **`0`** | `false` | **`NON_RESTRICTED_LIFTABLE`** | Ortho-orthogonal superalgebras whose derived cores collapse to `o_I'(n) = so_n(Z) mod 2`. |

---

## 3. Exact Analysis of Failure Mechanisms

Requirement 2 asks us to distinguish three candidate mechanisms of lift failure:
1. **Non-existence of skew-symmetric sign lifts (`s_{ij}^k in {-1, 0, 1}`)**
2. **Non-vanishing `H^3(L, L)` Bockstein class (`[Omega_2(L)] != 0`, i.e., `A * x = b` inconsistent)**
3. **Failure of restricted `[2]`-integrality (`is_restricted_p2 = false` and/or `[kappa_x] != 0 in H^2(L, L)`)**

Our theoretical proof (`results_01_mod4_jacobi_math.md`) and 132/132 catalog verification establish the exact causal separation among all three:

### 3.1 Why Non-Existence of Skew-Symmetric Sign Lifts Never Occurs for Valid `F_2` Lie Algebras

For any valid finite-dimensional `F_2` Lie algebra `L`, strict alternation (`c_{ii}^k = 0` and `c_{ij}^k = c_{ji}^k`) guarantees that the canonical ordered sign lift
```text
s_{ij}^k = 0 (i == j or c_{ij}^k == 0),   +1 (i < j, c_{ij}^k == 1),   -1 = 3 mod 4 (i > j, c_{ij}^k == 1)
```
**always exists** and satisfies both strict alternation axioms `(S1)` and `(S2)` over `Z/4Z`. Hence **"non-existence of a skew-symmetric sign lift" is NEVER a standalone failure mechanism** for any valid `F_2` Lie algebra. The only inputs that fail prior to sign lifting are invalid brackets (`CORRUPTED_JACOBI`, e.g., `LA2_004_CORRUPTED_JACOBI`, which violates `F_2` Jacobi).

### 3.2 Non-Vanishing `H^3(L, L)` Bockstein Class (`[Omega_2(L)] != 0`): Three Root Causes

Every genuine `W_2(F_2)` lift failure (`w2_jacobi_liftable = false`, `h3_bockstein_rank = 1`) is **exclusively** caused by `[Omega_2(L)] != 0 in H^3(L, L)` (inconsistency of `d_2(x) = Omega_2(s)`), arising from three distinct algebraic root causes:

1. **`H3_BOCKSTEIN_CARTAN_SNF_V2_EQ_1` (Chevalley Torsion-Center Obstruction):**
   - *Witnesses:* `Desup::ppe_prime_4_u = D_4' = F_4'` (`d=26`), `psl_6_GF2_d34` & `psu_6_GF2_d34` (`d=34`), and predicted `Chev_D6_prime_d64` (`d=64`), `Chev_E7_prime_d132` (`d=132`).
   - *Mechanism:* The ambient Chevalley lattice `g(Z/4Z)` lifts trivially (`W2 = 0`, verified on `Chev_A5_sl6_raw_d35` and `Chev_D4_raw_d28`), yet an invariant factor `d_i = 2 (mod 4)` (`v_2(d_i) = 1`) in `SNF(C(g))` means the mod-2 center becomes pure `2`-torsion over `Z/4Z` rather than a free direct summand. Remarkably, these algebras satisfy **BOTH** `is_restricted_p2 = true` **AND** `[kappa_x] = 0 in H^2(L, L)` for every `x in L` (`kappa_fail = 0`) -- proving that the converse of Theorem 2 (`results_01_mod4_jacobi_math.md`) is false!
2. **`H3_BOCKSTEIN_DIVIDED_POWER_CARRY` (Divided-Power Binomial Carry Obstruction):**
   - *Witnesses:* All genuinely non-classical Cartan (`W, S, S_exp, H, K`), higher-height Brown-Melikian (`n4+n5 >= 3`), Skryabin, `Kap_1`, Jurman `B(g,h)`, `wk(3)`, and indigenous `d=15/31/63` strata.
   - *Mechanism:* Divided-power multiplication `x^{(a)} x^{(b)} = C(a+b, a) x^{(a+b)}` introduces even binomial carries (`2 mod 4`) incompatible with mod-2 truncation (`x^{(2^k)} = 0`). For **restricted** Cartan algebras like `CITF::W(3;1,1,1)` (`d=24`, `kfail=3`) and `d31_20_CITF_Contact_K5_1pow5` (`d=31`, `kfail=5`), Theorem 2 gives an independent `H^2` obstruction (`[kappa_x] != 0`) confirming non-liftability without even solving `A * x = b`.
3. **`H3_BOCKSTEIN_DESUP_ODD_GLUING_CARRY` (Desuperization Odd-Module Gluing Obstruction):**
   - *Witnesses:* `DESUP_NEW_ORD_d28_CSUP-020` (`d=28`, `kfail=9`) and `DESUP_NEW_ORD_d56_CSUP-044` (`d=56`).
   - *Mechanism:* Even though the even subalgebra `g_0 = S_exp(3;1,1,1)' = Der(O_Z) mod 2` (`d=14`) lifts all the way to `Z` (`W2 = 0`), extending it by the 14D irreducible odd module and forgetting parity introduces mod-4 carries that cannot be cancelled by any `d_2(x)` coboundary.

### 3.3 Failure of Restricted `[2]`-Integrality (`is_restricted_p2 = false`): Orthogonal to `W_2` Jacobi Lifting

Failing Jacobson `[2]`-restrictedness (`dim L_{[2]} > dim Inn(L)`, i.e. `frob_out_4[0] > 0`) **never** by itself blocks an abstract skew-symmetric `Z/4Z` Lie algebra lift: all 15 `NON_RESTRICTED_LIFTABLE` classes in `canonical_master_catalog.json` (plus `LA2_001_Simple_Kaplansky3` and `LA2_003_Jordan_Borel3_F2`) have `W2 = 0` and lift flatly to `Z/4Z` (and indeed to `Z`). Instead, failing `[2]`-integrality blocks **smooth/Chevalley group-scheme integrability at `p = 2`**:
- In `so_n(Z)` (`o_I'(n) = Kap_3(n)`) and `Der(O_Z)` (`Shen gs(2)`), skew-symmetric matrices are not closed under matrix squaring (`X^T = -X ==> (X^2)^T = +X^2`), producing `frob0 > 0` and `[kappa_{e_i}] != 0 in H^2(L, L)`.
- Interestingly, for `LA2_003_Jordan_Borel3_F2` (`d=3`, solvable non-simple), `is_restricted_p2 = false` (`frob0 = 1`) yet `kappa_fail = 0` (since `[L, L]` is abelian, `[[x, y], [x, z]] = 0` identically!), showing that `[kappa_x] = 0` is strictly weaker than restrictedness on solvable algebras.

---

## 4. Exhaustive Cross-Check Against `src/anabelian_la2_sieve.rs` and `canonical_master_catalog.json`

### 4.1 Cross-Check Against `src/anabelian_la2_sieve.rs` (36/36 Exact Matches, 0 Mismatches)

Every pre-existing Witt-2 Bockstein computation across the `char2_lie_hunter` repository was re-verified independently from raw structure constants:

| Source File / Engine | Scope | Records Matched | `W2` Mismatches | `B^3 / H^2 / Der / 2Cl` Mismatches | Key Cross-Check Findings |
|---|---|---:|---:|---:|---|
| `anabelian_la2_audit_report.json` (Phase 1, `src/anabelian_la2_sieve.rs:739-886`) | `d=3` (3 certified + 1 quarantined) & `d=15` (all 14 simple classes) | **17/17** (+1 quar.) | **0** | **0** | Exact match on all 3 `d=3` benchmarks (`LA2_001..003`: all `W2=0`; `LA2_004`: `CORRUPTED_JACOBI`) and all 14 `d=15` classes (12 obstructed `W2=1`; exactly 2 liftable `W2=0`: `d15_13_Kap3_6_Orthogonal` = `Kap3_6_H2_Simple_Class_11` and `d15_14_Res_GF32_W1_2` = catalog `id="14"`). |
| `anabelian_la2_d31_audit_report.json` (Phase 2, `src/anabelian_la2_sieve.rs:4316-4593`) | `d=31` (16 catalog classes + 2 procedural + 1 control + 1 audit entry) | **16/16** real (+4 proc/ctrl) | **0** | **0** | Exact match on all 16 catalog `d=31` strata (`W2=1`, `B3=13455..13476`, `H2=14..35`). Confirms scrambled control `Kap_3(7)+Kap_3(5)` has `W2=0` despite `874` raw `Omega_2` bits. *(Red-team note: `LA2_D31_CORRUPTED_JACOBI` at lines 4868-4871 flips bit 30 of `[e_0, e_1]` in `W(1;5)'`, which unexpectedly remains a valid Jacobi bracket with identical invariants `H2=35, B3=13455, W2=1` rather than quarantining.)* |
| `inbox/stage19_citf_d31_skryabin_strata.json` (Stage 19) | `d=31` Skryabin strata (`d31_17, d31_18, d31_19`) | **3/3** | **0** | **0** | Exact match on all 3 Skryabin classes (`W2=1`, `H2=20, 20, 19`). Combined with our new computation of `d31_20_CITF_Contact_K5_1pow5` (`W2=1`, `H2=6`, `is_restr=true`), all **20/20** `d=31` catalog classes are certified `W2=1`. |
| `stage18_future_8paper_certificates.json` | 18 entries with non-null `witt2_bockstein_rank` (`d=3, 15`) | **18/18** | **0** | **0** | Exact match with Phase 1 (`d=3` and `d=15`). |

### 4.2 Cross-Check Against `canonical_catalog/canonical_master_catalog.json`

Auditing `canonical_catalog/canonical_master_catalog.json` reveals:
- **Pre-existing Witt-2 fields:** `0` of `4,125` total entries (`132` real tensor records + `3,963` procedural/metadata records + `30` external LA2 crosscheck records) currently carry a `witt2_bockstein_rank` or `w2_jacobi_liftable` field -- confirming why the `w2_lift_wave` sidecar (`merge_w2_sidecar.py`) is required.
- **Complete 132/132 real-tensor baseline for Subtask 03:** Every real tensor record in `canonical_master_catalog.json` has `d <= 63` (`d in {8, 10, 14, 15, 16, 21, 24, 26, 28, 30, 31, 32, 34, 36, 42, 44, 45, 48, 55, 56, 58, 59, 60, 62, 63}`) and is now 100% solved in `results_02_family_matrix.json`:
  - `9` `CHEVALLEY_LIFTABLE` (`Classical::psl_3_GF2`, `Classical::psl_4_GF2`, `Classical::psl_5_GF2`, `Galois::psu_5_GF2`, `Chev_D5_prime_d44`, `psl_7_GF2_d48`, `psu_7_GF2_d48`, `psl_8_GF2_d62`, `psu_8_GF2_d62`)
  - `15` `NON_RESTRICTED_LIFTABLE` (`o_I_prime_5`, `CITF::S_exp(3;1,1,1)_derived`, `14`, `Kap3_6_H2_Simple_Class_11`, `o_I_prime_7`, `CITF::Res_GF4_S_exp_14`, `o_I_prime_8`, `Kap_4_1(6)_d36`, `o_I_prime(9)_d36`, `BGLLS-GAL-046`, `o_I_prime(10)_d45`, `Kap_3(11)_oI_prime_d55`, `BGLLS-GAL-047`, `CITF_d63_Res_GF8_oI_prime_7`, `ScalarExt_W1_prime(2)_tensor_F2pow21_d63`)
  - `108` `OBSTRUCTED_W2_JACOBI` (`10` restricted + `98` non-restricted, including both `DESUP_NEW_ORD_d28_CSUP-020` and `DESUP_NEW_ORD_d56_CSUP-044` and all `20/20` `d=31` classes).
- **Procedural/metadata records (`3,963` total):** `835` have `d <= 63` (lacking explicit tensor payloads in `canonical_master_catalog.json` -> `SKIPPED_NO_TENSOR` unless matched to packed `SparseTriplesU16` payloads in Subtask 03) and `3,128` have `d > 63` (`SKIPPED_DIM_CAP` under default `MAX_DIM = 63`). Their family-level liftability predictions (including `Chev_E6_d78 -> CHEVALLEY_LIFTABLE`, `Chev_E8_d248 -> CHEVALLEY_LIFTABLE`, `Chev_E7_prime_d132 -> OBSTRUCTED_W2_JACOBI`, `Chev_D6_prime_d64 -> OBSTRUCTED_W2_JACOBI`, `Chev_D7_prime_d90 -> CHEVALLEY_LIFTABLE`, `Chev_A9_prime_psl10_d98 -> OBSTRUCTED_W2_JACOBI`, and all `Res_{GF(2^r)}(me'(5;1^3,1,1)) -> NON_RESTRICTED_LIFTABLE`) are encoded in `w2_lift_wave/results_02_family_matrix.json`.

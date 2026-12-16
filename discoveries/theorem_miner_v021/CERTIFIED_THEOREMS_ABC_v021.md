# CERTIFIED THEOREMS A, B, C -- CHAR-2 LIE HUNTER (v0.2.1 -> v0.2.2)
**Date:** 2026-12-03 | **Host:** `steve-imac131` (Manjaro Linux)

## 1. THEOREM A: Cross-Family Literature & Deformation Collapse ($d \in \{10, 14, 15\}$)
1. **$d = 10$ (`e63c1ff47982c474`):** $\text{Kap}_3(5) \cong \mathfrak{o}_I'(5)$ via an explicit order-7 coordinate permutation $g \in S_{10} \subset \text{GL}(10, \mathbb{F}_2)$ cycling $(e_0, e_6, e_5, e_4, e_3, e_2, e_1)$ and fixing $(e_7, e_8, e_9)$.
2. **$d = 14$ (`93c629df896743af`):** All 7 catalog records (`BGLLS-BASE-047`, `Chev_A3_prime_psl4_d14`, `H2(2,2)_Derived_d14`, `Kap_1(4)_d14`, `Kap1(4)_Derived_d14`, `Jurman_B(2,1)_d14`, `psl_4_GF2_d14`) collapse into a single $\mathfrak{psl}_4(\mathbb{F}_2)$ orbit via explicit permutation intertwiners of orders 7 and 12.
3. **$d = 15$ (`edf2a59d8b71fd95`):** Using the Flag-Stratified Canonical Pair-Frame Solver, **all 13 `v0.2.1` `PRIMARY_ORBIT_REP` records (all 24 unique tensors / 298 raw records)** collapse into **1 single simple $\text{GL}(15, \mathbb{F}_2)$ orbit (`Base_W1_4`)**, unifying:
   - Zassenhaus $W(1;\underline{4})^{(1)}$ (`Base_W1_4`, `W(1;4)_prime_d15`),
   - Orthogonal derived $\mathfrak{o}_I'(6)$ (`o_I_prime(6)_d15`),
   - Kirillov-Kostrikin $KK_{H_3}(\Pi_{12}I_3(1,2;1))$ (`KK_H3_Pi12I3(1,2;1)_d15`),
   - Hamiltonian $H_2((2,2);\Phi_1)$ (`H2(2,2)_Phi1_d15`), and
   - All 1st-order, 2nd-order, and LDS cohomology deformations in `edf2a59d8b71fd95`.

## 2. THEOREM B: Exact Classification of `2d3485e4176cb161` ($d=15$) & Three New $d=14$ Simple Cores
1. **Collapse of `Deform_Class_7_trial_75454` $\cong$ `LDS_d15_TrueCohomology_Class_4`:** Certified isomorphic in 1 canonical pair frame, reducing `2d3485e4176cb161` from 6 records to **5 true $\text{GL}(15, \mathbb{F}_2)$ orbits**.
2. **The 39 Conservation Law:** Every orbit in `2d3485e4176cb161` (and its 14-dimensional derived core $\mathfrak{q}_{14} = [\mathfrak{g}, \mathfrak{g}]$) satisfies:
   $$\dim \mathfrak{g}_{[2]} + \dim \text{Der}(\mathfrak{g}) = \dim \mathfrak{q}_{[2]} + \dim \text{Der}(\mathfrak{q}) = 39.$$
3. **Three New 14-Dimensional Simple/Perfect Cores ($\mathfrak{q}_{14}^{(A)}, \mathfrak{q}_{14}^{(B)}, \mathfrak{q}_{14}^{(C)}$):**
   - **Core $\mathfrak{q}_{14}^{(A)}$ (`tensorSha=58bbf21d9c11c517`):** $\dim \mathfrak{q}_{[2]} = 17, \dim \text{Der} = 22$, cascade `(12,10,8): 4096, (12,12,12): 4096`. Lifts to `Deform_Class_1` ($(g_2, \text{Der})=(17,22)$) and `Deform_Class_7_trial_75454` ($(18,21)$).
   - **Core $\mathfrak{q}_{14}^{(B)}$ (`tensorSha=5320dd6a14612fdb`):** $\dim \mathfrak{q}_{[2]} = 19, \dim \text{Der} = 20$, cascade `(12,10,8): 2048, (12,11,10): 2048, (12,12,12): 4096`. Shared by `Deform_Class_5` and `SecondOrder_Class_6` (whose 14D cores are certified isomorphic in 17 frames, while their 15D outer-derivation extensions are proved non-isomorphic by complete 16,384-frame orbit exhaustion).
   - **Core $\mathfrak{q}_{14}^{(C)}$ (`tensorSha=81af595d1072cb54`):** $\dim \mathfrak{q}_{[2]} = 19, \dim \text{Der} = 20$, cascade `(12,11,10): 4096, (12,12,12): 4096`. Unique to `SecondOrder_Class_1`.

## 3. THEOREM C: Global Laws & Central-Derivation Duality Across the Database
1. **Central-vs-Derivation Duality:** Across the entire catalog, the unique perfect non-centerless orbit (`Deform_Class_7_trial_107156_dim_15::Deform_Class_7`, $\dim Z(\mathfrak{g}) = 1$) has central quotient $\mathfrak{g}/Z(\mathfrak{g}) \cong \mathfrak{q}_{14}^{(A)}$, dual to the centerless outer-derivation extensions in `2d3485e4176cb161`.
2. **Mod-2 Killing Form Vanishing & Parity:** All 1,425 perfect orbits satisfy $\text{rank}_{\mathbb{F}_2}(K) \equiv 0 \pmod 2$ (0 odd-rank violations), and direct binary evaluation on Stage 18 (`S18_0002..S18_0007`) confirms exact mod-2 Killing rank $0$ ($\text{killRad} = d$).
3. **Dyadic & Mod-4 Concentration:** $67.9\%$ ($1,301 / 1,916$) of orbits lie in $d \in \{2^n-1, 2^n-2, 2^n\}$, with a severe forbidden trough at $d \equiv 1 \pmod 4$ ($35 / 1,916 = 1.83\%$).

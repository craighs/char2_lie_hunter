# EXECUTION STATE HANDOFF: Procedural Sandwich-Residue Contraction & Broken-Semidirect Gluing for Finite Simple LA2 (Arbitrary Dimension)

- **Date:** 2026-12-13
- **Author / Principal Investigator:** Steven Lane Craighead
- **Target Host & Workspace:** `steve-imac131` (`/home/stevec/rust_projects/char2_lie_hunter` and `~/tasks/la2_residue_contraction_wave`)
- **Orchestrator Target:** Antigravity (`agy` headless wave, `MAX_PARALLEL_AGY=2`, RAM-safe bit-packed Rust + Python Red-Team verification)
- **Reference Monograph Anchor:** *Characteristic-2 Operator Hierarchies: Mersenne Trioperate Fields, Characteristic-Two Simple Lie Algebra Taxonomies, 2-Adic Witt Lifts, and Fermat-Scrambled Quasi-Monte Carlo* (Chs. 6–10, 14; `char2_lie_hunter v0.2.5-stage19-band4`)

---

## 1. Executive Objective & Anti-GB2 Design Guardrail

### 1.1 Core Mathematical Goal
Build and certify a **basis-free, arbitrary-dimension procedural engine** (operating on both explicit `d <= 63` Stage-19B real $\mathbb{F}_2$ tensors and `64 <= d <= 4,096` procedural compressed sparse-edge callbacks using fixed-width bit-vectors) that executes two dual operations on finite simple characteristic-2 Lie algebras ($LA_2$):
1. **Top-Down Sandwich-Residue Contraction (`contract_la2`):** Given a finite simple $LA_2$ of *any* dimension $d$ (both dyadic $2^m-1, 2^m-2, r\cdot 2^m$ and non-dyadic $d = 26, 36, 44, 58, 59, 62, 70, 78, 136, 248, \dots$), extract its extremal weak/strong sandwich locus or minimal-rank ad-nilpotent kernel and compute the centralizer-residue subquotient (or divided-power top-bit Berezin/Cauchy residue $\operatorname{Res}_\tau$) to reduce $L$ down to its parent simple core $L_{\text{core}}$.
2. **Bottom-Up Broken-Semidirect Gluing (`glue_la2`):** Reconstruct higher simple $LA_2$ strata from a smaller simple core $\mathfrak{g}_0$ and module(s) $M$ by deforming the abelian semidirect ideal $\mathfrak{g}_0 \ltimes M$ via:
   - **Type A (Divided-Power Borrow Doubling):** $L_{m+1} = L_m \oplus \mathbb{F}_2 y \oplus y L_m$ ($y^2 = 0$, stitched by single-bit borrow $D_0(y) = x_0^{(2^{n_0}-1)} \in L_m$);
   - **Type B ($\mathbb{Z}/2\mathbb{Z}$ Return-Bracket / Desuperization / Quadric Complement):** $\mathfrak{g}_0 \oplus M$ with non-zero return cocycle $[M, M] \to \mathfrak{g}_0$ (e.g., $\operatorname{Kap}_{4,1}(6)$ inside $\mathcal{K}_{\text{alt}}(6)$, or $\mathfrak{psq}(n)$);
   - **Type C ($\mathbb{Z}/3\mathbb{Z}$ Cyclic Bundle Prolongation):** $\mathcal{M}_{\overline{0}} \oplus \mathcal{M}_{\overline{1}} \oplus \mathcal{M}_{\overline{2}}$ (e.g., Brown–Melikyan $\mathfrak{me}'(5; 1^3, n_4, n_5) = H(2; n_4, n_5)^{(2)} \oplus \mathcal{O}_2^2 \oplus \mathcal{O}_2$ of dimension $2^{n_4+n_5+2} - 2$).

### 1.2 Strict "Anti-GB2" Architectural Guardrail (REDTEAM Mandate)
Do **NOT** bloat CITF into an un-identifiable 4-parameter "Generalized Beta Type II" catch-all template where continuous/collinear switches alias the same $GL_d(\mathbb{F}_2)$ orbit or hide $\det_{\mathbb{F}_2}(B) = 0$ ideal collapses (`ChainCoupled` trap). Instead, enforce a **Discrete Model-Selection Decision Tree** prior to reduction:
- **Route 0 (Weil Restriction Pre-Filter):** Compute $\dim \operatorname{Cent}_{\mathbb{F}_2}(L) = r$ via bracket-word generator recursion ($r \cdot d$ unknowns, $r \le 5$). If $r > 1$, factor $L \cong \operatorname{Res}_{\mathbb{F}_{2^r}/\mathbb{F}_2}(L_0)$ to central-simple dimension $d_0 = d / r$.
- **Route 1 (Tier-I Classical / Matrix / Supermatrix — Zero Strong Sandwiches):** Strong sandwich locus $S_{\text{strong}}(L) = \{0\}$ and Witt-two ($W_2(\mathbb{F}_2) = \mathbb{Z}/4\mathbb{Z}$) Bockstein obstruction $[\beta_{\text{Lie}}(L)] = 0 \in H^3(L, L)$. Route to **Weak Square-Zero Root Centralizer Contraction** ($\ker(\operatorname{ad} e_\theta) / \operatorname{im}(\operatorname{ad} e_\theta)$ on minimal-rank weak $\operatorname{ad}(e)^2 = 0$ elements), stepping down non-dyadic ranks ($\mathfrak{psl}_{2r}: 98 \to 62 \to 34 \to 14$; $\overline{\mathfrak{sp}}_{2r}: 90 \to 44 \to 14$; $\mathfrak{psq}(n): 70 \to 48 \to 30 \to 16$; $\operatorname{Kap}_{4,1}(2k): 528 \to 136 \to 36 \to 10$).
- **Route 2 (Native CITF & Modified-CITF Divided-Power Flags — Non-Zero Strong Sandwiches):** $S_{\text{strong}}(L) \ne \{0\}$ (where $u \in S_{\text{strong}} \iff \operatorname{ad}(u)^2 = 0$ AND $\operatorname{ad}(u)\operatorname{ad}(x)\operatorname{ad}(u) = 0\;\forall x \in L$). Route to **Weisfeiler Contraction & Top-Bit Divided-Power Residue** ($d = 511 \to 255 \to 127 \to 63 \to 31 \to 15 \to 7 \to 3$, plus M5 odd-Laplacian $d = 58, 59$ and M6 Brown–Melikyan $d = 62 \to 30 \to 14$).

---

## 2. Verified Mathematical Specifications (Zero Hand-Waving)

1. **Weak vs. Strong Sandwich Separation in Characteristic 2:**
   In char 2, $\operatorname{ad}(u)^2 = 0$ implies $2\operatorname{ad}(u)\operatorname{ad}(x)\operatorname{ad}(u) = 0$ trivially, so weak square-zero elements (such as $E_{13} \in \mathfrak{sl}_3(\mathbb{F}_2)$) need NOT satisfy $[\operatorname{ad}(u)x, \operatorname{ad}(u)y] = 0$.
   - *Exact Identity:* $[\operatorname{ad}(u)x, \operatorname{ad}(u)y] = \big(\operatorname{ad}(u)\circ \operatorname{ad}(x)\circ \operatorname{ad}(u)\big)(y)$.
   - Therefore, checking strong sandwich membership on a basis $\{b_1, \dots, b_d\}$ requires verifying $\operatorname{ad}(u)^2(b_i) = 0$ for all $i$ AND $[\operatorname{ad}(u)b_i, \operatorname{ad}(u)b_j] = 0$ across the active image basis of $\operatorname{ad}(u)$ (cost: $O(k^2)$ brackets where $k = \operatorname{rank}(\operatorname{ad} u) \ll d$; e.g., $k = 2$ on Zassenhaus $W(1;n)^{(1)}$, $k = 3$ or $4$ on Stage-19 towers!).
2. **Procedural Extremal Sandwich Finder (No $2^d$ Scan):**
   Given procedural bracket access $[x, y]$ at dimension $d \le 4,096$:
   - Construct a commuting ad-nilpotent chain $x_1, \dots, x_s$ via iterated Frobenius 2-powers $(\operatorname{ad} v)^{2^q}$ until nilpotent.
   - Intersect joint kernels $K = \bigcap_{r=1}^s \ker(\operatorname{ad} x_r)$ (Theorem 6.19(2): $\dim K \le 8$ on all Stage-19 and $K(5)'$ strata) and extract minimal-rank elements $u \in K \setminus \{0\}$ satisfying $\operatorname{ad}(u)^2 = 0$.
3. **Top-Down Residue Subquotient Operators:**
   - **Weisfeiler / Sandwich Normalizer Contraction:** From $S_{\text{strong}}(L) \ne \{0\}$, form $L_{(0)} = N_L(S_{\text{strong}})$ and $L_{(k)} = \{x \in L_{(k-1)} : [x, L] \subseteq L_{(k-1)}\}$, or slice along a minimal-rank sandwich/nilpotent pair to extract the $(m-1)$-bit Stratum $(0,0)$ subalgebra $L_m \subset L_{m+1}$.
   - **Heisenberg / Root Centralizer Contraction (Non-Dyadic & Classical/Quadric):** Given a minimal-rank weak square-zero element $u$ (or hyperbolic pair $(e_u, e_v)$ with $[e_u, e_v] = e_{u+v}$ in $\operatorname{Kap}_{4,1}(2k)$), compute $C_0 = \ker(\operatorname{ad} u) / \operatorname{im}(\operatorname{ad} u)$ (or the orthogonalizer of $\{e_u, e_v, e_{u+v}\}$), pass to its derived core $C^{(k)}$, and quotient out $Z(C^{(k)})$.
4. **Basis-Scrambling Torture Test (Adversarial Red-Team Check):**
   For at least three test dimensions ($d = 15, 31, 36, 62$), conjugate the canonical sparse algebra by a random invertible matrix $P \in GL_d(\mathbb{F}_2)$ evaluated procedurally as $[x, y]_P := P([P^{-1}x, P^{-1}y])$ so the solver cannot cheat using basis-index ordering! Confirm that the recovered reduced core $L_{\text{core}}$ matches the canonical target's basis-free invariants (`d_core`, `dim Der`, `dim 2-Cl`, `frob_out`, `wp8`, `ker_min`).

---

## 3. Benchmark Test Matrix (Must Pass 100%)

| Test ID | Input Algebra $L$ | Input $d$ | Dyadic? | Route | Expected Contraction / Gluing Result |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **T1** | `Kap_4_1(6)_d36` (Arf-1 quadric) | `36` | **No** | Route 1/Quadric | Hyperbolic-triangle centralizer slice reduces $d=36$ (360 triples) $\to$ $\operatorname{Kap}_{4,1}(4)$ at $d=10$ ($\cong \mathfrak{sp}_4^{(1)}$ / derived 5D Heisenberg or simple 10D/6D core); forward embed into $\mathcal{K}_{\text{alt}}(6)$ ($d=63$) via $63 = 36 \oplus 27$. |
| **T2** | `pso_plus_10` / $\mathfrak{sp}_{10}(\mathbb{F}_2)^{(2)}$ | `44` | **No** | Route 1 (M1) | $S_{\text{strong}} = \{0\}$; minimal weak square-zero root centralizer subquotient reduces $d=44$ ($r=5$) $\to$ $d=26$ ($r=4$) $\to$ $d=14$ ($r=3$, $\mathfrak{psl}_4$). |
| **T3** | `F_sle_prime` / `kas7_po1_prime` | `58, 59` | **No** | Route 2 (M5) | $S_{\text{strong}} \ne \{0\}$; Weisfeiler / odd-Laplacian filtration audit records exact step-drop profile $\Delta_{\text{filt}}$ and degree-0 reductive/Cartan frame. |
| **T4** | Brown–Melikyan $\mathfrak{me}'(5; 1^3, 3, 1)$ & $(2,2)$ | `62` | **No** ($2^6-2$) | Route 2 (M6) | $\mathbb{Z}/3\mathbb{Z}$-bundle contraction recovers $H(2; (3,1))^{(2)}$ vs. $H(2; (2,2))^{(2)}$ ($d=14$) and separates $(3,1) \not\cong (2,2)$; bottom-up gluing rebuilds $d=62$ with 0 Jacobi errors. |
| **T5** | Stage-19 `ShallowOrth`, `Decoupled`, `Coupled`, `ChainDet1` | `127, 255, 511` | Yes ($2^m-1$) | Route 2 (M3) | Procedural MSB borrow contraction reduces $511 \to 255 \to 127 \to 63 \to 31$ matching Table 10.1 FNV-64 / `nnz_m` & `wp8` certificates; `ChainCoupled` ($\det B = 0$) flagged & quarantined at `SUBIDEAL_AT_u(2^m-3)`. |
| **T6** | Scrambled $P \in GL_{31}(\mathbb{F}_2)$ on `d31_17_ShallowOrth` | `31` | Yes (Scrambled) | Blind Route 2 | Without basis hints, recovers `dim S_strong`, Weisfeiler flag, and reduces to $d=15$ core matching unscrambled invariants 100%. |

---

## 4. Antigravity (`agy`) Wave Subtask Architecture

Create workspace `~/tasks/la2_residue_contraction_wave` (linking read-only catalog JSONs from `/home/stevec/rust_projects/char2_lie_hunter` without mutating existing git-tracked release artifacts until all tests pass):

1. **`subtask_01_discrete_router_and_sandwiches` (Rust / Python Oracle):**
   - Implement fixed-width bit-packed linear algebra (`Bv512` / `Bv4160` row-echelon, kernel, image, quotient projection) and bracket-word centroid/derivation solver.
   - Implement the Anti-GB2 Discrete Router (`route_la2`): outputs `WeilRestriction(r)`, `Tier1_WeakRootOnly`, or `Tier2_StrongSandwich(dim_S, kermin)`.
2. **`subtask_02_non_dyadic_residue_contraction` (Tests T1, T2, T3, T4):**
   - Implement weak-root centralizer subquotient contraction on $d = 36$ (`Kap_4_1(6)_d36`), $d = 44$ ($\mathfrak{sp}_{10}^{(2)}$), $d = 58, 59$ (M5 odd-Laplacian), and $d = 62$ (M6 Brown–Melikyan).
   - Verify every reduced core for `[x,x] = 0`, `0` Jacobi violations, `Z(core) = 0`, `[core, core] = core`, and simplicity via Theorem 6.19(2) commuting nilpotent chain intersection.
3. **`subtask_03_high_dim_procedural_tower` (Tests T5 & T6, $d = 31 \dots 511$):**
   - Run procedural sparse-edge contraction and MSB broken-semidirect doubling $L_m \oplus \mathbb{F}_2 y \oplus y L_m$ across $d = 31, 63, 127, 255, 511$ (< 64 MB peak RSS) plus the adversarial $GL_{31}(\mathbb{F}_2)$ basis-scrambling torture test (T6) and `ChainCoupled` singular trap test.
4. **`subtask_04_gluing_builder_and_manifest`:**
   - Implement bottom-up `glue_la2` for Divided-Power Borrow Doubling, $\mathbb{Z}/2\mathbb{Z}$ Quadric/Queer Gluing ($36 \oplus 27 \to 63$, $\mathfrak{psq}(3)$ at $d=16$, $\mathfrak{psq}(4)$ at $d=30$), and $\mathbb{Z}/3\mathbb{Z}$ Brown–Melikyan Gluing ($14 \oplus 32 \oplus 16 \to 62$).
   - Emit atomic JSONL certificate ledger (`os.fsync` + `os.replace`) and SHA-256 manifest `MANIFEST.sha256`.

---

## 5. Engineering Hygiene & Acceptance Gates

- **Memory Ceiling:** Hard cap `< 256 MB` RSS per `agy` worker (`MAX_PARALLEL_AGY=2` safe on `steve-imac131`); zero dense $d \times d \times d$ tensor allocations for $d > 64$.
- **Atomic File I/O:** Every output `.json`, `.jsonl`, and `.md` summary must be written to `.tmp` with `flush()` + `os.fsync()` + `os.replace()`, accompanied by SHA-256 checksums.
- **Zero Hand-Waving Verification:** Every glued or contracted "simple" output must pass: (a) strict alternation $[e_i, e_i] = 0$, (b) 100% active-edge / sampled-basis Jacobi audit, (c) $\dim [L, L] = \dim L$, (d) $\dim Z(L) = 0$, and (e) commuting nilpotent-kernel spun-ideal simplicity check.
- **Kickoff Prompt for New Antigravity Task:**
  > *"Read `~/tasks/la2_residue_contraction_wave/HANDOFF_LA2_RESIDUE_GLUING.md` in full. Inspect `/home/stevec/rust_projects/char2_lie_hunter` read-only for existing Stage-19 / Stage-19B catalog formats and `Bv4160` sparse-edge conventions. Execute Subtasks 01–04 under strict Red-Team / Truthmode standards (`MAX_PARALLEL_AGY=2`, `<256 MB` RSS per worker, atomic writes, 0 Jacobi violations, including the $GL_{31}(\mathbb{F}_2)$ basis-scrambled torture test and `ChainCoupled` $\det B = 0$ quarantine check), and produce a certified Execution State Summary with SHA-256 manifest."*
# SUB-AGENT BRIEF: TASK-E (Monograph Theorem Section & Red-Team Execution State Summary)

## Working Directories & File Ownership Lock
- **Prerequisites:** `TASK-A` through `TASK-D` completed.
- **Read-Only Inputs:**
  - `/home/stevec/rust_projects/char2_lie_hunter/citf_d64_plus_census_audit.json`
  - `/home/stevec/rust_projects/char2_lie_hunter/discoveries/stage19_citf_d63_to_2047_procedural_strata.json`
  - `/home/stevec/rust_projects/char2_lie_hunter/discoveries/stage19_citf_gl_f2_novelty_cert.json`
- **EXCLUSIVE WRITE TARGETS:**
  1. `/home/stevec/math_monographs/char2_operator_hierarchies/stage19_citf_mersenne_tower.tex`
  2. `/home/stevec/rust_projects/char2_lie_hunter/EXECUTION_STATE_SUMMARY_STAGE19_D64.md`

## Deliverable 1: `stage19_citf_mersenne_tower.tex` (`amsbook` LaTeX)
Author a publication-grade `amsbook` LaTeX section/chapter file covering the **Stage-19 Modified-CITF Skryabin Orthogonal-Symplectic Mersenne Tower ($d = 2^m - 1$, $m \ge 5$)**.
- **CRITICAL FORMATTING RULE:** Structure explanations smoothly from geometric/combinatorial intuition to complete first-principles 5-block zero-hand-waving proofs (`Objective`, `Setup & Notation`, `Step-by-Step Derivation`, `Edge-Case & Failure Analysis`, `Conclusion`) and open specialist research problems—**NEVER** include the strings `ELI10`, `ELI20`, `ELI22`, or `ELI25+` anywhere in headings, comments, or text!
- **Mathematical Content Required:**
  1. **Quotient Well-Definedness & Alternating Property in Characteristic 2:** Prove from Lucas's Theorem $\binom{a+b}{a} \equiv 1 \pmod 2 \iff (a \ \& \ b) = 0$ that on $\mathcal{O}_r(n_0,\dots,n_{r-1})$ over $\mathbb{F}_2$, every non-constant divided-power square vanishes ($(x^{(c)})^2 = 0$ for $c \ge 1$), so $(D_k u)^2 \in \mathbb{F}_2 \cdot 1$, making $[u, u]_B \equiv 0 \pmod{\mathbb{F}_2 \cdot 1}$ and proving $\mathbb{F}_2 \cdot 1 \subset \ker(D_s)$ is an exact central Poisson ideal.
  2. **The Four Infinite $\det_{\mathbb{F}_2}(B) = 1$ Simple Families ($d = 2^m - 1$):** Tabulate and prove simplicity + invariant formulas across $m = 5..11$ ($d = 31..2047$) using exact certified numbers from `stage19_citf_d63_to_2047_procedural_strata.json` and `stage19_citf_gl_f2_novelty_cert.json`:
     - `ShallowOrth` $(m-2, 2)$: $D_0 \wedge D_1 + D_1 \odot D_1$, $\text{nnz}_{m+1} = 3\,\text{nnz}_m + 15$ ($\text{nnz}_5 = 249 \implies \text{nnz}_m = \frac{35}{27}\cdot 3^m \dots$ derive exact closed form $A \cdot 3^{m-5} - B$ and verify at $m=5..11$!).
     - `Decoupled` $(m-2, 1, 1)$: $D_0 \odot D_0 + D_1 \wedge D_2$, $\text{nnz}_{m+1} = 3\,\text{nnz}_m + 21$ ($\text{nnz}_5 = 192$).
     - `Coupled` $(m-3, 2, 1)$: $D_0 \odot D_0 + D_0 \wedge D_2 + D_1 \odot D_1$, $\text{nnz}_{m+1} = 3\,\text{nnz}_m + 85$ ($\text{nnz}_5 = 295$).
     - `ChainDet1` $(m-4, 2, 2)$: $D_0 \odot D_0 + D_0 \wedge D_1 + D_1 \wedge D_2$ ($m \ge 6$, $\text{nnz}_6 = 1145$, $\text{nnz}_{m+1} = 3\,\text{nnz}_m + 275$).
  3. **Singular Biderivation Counterexample Theorem ($\det_{\mathbb{F}_2} B = 0$):** Prove explicitly why `ChainCoupled` ($D_0 \odot D_0 + D_0 \wedge D_1 + D_1 \wedge D_2 + D_2 \odot D_2$, matrix $\begin{psmallmatrix}1&1&0\\1&0&1\\0&1&1\end{psmallmatrix}$ with $\text{row}_0 + \text{row}_1 + \text{row}_2 = 0 \pmod 2$) fails simplicity at every $m \ge 6$ via a proper subideal at $u = 2^m - 3$.

## Deliverable 2: `EXECUTION_STATE_SUMMARY_STAGE19_D64.md`
Generate a formal **Red-Team / Truthmode Execution State Summary** containing:
1. Complete 3-Band CITF Census Scorecard (`d <= 32`, `33 <= d <= 63`, and `d >= 64` 7-byte `<HBI` binary slice audit of all `1,641` records / `1,294` `PRIMARY_ORBIT_REP`).
2. Mathematical Justifications & Edge-Case Verification Checklist (carry-coupled rank-1 Wronskian isomorphism collapse vs $\det_{\mathbb{F}_2}(B) = 1$ MSB Orthogonal-Symplectic biderivations; singular $\det B = 0$ failure mode; height-1 symplectic anomaly on $H(2;(1,6))''$).
3. Operational Safeguards Verification Checklist:
   - Peak RSS telemetry (`< 4 MiB` Rust certifier, `< 42 MiB` Python 7-byte binary pack census — strictly `< 64 MiB` cap).
   - Silent error trapping & quarantine logs (`discoveries/inbox_quarantine.jsonl` status).
   - Atomic `fsync` + `rename` persistence & SHA-256 checksums of all generated discovery JSONs, Rust sources, and backup manifests.
   - Exact `cargo test --release` pass count.

# SUB-AGENT BRIEF: TASK_2_THM14 (Lean 4 Formalization of Theorem 1.4 Simplicity)

## Working Directory & File Ownership Lock
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **Read-Only Reference:**
  - `/home/stevec/math_monographs/char2_operator_hierarchies/stage19_citf_mersenne_tower.tex`
- **EXCLUSIVE WRITE TARGET:**
  - `lean4_stage19/`
- **STRICTLY FORBIDDEN:** Do NOT edit `src/`, `Cargo.toml`, `tools/`, `discoveries/`, or any file outside `lean4_stage19/`.

## Mathematical Objective (Zero `sorry`s)
In `lean4_stage19/Lean4Stage19/Theorem1_4.lean`, formalize and prove **Theorem 1.4** (`thm:stage19_simplicity_general`) from `stage19_citf_mersenne_tower.tex` on top of `Lean4Stage19/DividedPowerF2.lean`:

Given $\mathbf{n} = (n_0, \dots, n_{r-1})$ with $n_s \ge 1$ and symmetric $B \in M_r(\mathbb{F}_2)$ satisfying:
- **(H1)** $B$ is invertible over `ZMod 2` ($\det_{\mathbb{F}_2}(B) = 1$, i.e. $\exists C, C \cdot B = 1$), and
- **(H2)** $\exists k, B_{kk} = 1 \land n_k \ge 2$,

prove that $\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$ is **simple** (every nonzero Lie ideal $I \trianglelefteq \mathfrak{L}(\mathbf{n}; B)$ equals $\top$, with trivial center and perfect derived subalgebra):
1. **Step 1 (Inner realization of $D_s$):** Construct $v_s = \sum_i C_{si} x_i^{(1)}$ and prove $[v_s, f]_B = D_s(f)$ in the quotient.
2. **Step 2 (Degree descent):** Any nonzero ideal $I$ contains a nonzero degree-$1$ element $u = \sum_s \lambda_s x_s^{(1)}$.
3. **Step 3 (Quadratic capture):** Setting $\mu = \lambda B \neq 0$, prove $x_k^{(2)} \in I$ in both cases ($\mu_k = 1$ via $x_k^{(3)}$, and $\mu_k = 0$ via $x_k^{(2)} x_t^{(1)}$).
4. **Step 4 (Top-monomial capture):** Prove $[x_k^{(2)}, x^{(\boldsymbol{\tau})}]_B = x^{(\boldsymbol{\tau})} \in I$ via Lucas bitwise disjointness.
5. **Step 5 (Full basis generation):** Apply iterated $\operatorname{ad}(v_s)$ to $x^{(\boldsymbol{\tau})}$ to generate every non-constant monomial $x^{(\mathbf{a})} \in I$, concluding $I = \top$.

## Mandatory Verification Gate Before Exiting
1. Run `lake build` inside `lean4_stage19/` and verify exit code `0`.
2. Verify `grep -rn "sorry\|admit\|axiom " lean4_stage19/Lean4Stage19/` returns **zero** matches.
3. Create `lean4_stage19/Lean4Stage19/AxiomAudit.lean` containing `#print axioms` for the main Theorem 1.4 and Theorem 1.6 declarations, run `lake env lean Lean4Stage19/AxiomAudit.lean`, and verify only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) appear.

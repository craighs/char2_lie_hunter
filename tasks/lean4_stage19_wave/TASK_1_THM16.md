# SUB-AGENT BRIEF: TASK_1_THM16 (Lean 4 + Mathlib4 Scaffold & Theorem 1.6)

## Working Directory & File Ownership Lock
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **Read-Only Reference:**
  - `/home/stevec/math_monographs/char2_operator_hierarchies/stage19_citf_mersenne_tower.tex`
- **EXCLUSIVE WRITE TARGET:**
  - `lean4_stage19/` (create this new Lake project directory)
- **STRICTLY FORBIDDEN:** Do NOT edit `src/`, `Cargo.toml`, `tools/`, `discoveries/`, or any file outside `lean4_stage19/`.

## Critical Build Rule (Mathlib Cache)
- Ensure `PATH="$HOME/.elan/bin:$PATH"` and verify `lean --version` and `lake --version` work.
- Initialize `lean4_stage19/` with `mathlib4` as a dependency. Pin `lean-toolchain` to the exact version required by the fetched `mathlib4` revision, and **ALWAYS run `lake exe cache get`** before `lake build` so precompiled `.olean` files are downloaded instead of compiling Mathlib from scratch.

## Mathematical Deliverables (Zero `sorry`s)
1. **`Lean4Stage19/DividedPowerF2.lean`:**
   - Formalize the finite-dimensional divided-power algebra $\mathcal{O}_r(\mathbf{n})$ over `ZMod 2` using bitwise disjointness (`a &&& b = 0 -> x^(a ||| b)`, else `0`), partial derivations $D_s$, and the symmetric biderivation bracket $[f, g]_B = \sum_{i,j} B_{ij} D_i(f) D_j(g)$.
   - Prove Theorem Block #1 (`thm:stage19_quotient_well_defined`): square-zero vanishing $(x^{(\mathbf{a})})^2 = 0$ for $\mathbf{a} \neq \mathbf{0}$, centrality of $\mathbb{F}_2 \cdot 1$, alternating property $[u, u]_B \in \mathbb{F}_2 \cdot 1$, and the Jacobi identity on the quotient $\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$.
2. **`Lean4Stage19/Theorem1_6.lean`:**
   - Formalize Theorem 1.6 (`thm:stage19_nnz_theorem`): prove the universal affine recurrence closed-form lemma `2 * nnzRec a0 c k + c = (2 * a0 + c) * 3 ^ k` and all four Stage-19C family laws:
     - `ShallowOrth` ($a_0 = 249, c = 15$): `2 * nnzRec 249 15 k + 15 = 513 * 3 ^ k`
     - `Decoupled` ($a_0 = 192, c = 21$): `2 * nnzRec 192 21 k + 21 = 405 * 3 ^ k`
     - `Coupled` ($a_0 = 295, c = 85$): `2 * nnzRec 295 85 k + 85 = 675 * 3 ^ k`
     - `ChainDet1` ($a_0 = 1145, c = 275$): `2 * nnzRec 1145 275 k + 275 = 2565 * 3 ^ k`
   - Formalize the MSB dyadic-splitting lemma showing that incrementing $n_0 \mapsto n_0 + 1$ (for $n_0 \ge 2$) splits unordered pairs into Strata $(0,0)$, $(0,1)$, and $(1,1)$ yielding $\operatorname{nnz}_{m+1} = 3\,\operatorname{nnz}_m + c(B; \mathbf{n}')$.

## Mandatory Verification Gate Before Exiting
- Run `lake build` inside `lean4_stage19/` and verify exit code `0`.
- Verify `grep -rn "sorry\|admit" lean4_stage19/Lean4Stage19/` returns **zero** matches.

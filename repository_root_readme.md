# `char2_lie_hunter` — Cohomological Maurer–Cartan Funnels, Weisfeiler-$p$ Classification, and Zappa–Szép Block Taxonomy of Simple Lie Algebras over $\mathbb{F}_2$ ($d = 15, 31$)

**Author:** Steven L. Craighead  
**Date:** November 2026  
**Companion Monograph:** *Cohomological Maurer–Cartan Funnels and Linearized Weisfeiler-$p$ Classification of Simple Lie Algebras of Dimensions $15$ and $31$ over $\mathbb{F}_2$*

---

## 1. Overview

`char2_lie_hunter` is a self-contained, zero-external-CAS, bit-packed Rust computational algebra engine designed for the exhaustive discovery, basis-independent $\operatorname{GL}_d(\mathbb{F}_2)$ invariant classification, and bidirectional completeness verification of simple Lie algebras over the binary field $\mathbb{F}_2$ at Mersenne dimensions $d = 2^p - 1$ ($d = 15$ and $d = 31$).

It resolves two longstanding computational barriers in characteristic-$2$ modular Lie theory:
1. **Bit-Sliced Chevalley–Eilenberg $H^2(L, L)$ & Maurer–Cartan Solvers:** Compresses $15$- and $31$-dimensional vectors into single native CPU registers (`u32` / `u64` limbs), reducing $139{,}345 \times 14{,}415$ binary cohomology systems over $\mathbb{F}_2$ in $\sim 0.2$ seconds per algebra and sweeping multi-step Breadth-First Search (BFS) Maurer–Cartan deformation cones across Zassenhaus $W(1;\underline{n})'$, Hamiltonian $H(2;\underline{n})$, and Kaplansky $\mathrm{Kap}_{3,6}$ seeds.
2. **Coordinate-Free Linearized Weisfeiler-$p$ & Six-Block Zappa–Szép Cascades:** Replaces statistical LFSR rank sampling with $100\%$ $\operatorname{GL}_d(\mathbb{F}_2)$-canonical linear subspace invariants (Theorem 2.1), alongside exhaustive bottom-up $\mathbb{Z}_2$-graded ($\mathfrak{g}_{31} = \mathfrak{h}_{15} \oplus V_{16}$) and coupled filtered / Zappa–Szép matched-pair ($\mathfrak{h}_{15} \bowtie V_{16}$) audits across all $426$ canonical $16$-dimensional outer-derivation modules.

---

## 2. Quick-Start Reproduction & Verification Commands

### Prerequisites
* **Rust Toolchain:** `rustc` / `cargo` (Edition 2021, stable toolchain $\ge 1.75$).
* **Compilation Status:** Compiles and passes all regression and invariant audits with `0 errors` and `0 warnings`.

### Run Full Regression & Invariant Test Suite
```bash
cargo test --release -- --nocapture
```
This executes the unit and integration test suite, including `test_stage11_filtered_extensions`, verifying:
* Exhaustive $32{,}767$-vector MeatAxe ideal simplicity and $\operatorname{GL}_{15}(\mathbb{F}_2)$ fingerprints across all $13$ cataloged $d=15$ simple classes.
* Contragredient rigidity ($\dim \operatorname{Hom}_{\mathfrak{h}_{15}}(\Lambda^2 V_{16}^*, V_{16}^*) = 0$) across all $213$ contragredient modules $V_{16}^*$.
* Direct module ideal trapping ($872$ Jacobi-valid coupled $(\omega, \mu \neq 0)$ algebras, $0$ simple) across all $213$ direct modules $V_{16}$.
* Six-block decomposition ($[\cdot,\cdot]_{\mathfrak{h}}, \beta, \alpha, \rho, \omega, \mu$) of all $16$ canonical $d=31$ strata and exact $\operatorname{GL}_{15}(\mathbb{F}_2)$ isomorphism matching of their $15$-dimensional subalgebras $\mathfrak{h}_{15}$.

### Execute the CLI Filtered & Six-Block Audit
```bash
cargo run --release -- --audit-filtered
```
Recomputes the complete bottom-up filtered extension audit and six-block taxonomy from scratch and atomically writes `discoveries/stage11_filtered_ext_d31_audit.json`.

---

## 3. Codebase Architecture (`src/`)

| Source File | Mathematical Role & Implemented Algorithms |
| :--- | :--- |
| `src/main.rs` | Crate root declaring all core modules, the `--audit-filtered` CLI execution hook, and the `test_stage11_filtered_extensions` verification test. |
| `src/bit_matrix_dyn.rs` | Word-packed (`u64`) Gaussian elimination, Reduced Row Echelon Form (RREF), kernel/nullspace extraction, and quotient basis projection over $\mathbb{F}_2$. |
| `src/lie_invariants_dyn.rs` | Core `DynamicLieAlgebra` structure, divided-power constructors for $W(1;\underline{n})'$, $W(m;\underline{n})$, $H(2;\underline{n})^{(2)}$, $K(3;\underline{n})'$, and $\mathrm{Kap}_{3,6}$, plus derivation algebra $\operatorname{Der}(L)$ and centroid $\operatorname{Cent}(L)$ solvers. |
| `src/deform_driver.rs` | Coordinate-shear `CoboundarySieve` and $1$- / $2$-cocycle Maurer–Cartan integrator $[x,y]_\psi = [x,y]_0 + \psi(x,y)$. |
| `src/char2_engel_dedup.rs` | Exhaustive $2^{15}-1 = 32{,}767$-vector adjoint-rank spectrum calculator, sandwich set $\mathcal{S}(L) = \{x \neq 0 : \operatorname{ad}_x^2 = 0\}$ counter, and isomorphism deduplicator. |
| `src/char2_sieve_driver.rs` | Multi-step Breadth-First Search (BFS) Maurer–Cartan web explorer at $d = 15$ and non-central centroid rigidity verifier for $W_1'(2) \otimes_{\mathbb{F}_2} \mathbb{F}_{32}$. |
| `src/cohomology_h2.rs` | Exact Chevalley–Eilenberg $H^2(L,L) = Z^2(L,L)/B^2(L,L)$ solver (`CohomologySolverH2`), linearized Weisfeiler-$p$ filtration cascade, Quotient Frobenius outer-derivation cascade, and canonical bounded-subspace adjoint-rank spectra (`_exact_subspace_ad_spectrum`). |
| `src/deform_scale_d31.rs` | Bit-sliced $31$-dimensional operator engine (`u32`/`u64` limb alignment), fast commutator closures, and parallel MeatAxe principal-ideal simplicity audits ($\operatorname{MinIdeal}(L) = 31$). |
| `src/z2_graded_d31.rs` | **The Contragredient Graded Audit:** Bit-packed `[u64; 29]` ($1{,}800$-variable) solver for $\operatorname{Hom}_{\mathfrak{h}_{15}}(\Lambda^2 V_{16}^*, \mathfrak{h}_{15})$ and the $(0,3,0)$ odd Jacobi identity across all $13$ simple $d=15$ seeds and $213$ contragredient outer-derivation modules. |
| `src/filtered_ext_d31.rs` | **The Six-Block Decomposition Audit:** Bit-packed `[u64; 30]` ($1{,}920$-variable) solver for $\mu \in \operatorname{Hom}_{\mathfrak{h}_{15}}(\Lambda^2 V_{16}, V_{16})$, `[u64; 4]` ($240$-variable) equivariant gauge solver $\operatorname{Hom}_{\mathfrak{h}_{15}}(V_{16}, \mathfrak{h}_{15})$, coupled $(\omega, \mu)$ Jacobi verifier across $426$ modules, and `audit_canonical_16_strata_blocks()`. |

---

## 4. Mapping Between Manuscript Results and JSON Discovery Artifacts

All machine-readable catalogs reside in `discoveries/`. See [`discoveries/SCHEMA.md`](discoveries/SCHEMA.md) for complete field-by-field JSON specifications.

| Manuscript Reference | Mathematical Content | Corresponding JSON Artifact |
| :--- | :--- | :--- |
| **Theorem 2.1** (`\ref{thm:wp_linear}`) | Linearized Weisfeiler-$p$, Quotient Frobenius, and Subalgebra Series invariants | `discoveries/canonical_10_strata_d15.json`<br>`discoveries/canonical_16_strata_d31.json` |
| **Section 3.1 & Table 1** (`\ref{tab:d15_master}`) | Master classification of the $10$ canonical central-simple strata at $d=15$ (deduplicated from $13$ raw classes) | `discoveries/verified_h2_simple_d15.json`<br>`discoveries/canonical_10_strata_d15.json` |
| **Proposition 3.2 & Table 2** (`\ref{prop:z2_graded_d31_closure}`, `\ref{tab:z2_graded_audit}`) | Bottom-up pure $\mathbb{Z}_2$-graded closure ($\mathfrak{g}_{31} = \mathfrak{h}_{15} \oplus V_{16}^*$) collapsing $8$ simple hits into Strata 1, 13, 14 | `discoveries/stage10_z2_graded_d31_audit.json` |
| **Proposition 4.1, Tables 3–4 & Figure 1** (`\ref{tab:d31_master}`, `\ref{tab:bfs2_transitions}`, `\ref{fig:bfs2_topology}`) | Master classification of the $16$ canonical central-simple strata at $d=31$ ($22$ raw classes) and depth-2 Hamiltonian BFS funnel | `discoveries/verified_h2_simple_d31.json`<br>`discoveries/canonical_16_strata_d31.json`<br>`discoveries/canonical_10_strata_d31.json` |
| **Theorem 4.2, Table 5 & Figures 2–4** (`\ref{thm:filtered_obstruction}`, `\ref{tab:six_block_taxonomy}`) | Subspace-split filtered obstruction ($872$ hits, $0$ simple), Six-Block $(15,16)$ taxonomy, Zappa–Szép matched pairs (Strata 2, 4, 10, 16), and $d=15 \hookrightarrow d=31$ subalgebra matching | `discoveries/stage11_filtered_ext_d31_audit.json` |

---

## 5. License & Citation

If you use `char2_lie_hunter` or the JSON structure-constant catalogs in your research, please cite:

```bibtex
@article{Craighead2026Char2Lie,
  author  = {Craighead, Steven L.},
  title   = {Cohomological {M}aurer--{C}artan Funnels and Linearized {W}eisfeiler-$p$ Classification of Simple {L}ie Algebras of Dimensions $15$ and $31$ over $\mathbb{F}_2$},
  year    = {2026},
  month   = nov,
  note    = {Includes the \texttt{char2\_lie\_hunter} Rust codebase and verified JSON structure-constant catalogs}
}
```
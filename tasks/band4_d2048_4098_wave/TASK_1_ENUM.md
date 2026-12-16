# SUB-AGENT BRIEF: TASK_1_ENUM (Band 4 Dimension Census: 2047 < d <= 4098)

## Working Directory & File Ownership Lock
- **Working Directory:** `/home/stevec/rust_projects/char2_lie_hunter`
- **Read-Only References:**
  - `src/procedural_d64_catalog_dispatch.rs`
  - `discoveries/stage19_citf_d4095_procedural_strata.json`
- **EXCLUSIVE WRITE TARGET:**
  - `discoveries/band4_d2048_to_4098_manifest.json`
- **STRICTLY FORBIDDEN:** Do NOT edit `src/`, `Cargo.toml`, `assets/`, or any Wave 1-3 / `d=4095` artifact.

## Objective
Enumerate every valid simple characteristic-2 Lie algebra family with dimension strictly in `2048..=4098` (covering the full `2047 < d <= 4098` band) and write a deterministic, sorted JSON manifest `discoveries/band4_d2048_to_4098_manifest.json` via `.tmp` + `flush()` + `os.fsync()` + `os.replace()`.

Include exact parameterizations for:
1. **Classical Orthogonal $\mathfrak{o}_I'(N)$:** $d = N(N-1)/2$ for $N \in \{65..91\}$ ($d \in [2080, 4095]$).
2. **Classical $\mathfrak{psl}_n(\mathbb{F}_2)$:** $d = n^2 - 1$ (odd $n$) and $d = n^2 - 2$ (even $n$) for $n \in \{46..64\}$ ($d \in [2114, 4094]$).
3. **Cartan / Contact / Zassenhaus:** $W(m; N)$, $H(2r; N)''$, $K(2r+1; N)'$ landing in `[2048, 4098]` (including $d = 2048, 3072, 4095, 4096$).
4. **Stage-19C CITF:** All 4 families at $m = 12$ ($d = 4095$).
5. **Weil Restrictions $\operatorname{Res}_{\mathbb{F}_{2^r}/\mathbb{F}_2}(B)$:** All valid $(r, d_0)$ with $r \in \{2..16\}$ and certified base $B$ (e.g., $L_3$, $W(1;m)'$, $\mathfrak{o}_I'(N)$, $\mathfrak{psl}_n$) such that $d = r \cdot d_0 \in [2048, 4098]$, explicitly verifying coverage at the upper boundary $d = 4098$ (e.g., $r = 2, d_0 = 2049$ or $r = 3, d_0 = 1366$ or $r = 6, d_0 = 683$ where valid, or recording exact gap proof if no simple family hits a given integer $d$).

## Verification Gate
Confirm `discoveries/band4_d2048_to_4098_manifest.json` is valid JSON, every entry has `2048 <= dim <= 4098`, and record a summary count of covered dimensions vs. empty dimensions in `2048..=4098`.

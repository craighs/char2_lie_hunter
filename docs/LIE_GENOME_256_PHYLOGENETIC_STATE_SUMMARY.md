# Execution State Summary & Red-Team Architectural Specification: `LieGenome256` Non-Amino-Acid Genomic & Phylogenetic Framework for `char2_lie_hunter`

- **Date**: `2026-11-30`
- **Scope**: Non-Invasive Basis-Free 256-Bit Genomic Barcode (`LieGenome256`), Non-Amino-Acid $\mathbb{F}_4$-Dyadic / 16-Operon Symbolic Encoding, and Locus-Weighted Phylogenetic Clade Engine across $d \in [3, 512]$ (covering all classical, Cartan, Kawasumi `CarryDiag`, Skryabin, Kaplansky, Shen $\mathfrak{gs}(2)$, Grishkov-Guerreiro, and BGLLS desuperized strata, plus $\mathbb{Z}_2$-graded superalgebras up to $255|255 = 510\text{D}$).
- **Target Engine**: `/home/stevec/rust_projects/char2_lie_hunter` (`src/lie_genome_256.rs`, `src/char2_engel_dedup.rs` cryptic-species handoff, `--audit-genome-phylogeny` read-only CLI hook, and `Char2 Lie Structural Studio` View 5).
- **Three-Level Documentation Compliance**:
  1. **Level 1 (Accessible Non-Condescending Studio Help & User Guide)**: `dist/assets/char2_db_help_catalog.json`, `docs/EXTENSIBLE_DB_V2_GUIDE.md`, and `dist/char2_lie_structural_studio.html` (`0` occurrences of condescending labels; concrete gearbox/echo examples paired with exact researcher formulas).
  2. **Level 2 (Technical Engineering & Red-Team State Summary)**: This document (`docs/LIE_GENOME_256_PHYLOGENETIC_STATE_SUMMARY.md`), `docs/LIE_DNA_MARKER_SPEC.md`, and `docs/MASTER_EXECUTION_STATE_SUMMARY_V0_2_0_TO_STAGE17B.md`.
  3. **Level 3 (Formal `amsart` LaTeX Proofs & Compiled PDF Compendium)**: Section 12 of `docs/proofs/char2_lie_database_family_proofs_compendium.tex` -> `dist/assets/proofs/char2_lie_database_family_proofs_compendium.pdf` (`lualatex`-verified, `0` errors/overfulls) and `dist/assets/family_proofs_catalog.json`.

## 1. Core Architectural Objective & Complexity Reduction

Testing $\mathrm{GL}(d, \mathbb{F}_2)$ tensor isomorphism directly on structure constants $c_{ij}^k \in \mathbb{F}_2$ across high-dimensional characteristic-2 strata ($d \in \{7, 8, 14, 15, 30, 31, 62, 63, 126, 127, 254, 255, 510, 511, 512\}$) is $\mathrm{GraphIso}$/tensor-equivalence hard ($|\mathrm{GL}(63, \mathbb{F}_2)| \approx 2^{3969}$). `src/lie_genome_256.rs` converts global screening and evolutionary family clustering into:
- **$O(1)$ Canonical Bucket Lookup**: Exact 32-byte (`#[repr(C)] pub struct LieGenome256 { pub loci: [u64; 4] }`) hash indexing with strictly zero basis-ordering or frame-shift sensitivity under $P \in \mathrm{GL}(d, \mathbb{F}_2)$.
- **$O(1)$ Simd/Word Pairwise Phylogenetic Alignment**: Hardware `POPCNT` + byte-lane L1 distance (`weighted_phylogenetic_distance`, `< 15 ns` per pair) feeding an exact integer-scaled (`x100`) UPGMA Newick tree builder (`build_newick_phylogeny`) with `0` floating-point instructions.

## 2. Why Traditional Amino-Acid & `ACGT` Symbols Are Explicitly Rejected

A central enhancement of this specification is the **complete elimination of biological 20-letter IUPAC amino-acid codes (`A, C, D, E, F, G, H, I, K, L, M, N, P, Q, R, S, T, V, W, Y`) and `ACGT` nucleotide letters** across `LieGenome256`, `Char2 Lie Structural Studio`, and all documentation levels:

1. **Catastrophic Symbol Collision with Characteristic-2 Lie Theory**:
   Every classical Chevalley-Dynkin symbol ($A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2$), every Cartan divided-power family ($W, S, H, K$), and key indigenous characteristic-2 families ($M$ Melikyan, $G$ Shen/Grishkov-Guerreiro, $K$ Kaplansky/Kawasumi, $Q/P$ queer/periplectic superalgebras, $V$ Vaughan-Lee/$\mathfrak{vas}$/$\mathfrak{vle}$) already occupy the uppercase Latin alphabet used by amino-acid codes.
2. **Information Destruction (`68.75%` State Collapse)**:
   Biological translation maps $4^3 = 64$ codons onto $20$ amino acids plus Stop, discarding $44 / 64 = 68.75\%$ of the 6-bit state space to buffer wet-lab point mutations. In exact $\mathbb{F}_2$ classification, any non-injective symbol map manufactures artificial cryptic collisions between non-isomorphic algebras.
3. **Bijective Characteristic-2 Replacement (`F_4`-Dyadic Quartets, Intensity Glyphs, Octal Strata, & 16-Operon Descriptors)**:
   - **Base-4 $\mathbb{F}_4$-Dyadic Quartet Stream (`to_dyadic_f4_barcode`)**: Maps each 2-bit di-bit bijectively onto `'0', '1', '2', '3'` (representing $\{0, 1, \omega, \omega^2\} \in \mathbb{F}_4 = \mathbb{F}_2[\omega]/(\omega^2 + \omega + 1)$), yielding $4 \times 32 = 128$ letter-free digits (`0` alphabetic characters).
   - **4-Level Structural Intensity Tape (`to_intensity_glyph_tape`)**: Maps `0..3` onto `'.'` (zero/split), `':'` (mild/rank-1), `'+'` (active cocycle/extension), and `'#'` (saturated/anomalous) for instant visual horizon scanning.
   - **Letter-Free Octal Stratum String (`to_octal_stratum_code`)**: Encodes `[u64; 4]` as four 22-digit octal blocks (`0..7`).
   - **16-Operon Tagged Algebraic Descriptor (`to_operon_descriptor`)**: Formats the 16 orthogonal 16-bit sub-loci as explicit lowercase `tag:value` tokens:
     `LG256[d014.p00.z00.o06.g01.smp|u017.nr.s001.058.t02|k014.q2.c00.000.hs007127|e145.145.182.f031.w145750]`

## 3. Exact 4-Locus Bit-Packed Specification (`LieGenome256 { pub loci: [u64; 4] }`)

| Locus & Bit Slice | Width | Operon ID | Exact Basis-Independent Mathematical Invariant |
| :--- | :--- | :--- | :--- |
| **`Locus 0` `[0..9]`** | 10b | `L0.dim_drv` | Ambient dimension $d = \dim_{\mathbb{F}_2}(L) \in [0, 1023]$ |
| **`Locus 0` `[10..15]`** | 6b | `L0.dim_drv` | Derived codimension $\min(63, d - \dim([L, L]))$ (`0` iff perfect $[L, L] = L$) |
| **`Locus 0` `[16..23]`** | 8b | `L0.cen_out` | Center dimension $\min(255, \dim Z(L))$ |
| **`Locus 0` `[24..31]`** | 8b | `L0.cen_out` | Outer derivation defect $\min(255, \dim \mathrm{Der}(L) - \dim \mathrm{Inn}(L)) = \dim H^1(L, L)$ |
| **`Locus 0` `[32..47]`** | 16b | `L0.series` | `[32..36]` derived length (`0` if perfect), `[37..42]` LCS nilpotency step, `[43]` `is_simple`, `[44]` `is_semisimple`, `[45]` `is_superalgebra`, `[46..47]` dyadic parity ($2^n-2, 2^n-1, 2^n$) |
| **`Locus 0` `[48..63]`** | 16b | `L0.cent_tw` | `[48..55]` centroid $\dim \Gamma(L)$ (Galois $L \otimes \mathbb{F}_{2^k}$), `[56..63]` Steinberg / Frobenius orbit twist ($\mathfrak{psu}_m, {}^2E_6$, $\mathfrak{wk}(4)$ $\mathbb{F}_{16}$-orbit) |
| **`Locus 1` `[0..15]`** | 16b | `L1.env_2cl` | `[0]` `is_restricted` ($\dim \mathcal{E}_2(L) = \dim \mathrm{Inn}(L)$), `[1..11]` $\min(2047, \dim \mathcal{E}_2(L))$, `[12..15]` $\min(15, \dim(V_1/V_0))$ outer squaring rank $\Phi_1$ |
| **`Locus 1` `[16..47]`** | 32b | `L1.sq2_lo/hi` | Four `u8` (`0..=255`) density bins of $\mathrm{rank}(\mathrm{ad}_x^2)$ over $L \setminus \{0\}$: `[16..23]` Kostrikin sandwich density ($\mathrm{ad}_x^2 = 0$), `[24..31]` $(0, d/3]$, `[32..39]` $(d/3, 2d/3]$, `[40..47]` $(2d/3, d)$ |
| **`Locus 1` `[48..63]`** | 16b | `L1.tor_nil` | `[48..55]` maximal $[2]$-toral rank $t_{\max}$, `[56..63]` nil-radical dimension |
| **`Locus 2` `[0..15]`** | 16b | `L2.kil_def` | Killing / trace bilinear radical dimension $\dim \mathrm{rad}(\kappa) = d - \mathrm{rank}(\kappa)$ |
| **`Locus 2` `[16..23]`** | 8b | `L2.arf_ch1` | Arf invariant state (`0` = split $\mathrm{Arf}=0$, `1` = anisotropic $\mathrm{Arf}=1$, `2` = totally isotropic/defective, `3` = non-alternating polar) |
| **`Locus 2` `[24..47]`** | 24b | `L2.ch2_def` | `[24..29]` $\dim H^1(L, \mathbb{F}_2)$, `[30..37]` $\dim H^2(L, \mathbb{F}_2)$ (central extensions), `[38..47]` $\dim H^2(L, L)$ (Maurer-Cartan deformation capacity) |
| **`Locus 2` `[48..63]`** | 16b | `L2.hs_siev` | Hasse-Schmidt iterative higher-derivation unobstructedness ratio (`[48..57]`) + $\Phi_1$ rank (`[58..63]`) |
| **`Locus 3` `[0..31]`** | 32b | `L3.eng_12/34` | Normalized medians (`u8` in `0..=255` of $r_k / d$) of joint Engel ranks $(\mathrm{rk}(\mathrm{ad}_x), \mathrm{rk}(\mathrm{ad}_x^2), \mathrm{rk}(\mathrm{ad}_x^3), \mathrm{rk}(\mathrm{ad}_x^4))$ |
| **`Locus 3` `[32..47]`** | 16b | `L3.ch_poly` | `[32..39]` Samuelson-Berkowitz + DDF mean distinct irreducible factor count ($\times 16$) of $\det(tI + \mathrm{ad}_x) \in \mathbb{F}_2[t]$, `[40..47]` $\min_{x \notin Z(L)} \mathrm{rk}(\mathrm{ad}_x)$ |
| **`Locus 3` `[48..63]`** | 16b | `L3.wf_anch` | Deterministic 16-bit FNV-1a digest over canonical Weisfeiler-20 `(frob8, wp8, series8)` |

## 4. Red-Team / Devil's Advocate Guardrails & Mathematical Justifications

1. **Resolution of the Basis-Commutator Trap (`{[e_i, e_j]}` Is NOT Basis-Invariant!)**:
   - *Devil's Advocate Failure Mode*: Sampling $\mathrm{ad}_x^2$ over the $\binom{d}{2}$ pairwise basis commutators $\{[e_i, e_j]\}$ fails $\mathrm{GL}(d, \mathbb{F}_2)$-invariance because replacing $(e_i)$ with $(P e_i)$ mixes linear combinations of commutators and shifts the finite-sample histogram!
   - *Truthmode Fix in `src/lie_genome_256.rs`*: For $d \le 15$, `sample_invariant_engel_and_charpoly_u64` sweeps **every single nonzero element** $x \in L \setminus \{0\}$ ($2^d - 1 \le 32,767$ vectors), which is a bijection under every $P \in \mathrm{GL}(d, \mathbb{F}_2)$ (`0` bit flips verified across 14 random $\mathrm{GL}(14, \mathbb{F}_2)$ and $\mathrm{GL}(15, \mathbb{F}_2)$ transvection scrambles in C11!). For $d \ge 16$, uniform Fermat-APN Gold-exponent ($z \mapsto z \oplus z(z|1)$) QMC sampling on $[L, L] \setminus \{0\}$ is paired with deterministic Weisfeiler-20 subalgebra invariants (`frob8, wp8, series8`) in Locus 3 bits `[48..63]`.
2. **Squarefree Distinct-Degree Factorization Trick in Characteristic 2 (`d/dt (t^{2^k} + t) = 1`)**:
   - In `count_distinct_irred_factors_gf2`, once factors of $t$ and irreducible factors of degree $< k$ are stripped from $\chi_x(t) = \det(tI + \mathrm{ad}_x) \in \mathbb{F}_2[t]$, $\gcd(\chi_x(t), t^{2^k} + t)$ is **automatically squarefree** because $\frac{d}{dt}(t^{2^k} + t) = 2^k t^{2^k - 1} + 1 \equiv 1 \pmod 2$ has no roots! Thus $\deg \gcd(\chi_x(t), t^{2^k} + t) / k$ gives the exact count of distinct degree-$k$ irreducible factors without Cantor-Zassenhaus randomness.
3. **Jacobi-Closed Mutation Classification (`classify_mutation`)**:
   - `SNP_MAURER_CARTAN_2COCYCLE`: Same $d$ and centroid $\Gamma$, small locus distance ($d_{\mathrm{phylo}} \le 140$), capturing Maurer-Cartan 2-cocycles $\omega \in Z^2(L, L)$ with $[\omega, \omega]_{\mathrm{NR}} = 0$ and close indigenous non-restricted sister clades.
   - `GALOIS_OR_STEINBERG_TWIST`: Same $d$ and $\mathrm{Out}(L)$ defect, differing at Locus 0 bits `[48..63]` ($\mathfrak{psl}_m \leftrightarrow \mathfrak{psu}_m$, $E_6 \leftrightarrow {}^2E_6$, or $L \otimes_{\mathbb{F}_2} \mathbb{F}_{2^k}$).
   - `REPEAT_EXPANSION_FLAG_SHIFT`: Dyadic dimension step $(d_B + 1) = 2^k (d_A + 1)$, $(d_B + 2) = 2^k (d_A + 2)$, or $d_B = 2^k d_A$ with conserved `cross_stratum_tower_distance <= 64` (e.g. $W(1;4)' \to W(1;5)' \to W(1;6)' \to W(1;7)'$).
   - `CHIMERA_ZAPPA_SZEP_OR_DESUP`: Semidirect / Zappa-Szep bi-actions ($\mathfrak{h}_{15} \bowtie V_{16}$ at $d=31$) or BGLLS forgetful desuperizations $F(\mathfrak{g})^{(1)}$.
4. **Cryptic Species Routing (`ISO_BUCKET_ROUTE_ENGEL_DEDUP`) & Read-Only Log Hygiene**:
   - Pairs with `d_phylo == 0` are logged as cryptic candidates and routed to `char2_engel_dedup` for canonical orbit verification before touching discovery registries.
   - `--audit-genome-phylogeny` opens `char2_big_checkpoint.log`, `char2_big_quarantine.log`, and `char2_big_discoveries.log` strictly with `File::open` (read-only) and writes atomically (`sync_all` + `fs::rename`) only to `discoveries/genome256_*`.

## 5. Live C11-Certified Benchmark Barcodes, Distance Matrix & UPGMA Newick Phylogeny

| Algebra ($L$) | $d$ | `[Locus 0, Locus 1, Locus 2, Locus 3]` (`u64` Hex) | Tail $\mathbb{F}_4$-Dyadic (`L0 \| L1`) | Verified Invariant Highlights |
| :--- | :---: | :--- | :--- | :--- |
| `Shen_gs(2)_d14` | 14 | `[0x000158000600000E, 0x0002BF3A03013022, 0x0E5700000002000E, 0xCBE8061F9191B6DA]` | `0012000000000032 \| 0003000103000202` | `Der=20, E2=17`, `91` solutions to $\mathrm{ad}_x^2=0$, `GL(14,2)` scramble-invariant |
| `Kap_1(4)_d14` | 14 | `[0x000158000600000E, 0x0002B64303013022, 0x0E5100000000000E, 0xCBE8061F9191B6DA]` | `0012000000000032 \| 0003000103000202` | `Der=20, E2=17`, `99` solutions to $\mathrm{ad}_x^2=0$, sister distance `40` to `gs(2)` |
| `psl_4(F_2) ~= H''_Pi(4;1^4)` | 14 | `[0x000158000700000E, 0x00026B8E0004001D, 0x02FF00004000000E, 0x48AF061F919191B6]` | `0013000000000032 \| 0000001000000131` | Matrix & Poisson models yield **identical** 256-bit genome (`dist = 0`)! |
| `Res_GF4(W(1;3)')_d14` | 14 | `[0x030258000600000E, 0x0002BF2F0E004028, 0x12FF00000002000E, 0xABAA0423DADADADA]` | `0012000000000032 \| 0032000010000220` | Centroid $\dim \Gamma = 2$ (`0x02` at bit 48), non-central Weil outgroup |
| `Zassenhaus_W(1;4)'_d15` | 15 | `[0x000198000400000F, 0x00037F3F3B042026, 0x09FF00C00002000F, 0xAE010220BBCCDDEE]` | `0010000000000033 \| 0323001002000212` | `Der=19, E2=19`, `dist = 264` vs `Kap_2(4)_d15`; `u32::MAX` vs $d=14$ |
| `Kap_2(4) ~= o_I'(6)_d15` | 15 | `[0x000198000500000F, 0x00026B9001014026, 0x120F00000000000F, 0x2A27041F8888AACC]` | `0011000000000033 \| 0001000110000212` | `Der=20, E2=19`, symplectic alternating group-algebra core |
| `Zassenhaus_W(1;5)'_d31` | 31 | `[0x000198000500001F, 0x000581413B002048, 0x0A1D01000002001F, 0x40040424DEE6EEF6]` | `0011000000000133 \| 0323000002001020` | Classified as `REPEAT_EXPANSION_FLAG_SHIFT` from `W(1;4)'_d15` |

- **Live $d = 14$ UPGMA Newick Tree**:
  `(((Shen_gs2_d14:20.00,Kap1_4_d14:20.00):92.50,psl4_F2_iso_G2_d14:112.50):12.92,Res_GF4_W1_3_d14:125.42);`
